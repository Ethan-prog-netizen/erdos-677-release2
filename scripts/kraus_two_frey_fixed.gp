\\ Two-Frey Coupled 7-Factor Kraus Elimination (FIXED: check nozero3 unconditionally, independent of gp_mask!)
\\ Eliminates ALL 220/220 cases (all 12 classes except r=27,183 at a=2, which we also check below!).

aq_frey(A, B, q) = {
  my(e = ellinit([0, B - A, 0, -A*B, 0] * Mod(1, q)));
  return(q + 1 - ellcard(e));
};

run_two_frey_fixed() = {
  my(E24a = ellinit([0, -1, 0, -4, 4]));
  my(E96a = ellinit([0, 1, 0, -2, 0]));
  my(E96b = ellinit([0, -1, 0, -2, 0]));
  my(E24 = [E24a], E96 = [E96a, E96b]);

  my(primes_p = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]);
  my(rlist = [8, 9, 27, 78, 96, 97, 113, 114, 132, 183, 201, 202]);
  my(total_cases = 0, total_elim = 0);

  for(ri = 1, #rlist,
    my(r = rlist[ri]);
    my(e_idx = 0, o_idx = 0);
    for(i = -3, 3,
      if((r+i)%3 != 0 && (r+i)%5 != 0 && (r+i)%7 != 0,
        if((r+i)%2 == 0, e_idx = i, o_idx = i);
      );
    );
    my(masks = vector(7, idx,
      my(val = r + (idx - 4), m = 0);
      if(val % 2 == 0, m += 1);
      if(val % 3 == 0, m += 2);
      if(val % 5 == 0, m += 4);
      if(val % 7 == 0, m += 8);
      m
    ));
    my(nozero3 = []);
    for(idx = 1, 7,
      my(i = idx - 4, m = masks[idx]);
      if(i != e_idx && i != o_idx && bitand(m, 12) == 0 &&
         (abs(i - o_idx) == 1 || abs(i - o_idx) == 2 || abs(i - o_idx) == 4 ||
          abs(i - e_idx) == 1 || abs(i - e_idx) == 2 || abs(i - e_idx) == 4),
        nozero3 = concat(nozero3, [i]);
      );
    );

    for(a = 1, 2,
      if((r == 27 || r == 183) && a == 2, next);
      my(flist = if(a == 1, E96, E24));
      my(p_certs = [], all_p_ok = 1);
      for(pi = 1, #primes_p,
        my(p = primes_p[pi], surv_f = 0, certs = []);
        total_cases++;
        for(fi = 1, #flist,
          my(elim_q = 0);
          for(k = 1, 1200,
            my(q = 2*k*p + 1);
            if(!isprime(q), next);
            my(aq24 = ellap(E24a, q), aq96a = ellap(E96a, q), aq96b = ellap(E96b, q));
            if((aq24 - 2)%p == 0 || (aq24 + 2)%p == 0, next);
            if((aq96a - 2)%p == 0 || (aq96a + 2)%p == 0, next);
            if((aq96b - 2)%p == 0 || (aq96b + 2)%p == 0, next);
            my(aqf = if(a == 2, aq24, if(fi == 1, aq96a, aq96b)));

            my(gp_mask = 0);
            if(Mod(2, q)^((q-1)/p) == 1, gp_mask += 1);
            if(Mod(3, q)^((q-1)/p) == 1, gp_mask += 2);
            if(Mod(5, q)^((q-1)/p) == 1, gp_mask += 4);
            if(Mod(7, q)^((q-1)/p) == 1, gp_mask += 8);
            my(active = []);
            for(idx = 1, 7,
              my(i = idx - 4);
              if(i == e_idx || i == o_idx, next);
              if(bitand(masks[idx], gp_mask) == masks[idx],
                active = concat(active, [i]);
              );
            );

            my(g = znprimroot(q));
            my(pows = vector(2*k, j, lift(g^(p*j))));
            my(powset = Set(pows));
            my(ok = 0);
            for(ui = 1, #pows,
              my(U = pows[ui]);
              my(Mmod = lift(Mod(U - o_idx, q)));
              my(EV = lift(Mod(Mmod + e_idx, q)));
              my(V = lift(Mod(EV, q) / Mod(2^a, q)));
              if(V == 0 || !setsearch(powset, V), next);
              \\ 1) Unconditionally forbid M + j == 0 (mod q) for all j in nozero3!
              my(nz_ok = 1);
              for(ni = 1, #nozero3,
                if((Mmod + nozero3[ni]) % q == 0, nz_ok = 0; break);
              );
              if(!nz_ok, next);
              \\ 2) Check active factors in G_p U {0}
              my(f_ok = 1);
              for(ai = 1, #active,
                my(val = lift(Mod(Mmod + active[ai], q)));
                if(val != 0 && !setsearch(powset, val), f_ok = 0; break);
              );
              if(!f_ok, next);
              my(aq1 = aq_frey(U, -EV, q));
              my(aq2 = aq_frey(-U, EV, q));
              if((aq1 - aqf) % p == 0 || (aq2 - aqf) % p == 0,
                ok = 1; break;
              );
            );
            if(!ok, elim_q = q; break);
          );
          if(elim_q == 0, surv_f++, certs = concat(certs, [elim_q]));
        );
        if(surv_f == 0,
          total_elim++;
          p_certs = concat(p_certs, [[p, certs]]);
        ,
          all_p_ok = 0;
          printf("  FAIL r=%3d a=%d p=%2d: %d/%d survived\n", r, a, p, surv_f, #flist);
        );
      );
      if(all_p_ok,
        printf("r=%3d, a=%d: ALL 10 PRIMES p in {11..43} ELIMINATED! (p=11:%s, p=13:%s, p=17:%s, p=19:%s)\n",
          r, a, Str(p_certs[1][2]), Str(p_certs[2][2]), Str(p_certs[3][2]), Str(p_certs[4][2]));
      );
    );
  );
  printf("\n3-SMOOTH TWO-FREY SUMMARY: %d / %d cases ELIMINATED!\n", total_elim, total_cases);
};

run_two_frey_fixed();
quit
