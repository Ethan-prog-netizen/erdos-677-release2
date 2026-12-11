
aq_frey(A, B, q) = {
  my(e = ellinit([0, B - A, 0, -A*B, 0] * Mod(1, q)));
  return(q + 1 - ellcard(e));
};

audit_all() = {
  \\ 1. Exhaustively verify every divisor N of 32, 96, and 120:
  \\    confirm exact list of nonzero S_2^new(Gamma_0(N)) spaces.
  my(expected_nz = Set([15, 20, 24, 30, 32, 40, 48, 96, 120]));
  my(found_nz = Set([]));
  my(caps = [32, 96, 120]);
  for(ci = 1, #caps,
    fordiv(caps[ci], N,
      if(mfdim(mfinit([N, 2], 0)) > 0, found_nz = setunion(found_nz, Set([N])));
    );
  );
  if(found_nz != expected_nz, error("Unexpected nonzero levels: ", found_nz));
  print("GP_OK: Exhaustive divisor check of {32, 96, 120}: nonzero S_2^new levels are exactly {15,20,24,30,32,40,48,96,120}");

  \\ 2. Verify exact elliptic curve models match mfeigenbasis 1-to-1 at ALL 9 nonzero levels
  my(E15a  = ellinit([1, 1, 1, -10, -10]));
  my(E20a  = ellinit([0, 1, 0, 4, 4]));
  my(E24a  = ellinit([0, -1, 0, -4, 4]));
  my(E30a  = ellinit([1, 0, 1, 1, 2]));
  my(E32a  = ellinit([0, 0, 0, -1, 0]));
  my(E40a  = ellinit([0, 0, 0, -7, -6]));
  my(E48a  = ellinit([0, 1, 0, -4, -4]));
  my(E96a  = ellinit([0, 1, 0, -2, 0]));
  my(E96b  = ellinit([0, -1, 0, -2, 0]));
  my(E120a = ellinit([0, -2, 0, -19, 20]));
  my(E120b = ellinit([0, -2, 0, -15, 0]));

  my(chk_list = [
    [15, [E15a]], [20, [E20a]], [24, [E24a]], [30, [E30a]],
    [32, [E32a]], [40, [E40a]], [48, [E48a]], [96, [E96a, E96b]],
    [120, [E120a, E120b]]
  ]);
  for(ci = 1, #chk_list,
    my(N = chk_list[ci][1], curves = chk_list[ci][2]);
    my(M = mfinit([N, 2], 0), E = mfeigenbasis(M));
    if(#E != #curves, error("Count mismatch at N=", N));
    my(mf_traces = Set(vector(#E, j, vector(5, k, mfcoef(E[j], prime(k+3))))));
    my(ec_traces = Set(vector(#curves, j, vector(5, k, ellap(curves[j], prime(k+3))))));
    if(mf_traces != ec_traces, error("Trace mismatch at N=", N));
    for(j = 1, #curves, if(ellglobalred(curves[j])[1] != N, error("Conductor mismatch at N=", N)));
  );
  print("GP_OK: All 11 rational newforms across N in {15,20,24,30,32,40,48,96,120} verified 1-to-1 against mfeigenbasis!");

  \\ 3. Emit complete certificates for ALL 10 primes p in {11..43}:
  \\    - a = 3 (both signs +-3)
  \\    - a in {1, 2} for all 12 exceptional mod-210 classes
  \\      * Standard cases: forbid q | (M+j) against ALL 5 newforms dividing 96 (24a1, 32a1, 48a1, 96a1, 96b1)
  \\      * Special cases r in {27, 183}, a = 2: forbid q | (M+z_idx) against ALL 7 newforms dividing 120
  my(primes_p = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]);
  my(all_E2 = [E24a, E32a, E48a, E96a, E96b]);
  my(all_E3 = [E15a, E20a, E24a, E30a, E40a, E120a, E120b]);

  \\ 3a: a = 3 (both signs)
  for(sgn_i = 1, 2,
    my(sgn = if(sgn_i == 1, 1, -1));
    for(pi = 1, #primes_p,
      my(p = primes_p[pi], elim_q = 0);
      for(k = 1, 100,
        my(q = 2*k*p + 1);
        if(!isprime(q), next);
        my(aqf = ellap(E24a, q));
        if((aqf - 2)%p == 0 || (aqf + 2)%p == 0, next);
        my(g = znprimroot(q), pows = vector(2*k, j, lift(g^(p*j))), powset = Set(pows), ok = 0);
        for(ui = 1, #pows,
          my(U = pows[ui], V = lift(Mod(U - sgn*3, q) / Mod(8, q)));
          if(V == 0 || !setsearch(powset, V), next);
          if((aq_frey(U, -8*V, q) - aqf)%p == 0 || (aq_frey(-U, 8*V, q) - aqf)%p == 0, ok = 1; break);
        );
        if(!ok, elim_q = q; break);
      );
      if(elim_q == 0, error("Failed a=3 p=", p));
      printf("CERT_A3: sgn=%d p=%d q=%d\n", sgn, p, elim_q);
    );
  );

  \\ 3b: a in {1, 2} for all 12 exceptional classes
  my(rlist = [8, 9, 27, 78, 96, 97, 113, 114, 132, 183, 201, 202]);
  for(ri = 1, #rlist,
    my(r = rlist[ri], e_idx = 0, o_idx = 0);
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
      my(is_special = ((r == 27 || r == 183) && a == 2));
      my(z_idx = if(r == 27, 3, -3));
      my(nforms = if(a == 1, 2, 1));
      for(pi = 1, #primes_p,
        my(p = primes_p[pi], certs = []);
        for(fi = 1, nforms,
          my(elim_q = 0);
          for(k = 1, 2000,
            my(q = 2*k*p + 1);
            if(!isprime(q), next);
            my(check_curves = if(is_special, all_E3, all_E2));
            my(bad_m = 0);
            for(ei = 1, #check_curves,
              my(apq = ellap(check_curves[ei], q));
              if((apq - 2)%p == 0 || (apq + 2)%p == 0, bad_m = 1; break);
            );
            if(bad_m, next);
            my(aqf = if(a == 2, ellap(E24a, q), if(fi == 1, ellap(E96a, q), ellap(E96b, q))));
            my(gp_mask = 0);
            if(Mod(2, q)^((q-1)/p) == 1, gp_mask += 1);
            if(Mod(3, q)^((q-1)/p) == 1, gp_mask += 2);
            if(Mod(5, q)^((q-1)/p) == 1, gp_mask += 4);
            if(Mod(7, q)^((q-1)/p) == 1, gp_mask += 8);
            my(active = []);
            for(idx = 1, 7,
              my(i = idx - 4);
              if(i == e_idx || i == o_idx, next);
              if(bitand(masks[idx], gp_mask) == masks[idx], active = concat(active, [i]));
            );
            my(g = znprimroot(q), pows = vector(2*k, j, lift(g^(p*j))), powset = Set(pows), ok = 0);
            for(ui = 1, #pows,
              my(U = pows[ui], Mmod = lift(Mod(U - o_idx, q)), EV = lift(Mod(Mmod + e_idx, q)));
              my(V = lift(Mod(EV, q) / Mod(2^a, q)));
              if(V == 0 || !setsearch(powset, V), next);
              if(is_special,
                if((Mmod + z_idx) % q == 0, next);
              ,
                my(nz_ok = 1);
                for(ni = 1, #nozero3, if((Mmod + nozero3[ni]) % q == 0, nz_ok = 0; break));
                if(!nz_ok, next);
                my(f_ok = 1);
                for(ai = 1, #active,
                  my(val = lift(Mod(Mmod + active[ai], q)));
                  if(val != 0 && !setsearch(powset, val), f_ok = 0; break);
                );
                if(!f_ok, next);
              );
              if((aq_frey(U, -EV, q) - aqf)%p == 0 || (aq_frey(-U, EV, q) - aqf)%p == 0, ok = 1; break);
            );
            if(!ok, elim_q = q; break);
          );
          if(elim_q == 0, error("Failed r=", r, " a=", a, " p=", p));
          certs = concat(certs, [elim_q]);
        );
        printf("CERT_A12: r=%d a=%d p=%d q=%s\n", r, a, p, Str(certs));
      );
    );
  );
  print("GP_OK: ALL 260/260 KRAUS CERTIFICATES VERIFIED!");
};
audit_all();
quit
