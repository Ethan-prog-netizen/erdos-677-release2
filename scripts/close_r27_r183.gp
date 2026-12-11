\\ Find exact curves for 120a1 and 120b1 (matching [0,-4,6,-6,-4] and [4,0,-6,-2,4]), then close r=27,183 at a=2!

aq_frey(A, B, q) = {
  my(e = ellinit([0, B - A, 0, -A*B, 0] * Mod(1, q)));
  return(q + 1 - ellcard(e));
};

find_120() = {
  \\ 120a1 and 120b1 are quadratic twists of 15a1, 30a1, or Frey curves!
  \\ Let's check quadratic twists of 15a1 and 30a1 by -1, 2, -2, 3, -3, 5, -5, etc., and Frey curves y^2 = x(x-A)(x+B) with 2,3,5-smooth A,B!
  my(t1 = [0, -4, 6, -6, -4], t2 = [4, 0, -6, -2, 4]);
  my(found1 = 0, found2 = 0);
  for(a2 = -2, 2,
    for(a4 = -40, 40,
      for(a6 = -60, 60,
        my(E = ellinit([0, a2, 0, a4, a6]));
        if(#E == 0, next);
        if(ellglobalred(E)[1] != 120, next);
        my(ap = vector(5, j, ellap(E, prime(j+3))));
        if(ap == t1 && found1 == 0,
          found1 = [0, a2, 0, a4, a6];
          printf("FOUND 120a1 = %s (N=120, ap=%s)\n", Str(found1), Str(ap));
        );
        if(ap == t2 && found2 == 0,
          found2 = [0, a2, 0, a4, a6];
          printf("FOUND 120b1 = %s (N=120, ap=%s)\n", Str(found2), Str(ap));
        );
        if(found1 != 0 && found2 != 0, break(3));
      );
    );
  );
  return([found1, found2]);
};

close_r27_r183() = {
  my(c120 = find_120());
  my(E15a  = ellinit([1, 1, 1, -10, -10]));
  my(E24a  = ellinit([0, -1, 0, -4, 4]));
  my(E30a  = ellinit([1, 0, 1, 1, 2]));
  my(E40a  = ellinit([0, 0, 0, -7, -6]));
  my(E120a = ellinit(c120[1]));
  my(E120b = ellinit(c120[2]));
  \\ Also include 20a1 just in case (even though f_2 != 2, including it is strictly stronger!)
  my(E20a  = ellinit([0, 1, 0, 4, 4]));
  my(all_E3 = [E15a, E20a, E24a, E30a, E40a, E120a, E120b]);

  my(primes_p = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]);
  my(rlist = [27, 183]);
  my(ok_cnt = 0);

  for(ri = 1, 2,
    my(r = rlist[ri]);
    my(e_idx = if(r == 27, -1, 1));
    my(o_idx = if(r == 27, 2, -2));
    my(z_idx = if(r == 27, 3, -3)); \\ The 2^c 3^d 5^e factor (c >= 3) that vanishes at M = -+3!
    my(certs = []);
    for(pi = 1, #primes_p,
      my(p = primes_p[pi], elim_q = 0);
      for(k = 1, 1500,
        my(q = 2*k*p + 1);
        if(!isprime(q), next);
        \\ Require ALL curves in all_E3 to have a_q != +-2 (mod p)!
        \\ This simultaneously rules out q | (M+e_idx), q | (M+o_idx), AND q | (M+z_idx)!
        my(bad_mult = 0);
        for(ei = 1, #all_E3,
          my(apq = ellap(all_E3[ei], q));
          if((apq - 2) % p == 0 || (apq + 2) % p == 0, bad_mult = 1; break);
        );
        if(bad_mult, next);
        my(aq24 = ellap(E24a, q));

        my(g = znprimroot(q));
        my(pows = vector(2*k, j, lift(g^(p*j))));
        my(powset = Set(pows));
        my(ok = 0);
        for(ui = 1, #pows,
          my(U = pows[ui]);
          my(Mmod = lift(Mod(U - o_idx, q)));
          my(EV = lift(Mod(Mmod + e_idx, q)));
          my(V = lift(Mod(EV, q) / Mod(4, q)));
          if(V == 0 || !setsearch(powset, V), next);
          \\ Forbid M + z_idx == 0 (mod q) via E_3!
          if((Mmod + z_idx) % q == 0, next);
          my(aq1 = aq_frey(U, -EV, q));
          my(aq2 = aq_frey(-U, EV, q));
          if((aq1 - aq24) % p == 0 || (aq2 - aq24) % p == 0,
            ok = 1; break;
          );
        );
        if(!ok, elim_q = q; break);
      );
      if(elim_q > 0, ok_cnt++; certs = concat(certs, [[p, elim_q]]),
        printf("  FAIL r=%d a=2 p=%d\n", r, p));
    );
    printf("r=%3d, a=2: %d/10 primes ELIMINATED! certs = %s\n", r, #certs, Str(certs));
  );
  printf("\nFINAL r=27,183 (a=2) SUMMARY: %d / 20 ELIMINATED!\n", ok_cnt);
};

close_r27_r183();
quit
