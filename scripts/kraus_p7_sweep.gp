\\ Kraus auxiliary-prime elimination for P_7(M) = d * y^p (d 7-smooth), 12 remaining classes mod 210
\\ Equation (I): u^p - 2^a v^p = sgn * 3 (a in {1, 2, 3}, sgn in {+1, -1})

aq_frey(A, B, q) = {
  my(e = ellinit([0, B - A, 0, -A*B, 0] * Mod(1, q)));
  return(q + 1 - ellcard(e));
};

run_kraus() = {
  my(M24 = mfinit([24, 2], 0), E24 = mfeigenbasis(M24));
  my(M96 = mfinit([96, 2], 0), E96 = mfeigenbasis(M96));
  my(primes_p = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]);
  my(cases = [[1, 1, E96], [1, -1, E96], [2, 1, E24], [2, -1, E24], [3, 1, E24], [3, -1, E24]]);

  for(ci = 1, #cases,
    my(a = cases[ci][1], sgn = cases[ci][2], flist = cases[ci][3]);
    printf("\n=== Case a=%d, u^p - 2^%d v^p = %+d (N=%d, #newforms=%d) ===\n", a, a, sgn*3, if(a==1,96,24), #flist);
    for(pi = 1, #primes_p,
      my(p = primes_p[pi], surv_f = 0, certs = []);
      for(fi = 1, #flist,
        my(f = flist[fi], elim_q = 0);
        for(k = 1, 30,
          my(q = 2*k*p + 1);
          if(!isprime(q), next);
          my(aqf = mfcoef(f, q));
          if((aqf - 2) % p == 0 || (aqf + 2) % p == 0, next);
          my(g = znprimroot(q));
          my(pows = vector(2*k, j, lift(g^(p*j))));
          my(powset = Set(pows));
          my(ok = 0);
          for(ui = 1, #pows,
            my(U = pows[ui]);
            my(V = lift(Mod(U - sgn*3, q) / Mod(2^a, q)));
            if(V == 0 || !setsearch(powset, V), next);
            my(aq1 = aq_frey(U, -2^a * V, q));
            my(aq2 = aq_frey(-U, 2^a * V, q));
            if((aq1 - aqf) % p == 0 || (aq2 - aqf) % p == 0,
              ok = 1; break;
            );
          );
          if(!ok, elim_q = q; break);
        );
        if(elim_q == 0, surv_f++, certs = concat(certs, [elim_q]));
      );
      if(surv_f == 0,
        printf("  p = %2d: ELIMINATED! (aux primes q = %s)\n", p, Str(certs));
      ,
        printf("  p = %2d: %d/%d newform(s) survived (certs for killed: %s)\n", p, surv_f, #flist, Str(certs));
      );
    );
  );
};

run_kraus();
quit
