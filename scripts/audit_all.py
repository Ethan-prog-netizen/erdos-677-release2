#!/usr/bin/env python3
"""
Independent From-Scratch Audit Script for Erdős Problem #677 — Release 2
(Wall 3: Uniform Modular Closure of Q_6, Coupled Two-Frey Kraus Closure of P_7,
 and Disjointness-Enforcing Identities for M - N = d >= 7)

Verifies:
  1. Pure Lean 4.14.0 build & axiom cleanliness (zero sorry, zero custom axiom, zero native_decide).
  2. Independent Python verification of mod-30 Q_6(M) and mod-210 P_7(M) reductions.
  3. Independent PARI/GP verification of:
     - All zero-dimensional S_2^new(Gamma_0(N)) levels dividing 32, 96, 120.
     - 1-to-1 mfeigenbasis trace & conductor match for ALL 11 rational newforms across
       N in {15, 20, 24, 30, 32, 40, 48, 96, 120}.
     - Strengthened 260/260 Kraus auxiliary-prime certificates for p in {11..43}, checking
       ALL 5 newforms dividing 96 (24a1, 32a1, 48a1, 96a1, 96b1) for E_2 and ALL 7 newforms
       dividing 120 (15a1, 20a1, 24a1, 30a1, 40a1, 120a1, 120b1) for E_3.
  4. Independent Python verification of Route B disjointness-enforcing identities on C_2 and C_{4/3}.
"""

import json
import os
import re
import subprocess
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
LEAN_DIR = BASE / "Erdos677Prompt50"
SCRIPTS_DIR = BASE / "scripts"
CERTS_DIR = BASE / "certificates"
ENV = os.environ.copy()
elan_bin = Path.home() / ".elan" / "bin"
if elan_bin.is_dir():
    ENV["PATH"] = f"{elan_bin}:" + ENV.get("PATH", "")


def check_lean_project():
    print("=== [AUDIT 1] PURE LEAN 4 BUILD & AXIOM AUDIT ===")
    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    lean_files = [f for f in lean_files if ".lake" not in f.parts and f.name != "lakefile.lean"]
    forbidden = [r"\bsorry\b", r"\baxiom\b", r"\bnative_decide\b", r"\badmit\b"]
    for lf in lean_files:
        txt = lf.read_text(encoding="utf-8")
        txt_clean = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        txt_clean = re.sub(r"--.*", "", txt_clean)
        for pat in forbidden:
            if re.search(pat, txt_clean):
                raise AssertionError(f"FORBIDDEN TOKEN {pat} FOUND IN {lf}!")
        print(f"  [OK] {lf.relative_to(LEAN_DIR)}: zero sorry/axiom/native_decide/admit")

    res = subprocess.run(["lake", "build"], cwd=LEAN_DIR, env=ENV, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout, res.stderr)
        raise AssertionError("lake build FAILED!")
    print("  [OK] lake build succeeded with exit code 0")

    axiom_check = """
import Erdos677Prompt50
#print axioms Erdos677Prompt50.q6_uniform_no_solution_ge_eight
#print axioms Erdos677Prompt50.p7_mod105_classification
#print axioms Erdos677Prompt50.p7_case1_reduces_to_dmr
#print axioms Erdos677Prompt50.p7_gap6_odd_impossible
#print axioms Erdos677Prompt50.c2_disjoint_forces_N_ge_68
#print axioms Erdos677Prompt50.c43_disjoint_forces_N_ge_167
#print axioms Erdos677Prompt50.c2_shifted_diag_minus1
#print axioms Erdos677Prompt50.c2_shifted_diag_plus1
"""
    chk = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=axiom_check,
        cwd=LEAN_DIR,
        env=ENV,
        capture_output=True,
        text=True,
    )
    if chk.returncode != 0:
        print(chk.stdout, chk.stderr)
        raise AssertionError("Axiom check FAILED!")
    for line in chk.stdout.strip().splitlines():
        print("  [AXIOM]", line)
        assert "sorryAx" not in line, f"sorryAx detected: {line}"
        assert "Lean.ofReduceBool" not in line, f"native_decide axiom detected: {line}"
    print("  [OK] All 8 main theorems depend ONLY on standard Lean core axioms!")


def check_mod_reductions():
    print("\n=== [AUDIT 2] INDEPENDENT PYTHON CHECK OF MOD-30 Q_6 AND MOD-210 P_7 ===")
    for r in range(30):
        pure2 = [i for i in [-3, -2, -1, 1, 2, 3] if (r + i) % 3 != 0 and (r + i) % 5 != 0]
        assert any((j - i) in (1, 2, 4) for idx, i in enumerate(pure2) for j in pure2[idx + 1:]), f"Q6 failed at r={r}"
    print("  [OK] Q_6(M): 30/30 residue classes mod 30 have pure-2-power pair with diff in {1, 2, 4}")

    c1, c2_odd, c2_even, c3 = [], [], [], []
    for r in range(210):
        pure2 = [i for i in [-3, -2, -1, 0, 1, 2, 3] if (r + i) % 3 != 0 and (r + i) % 5 != 0 and (r + i) % 7 != 0]
        if any((j - i) in (1, 2, 4) for idx, i in enumerate(pure2) for j in pure2[idx + 1:]):
            c1.append(r)
        elif -3 in pure2 and 0 in pure2 and 3 in pure2:
            if (r - 3) % 2 == 1:
                c2_odd.append(r)
            else:
                c2_even.append(r)
        else:
            assert len(pure2) == 2 and pure2[1] - pure2[0] == 3
            assert (r + pure2[0]) % 2 != (r + pure2[1]) % 2
            c3.append(r)
    assert len(c1) == 194 and c2_odd == [26, 184] and c2_even == [79, 131]
    assert c3 == [8, 9, 27, 78, 96, 97, 113, 114, 132, 183, 201, 202]
    print("  [OK] P_7(M) mod 210: 194 Case-1 (DMR) + 2 Case-2a (elem gap-6) + 2 Case-2b (AP DMR) + 12 Case-3 (gap-3) = 210")


def check_pari_gp_certificates():
    print("\n=== [AUDIT 3] INDEPENDENT PARI/GP MODULAR-FORM & KRAUS CERTIFICATE AUDIT ===")
    gp_code = r"""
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
"""
    SCRIPTS_DIR.mkdir(exist_ok=True)
    CERTS_DIR.mkdir(exist_ok=True)
    gp_file = SCRIPTS_DIR / "audit_kraus_full.gp"
    gp_file.write_text(gp_code, encoding="utf-8")
    res = subprocess.run(["gp", "-q", str(gp_file)], capture_output=True, text=True)
    if res.returncode != 0 or "GP_OK: ALL 260/260 KRAUS CERTIFICATES VERIFIED!" not in res.stdout:
        print(res.stdout, res.stderr)
        raise AssertionError("PARI/GP audit FAILED!")

    certs_a3 = []
    certs_a12 = []
    for line in res.stdout.splitlines():
        if line.startswith("GP_OK:"):
            print("  [OK]", line)
        elif line.startswith("CERT_A3:"):
            m = re.match(r"CERT_A3: sgn=(-?\d+) p=(\d+) q=(\d+)", line)
            certs_a3.append({"sgn": int(m.group(1)), "p": int(m.group(2)), "q": int(m.group(3))})
        elif line.startswith("CERT_A12:"):
            m = re.match(r"CERT_A12: r=(\d+) a=(\d+) p=(\d+) q=\[(.*)\]", line)
            qs = [int(x.strip()) for x in m.group(4).split(",")]
            certs_a12.append({"r": int(m.group(1)), "a": int(m.group(2)), "p": int(m.group(3)), "aux_primes_q": qs})

    assert len(certs_a3) == 20, f"Expected 20 a=3 certs, got {len(certs_a3)}"
    assert len(certs_a12) == 240, f"Expected 240 a in {{1,2}} certs, got {len(certs_a12)}"
    out_json = CERTS_DIR / "kraus_certificates_p11_to_p43.json"
    out_json.write_text(json.dumps({
        "primes_verified": [11, 13, 17, 19, 23, 29, 31, 37, 41, 43],
        "a_ge_4_status": "UNCONDITIONALLY CLOSED FOR ALL p >= 5 (lowered level N in {3, 6}, dim S_2^new = 0)",
        "e2_newforms_checked": ["24a1", "32a1", "48a1", "96a1", "96b1"],
        "e3_newforms_checked": ["15a1", "20a1", "24a1", "30a1", "40a1", "120a1", "120b1"],
        "a3_certificates_count": len(certs_a3),
        "a12_certificates_count": len(certs_a12),
        "a3_certificates": certs_a3,
        "a12_certificates": certs_a12,
    }, indent=2), encoding="utf-8")
    print(f"  [OK] Saved all {len(certs_a3) + len(certs_a12)} verified Kraus certificates to certificates/{out_json.name}")


def check_route_b():
    print("\n=== [AUDIT 4] INDEPENDENT PYTHON CHECK OF ROUTE B DISJOINTNESS IDENTITIES ===")
    def P7(x):
        return (x - 3) * (x - 2) * (x - 1) * x * (x + 1) * (x + 2) * (x + 3)
    assert P7(11) == 2 * P7(10)
    assert all(P7(n + 7) > 2 * P7(n) for n in range(4, 68))
    assert P7(68 + 7) <= 2 * P7(68)
    assert all(3 * P7(n + 7) > 4 * P7(n) for n in range(4, 167))
    assert 3 * P7(167 + 7) <= 4 * P7(167)
    print("  [OK] C_2 Archimedean cone: N >= 68, M >= 75 (strictly excludes (11, 10))")
    print("  [OK] C_{4/3} Archimedean cone: N >= 167, M >= 174")


if __name__ == "__main__":
    check_lean_project()
    check_mod_reductions()
    check_pari_gp_certificates()
    check_route_b()
    print("\nALL 4 INDEPENDENT AUDITS PASSED 100%!")
