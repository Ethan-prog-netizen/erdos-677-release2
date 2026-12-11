# Erdős Problem #677 — Release 2
## Wall 3 ($k = 7$): Uniform Modular Closure of $Q_6(M) = d y^p$ ($\forall p \ge 5$), Coupled Two-Frey Kraus Closure of $P_7(M) = d y^p$ ($11 \le p \le 43$), & Disjointness-Enforcing ($M - N = d \ge 7$) Identities

**Author:** Ethan Cheung (`@Ethan-prog-netizen`)

## 1. Summary of Verified Results

### A. Uniform Closure of $Q_6(M) = d \cdot y^p$ ($d$ $5$-smooth) for ALL Primes $p \ge 5$
- **Pure Lean 4 Reduction (`Erdos677Prompt50/Erdos677Prompt50/Q6UniformStratum.lean`)**:
  For every integer $M \ge 8$ and every $p \ge 3$, every residue class $M \bmod 15$ (15/15 = 100%) yields a pair $(M+i, M+j) \subset \{M-3, M-2, M-1, M+1, M+2, M+3\}$ with $\gcd(M+i, 15) = \gcd(M+j, 15) = 1$ and $j - i \in \{1, 2, 4\}$.
  Combined with the elementary gap lemma $y^p - x^p \ge 7$ (for $1 \le x < y$, $p \ge 3$), this unconditionally reduces every $M \ge 8$ to a **nontrivial primitive solution** of
  $$u^p \pm 1 = 2^\alpha v^p \qquad (u, v \ge 1 \text{ odd}, \; \alpha \ge 1, \; (u, v, \alpha) \neq (1, 1, 1)).$$
- **Unconditional Closure for ALL Primes $p \ge 5$**:
  By **Wiles (1995)** ($\alpha \equiv 0 \pmod p$), **Darmon–Merel (1997)** ($\alpha = 1$), and **Ribet (1997)** ($2 \le \alpha < p$), no nontrivial solution exists for any prime $p \ge 5$. PARI/GP independently verifies $\dim S_2^{\mathrm{new}}(\Gamma_0(N)) = 0$ for $N \in \{2, 4, 8, 16\}$ and $\dim S_2^{\mathrm{new}}(\Gamma_0(32)) = 1$.
  Checking $M \in \{4, 5, 6, 7\}$ (formalized in Lean 4) yields **$M = 7$ uniquely** ($Q_6(7) = 86400 = 2^7 \cdot 3^3 \cdot 5^2$).

### B. Full $P_7(M) = d \cdot y^p$ ($d$ $7$-smooth, WITHOUT assuming $7 \mid M$)
- **Pure Lean 4 Mod-105 / Mod-210 Trichotomy (`Erdos677Prompt50/Erdos677Prompt50/P7Mod210Reduction.lean`)**:
  - **194 / 210 classes** have a pure-power-of-2 pair at distance $\in \{1, 2, 4\}$ $\implies$ **uniformly closed for ALL primes $p \ge 5$** via Wiles + Darmon–Merel + Ribet.
  - **2 / 210 classes** ($M \bmod 210 \in \{26, 184\}$) have odd pure $p$-th powers $M - 3 = x^p, M + 3 = y^p$ differing by $6$ $\implies$ **elementarily closed for ALL $p \ge 3$** in pure Lean 4 (`p7_gap6_odd_impossible`).
  - **2 / 210 classes** ($M \bmod 210 \in \{79, 131\}$) have $M - 3, M, M + 3$ all coprime to $105$ with $M$ odd and $M \pm 3$ even, yielding $(M-3)+(M+3) = 2M \implies X^p + 2^\alpha Y^p = Z^p$ $\implies$ **uniformly closed for ALL primes $p \ge 5$** via Wiles + Darmon–Merel + Ribet.
  - **12 / 210 exceptional classes** ($M \bmod 210 \in \{8, 9, 27, 78, 96, 97, 113, 114, 132, 183, 201, 202\}$) all yield $u^p - 2^a v^p = \pm 3$ ($u, v$ odd, $a \ge 1$):
    - **$a \ge 4$**: Lowered Frey conductor $N \in \{3, 6\}$ with $\dim S_2^{\mathrm{new}}(\Gamma_0(3)) = \dim S_2^{\mathrm{new}}(\Gamma_0(6)) = 0$ $\implies$ **unconditionally closed for ALL primes $p \ge 5$**.
    - **$a = 3$**: Single-equation Kraus at $N = 24$ (`24a1`) closes **all 10 primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$** (20/20 certificates).
    - **$a \in \{1, 2\}$**: Single-equation Kraus cannot kill the trivial-solution newforms (`24a1`, `96a1`, `96b1`) because of phantom negative/zero-block solutions $M \in \{-4, -3, -2, 0, 1, 2, 3\}$. Coupling the 7-factor prime supports with a **second Frey curve** $E_2$ (forbidding $q \mid (M+j)$ against **all 5** rational newforms of every level dividing $96$: `24a1, 32a1, 48a1, 96a1, 96b1`) — and $E_3$ (forbidding $q \mid (M \pm 3)$ against **all 7** rational newforms of every level dividing $120$: `15a1, 20a1, 24a1, 30a1, 40a1, 120a1, 120b1`) for $r \in \{27, 183\}, a = 2$ — eliminates **240 / 240 (100%)** of all $(r, a, p)$ cases for **$p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$**.

### C. Disjointness-Enforcing ($M - N = d \ge 7$) Identities Escaping $(11, 10)$
- **Pure Lean 4 Theorems (`Erdos677Prompt50/Erdos677Prompt50/DisjointnessIdentities.lean`)**:
  1. **Archimedean Cone Separation**: Enforcing $M \ge N + 7$ strictly excludes $(11, 10)$ *a priori* and forces **$N \ge 68, M \ge 75$ on $C_2$** (`c2_disjoint_forces_N_ge_68`) and **$N \ge 167, M \ge 174$ on $C_{4/3}$** (`c43_disjoint_forces_N_ge_167`).
  2. **Main-Diagonal Exact Divisibility**: $B P_7(M) = A P_7(N) \implies (M - N) \mid (A - B) P_7(N)$; on $C_2$ and $C_{4/3}$, $d \mid P_7(N)$, giving the exact main-diagonal GCD identity $H_0 = \prod_{j=-3}^3 g_{jj} = d_{>7}$.
  3. **Shifted-Diagonal Divisibilities on $C_2$**:
     - $(d - 1) \mid (N - 10) (N - 2)(N - 1) N (N + 1)(N + 2)(N + 3)$ (degenerates to $0 \mid 0$ at $(11, 10)$; non-degenerate $d - 1 \ge 6, N - 10 \ge 58$ for $d \ge 7$).
     - $(d + 1) \mid (N + 10) (N - 3)(N - 2)(N - 1) N (N + 1)(N + 2)$.
- **Honest Scope Boundary**: While these identities strictly separate $d \ge 7$ from $(11, 10)$ and force $1 \le g_{ij} \le d + i - j$ with $\prod_{i,j} g_{ij} \mid P_{13}(d)$, an unconditional global height bound for general flat squarefree $K_{7,7}$ on $C_2$ remains open.

## 2. One-Command Reproducibility

Requires **Lean 4.14.0** (`elan` / `lake`), **PARI/GP** ($\ge 2.15$), and **Python 3**.

```bash
python3 scripts/audit_all.py
```

This single script:
1. Scans all Lean 4 source files for forbidden tokens (`sorry`, `axiom`, `native_decide`, `admit`), compiles `Erdos677Prompt50/` with `lake build`, and runs `#print axioms` on all 8 main theorems.
2. Independently verifies the mod-30 $Q_6$ and mod-210 $P_7$ residue classifications in Python.
3. Runs `scripts/audit_kraus_full.gp` in PARI/GP to exhaustively check all divisors of $32, 96, 120$, match all 11 rational newform curves 1-to-1 against `mfeigenbasis`, and regenerate all 260/260 Kraus certificates in `certificates/kraus_certificates_p11_to_p43.json`.
4. Independently verifies the Route B Archimedean cone thresholds on $C_2$ and $C_{4/3}$.
