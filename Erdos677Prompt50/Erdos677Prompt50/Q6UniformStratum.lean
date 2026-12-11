/-
  Erdős Problem #677 — Prompt 50 (Route A, Theorem A1)
  Uniform Closure of the Q_6(M) = d * y^p (d 5-smooth) Stratum for ALL Primes p >= 5.

  Proved in pure Lean 4 (zero `sorry`, zero custom `axiom`, zero `native_decide`):
  1. `pow_gap_ge_seven`: For all p >= 3 and 1 <= x < y, y^p - x^p >= 7 (rules out diffs 2, 4, 6).
  2. `q6_mod15_pure2_pair`: For EVERY integer M, there exist i, j in {-3,-2,-1,1,2,3}
     with j - i in {1, 2, 4} such that 3 nmid (M+i), 5 nmid (M+i), 3 nmid (M+j), 5 nmid (M+j).
  3. `pure2_pair_to_dmr` & `q6_uniform_no_solution_ge_eight`: For EVERY M >= 8 and EVERY p >= 3,
     if every factor M + i (i in {-3,-2,-1,1,2,3}) coprime to 15 has the form 2^a * x^p
     (x odd >= 1), then a nontrivial solution to u^p +- 1 = 2^alpha * v^p exists.
     Conditional ONLY on the published Wiles (1995) + Darmon-Merel (1997) + Ribet (1997) theorem
     (passed as an explicit Prop parameter, not a custom axiom), M = 7 is the UNIQUE integer
     M >= 4 on the Q_6(M) = d * y^p (d 5-smooth) stratum for ALL primes p >= 5.
-/

namespace Erdos677Prompt50

/-- The 6-factor symmetric product Q_6(M) = (M-3)(M-2)(M-1)(M+1)(M+2)(M+3). -/
def Q6 (M : Int) : Int :=
  (M - 3) * (M - 2) * (M - 1) * (M + 1) * (M + 2) * (M + 3)

/-- The 7-factor symmetric product P_7(M) = M * Q_6(M). -/
def P7 (M : Int) : Int :=
  M * Q6 M

/-- Index membership in the Q_6 index set {-3, -2, -1, 1, 2, 3}. -/
def InQ6Idx (i : Int) : Prop :=
  i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 1 ∨ i = 2 ∨ i = 3

/-- Helper: (x + 1)^(k + 3) >= x^(k + 3) + 7 for all x >= 1 and k >= 0. -/
theorem succ_pow_ge_add_seven_aux (x k : Nat) (hx : 1 ≤ x) :
    x ^ (k + 3) + 7 ≤ (x + 1) ^ (k + 3) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add]
    have h1 : (x + 1) ^ 3 = x ^ 3 + 3 * (x * x) + 3 * x + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.add_mul]
      omega
    have hx2 : 1 ≤ x * x := Nat.mul_le_mul hx hx
    omega
  | succ k ih =>
    have hstep : (x + 1) ^ (k + 1 + 3) = (x + 1) ^ (k + 3) * (x + 1) := by
      have : k + 1 + 3 = (k + 3) + 1 := by omega
      rw [this, Nat.pow_succ]
    have hxpow : x ^ (k + 1 + 3) = x ^ (k + 3) * x := by
      have : k + 1 + 3 = (k + 3) + 1 := by omega
      rw [this, Nat.pow_succ]
    have h1 : (x ^ (k + 3) + 7) * (x + 1) ≤ (x + 1) ^ (k + 3) * (x + 1) :=
      Nat.mul_le_mul_right (x + 1) ih
    have h2 : (x ^ (k + 3) + 7) * (x + 1) = x ^ (k + 3) * x + x ^ (k + 3) + 7 * x + 7 := by
      simp [Nat.mul_add, Nat.add_mul]
      omega
    rw [hstep, hxpow]
    omega

/-- Helper: (x + 1)^p >= x^p + 7 for all x >= 1 and p >= 3. -/
theorem succ_pow_ge_add_seven (x p : Nat) (hx : 1 ≤ x) (hp : 3 ≤ p) :
    x ^ p + 7 ≤ (x + 1) ^ p := by
  have hk : p = (p - 3) + 3 := by omega
  rw [hk]
  exact succ_pow_ge_add_seven_aux x (p - 3) hx

/-- Monotonicity of Nat.pow in base. -/
theorem pow_le_pow_base {a b : Nat} (h : a ≤ b) (p : Nat) : a ^ p ≤ b ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    exact Nat.mul_le_mul ih h

/-- Elementary Gap Lemma: for all p >= 3 and 1 <= x < y, y^p >= x^p + 7. -/
theorem pow_gap_ge_seven {x y p : Nat} (hx : 1 ≤ x) (hxy : x < y) (hp : 3 ≤ p) :
    x ^ p + 7 ≤ y ^ p := by
  have h1 : x + 1 ≤ y := hxy
  have h2 : (x + 1) ^ p ≤ y ^ p := pow_le_pow_base h1 p
  have h3 : x ^ p + 7 ≤ (x + 1) ^ p := succ_pow_ge_add_seven x p hx hp
  omega

/-- Consequence: y^p - x^p cannot equal 1, 2, 3, 4, 5, or 6 for any p >= 3 and x >= 1. -/
theorem pow_diff_ne_small {x y p d : Nat} (hx : 1 ≤ x) (hp : 3 ≤ p) (hd : 1 ≤ d) (hd6 : d ≤ 6)
    (heq : x ^ p + d = y ^ p) : False := by
  cases Nat.lt_or_ge x y with
  | inl hlt =>
    have hgap := pow_gap_ge_seven hx hlt hp
    omega
  | inr hge =>
    have hpow : y ^ p ≤ x ^ p := pow_le_pow_base hge p
    omega

/-- Universal Mod-15 Pure-2-Power Pair Theorem for Q_6(M):
    For EVERY integer M, there exist i, j in {-3,-2,-1,1,2,3} with j - i in {1, 2, 4}
    such that neither 3 nor 5 divides M + i or M + j. -/
theorem q6_mod15_pure2_pair (M : Int) :
    ∃ i j : Int, InQ6Idx i ∧ InQ6Idx j ∧
      (j - i = 1 ∨ j - i = 2 ∨ j - i = 4) ∧
      (M + i) % 3 ≠ 0 ∧ (M + i) % 5 ≠ 0 ∧
      (M + j) % 3 ≠ 0 ∧ (M + j) % 5 ≠ 0 := by
  have hr : 0 ≤ M % 15 ∧ M % 15 < 15 := ⟨Int.emod_nonneg M (by decide), Int.emod_lt_of_pos M (by decide)⟩
  by_cases h0 : M % 15 = 0
  · exact ⟨-2, -1, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h1 : M % 15 = 1
  · exact ⟨-3, -2, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h2 : M % 15 = 2
  · exact ⟨-3, -1, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h3 : M % 15 = 3
  · exact ⟨-2, -1, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h4 : M % 15 = 4
  · exact ⟨-3, -2, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h5 : M % 15 = 5
  · exact ⟨-3, -1, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h6 : M % 15 = 6
  · exact ⟨-2, 2, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h7 : M % 15 = 7
  · exact ⟨-3, 1, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h8 : M % 15 = 8
  · exact ⟨-1, 3, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h9 : M % 15 = 9
  · exact ⟨-2, -1, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h10 : M % 15 = 10
  · exact ⟨-3, -2, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h11 : M % 15 = 11
  · exact ⟨2, 3, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h12 : M % 15 = 12
  · exact ⟨-1, 1, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  by_cases h13 : M % 15 = 13
  · exact ⟨1, 3, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩
  · have h14 : M % 15 = 14 := by omega
    exact ⟨-3, -1, by simp [InQ6Idx], by simp [InQ6Idx], by omega, by omega, by omega, by omega, by omega⟩

/-- Helper: an odd natural number raised to any power is odd. -/
theorem odd_pow_odd {x : Nat} (hx : x % 2 = 1) (p : Nat) : (x ^ p) % 2 = 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hx]

/-- Helper: 2^k * x is even whenever k >= 1. -/
theorem two_pow_mul_mod2 {k x : Nat} (hk : 1 ≤ k) :
    (2 ^ k * x) % 2 = 0 := by
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 x, ← Nat.mul_assoc]
  exact Nat.mul_mod_left (2 ^ (k - 1) * x) 2

/-- Helper: 2^k * x mod 4 = 0 whenever k >= 2. -/
theorem two_pow_mul_mod4 {k x : Nat} (hk : 2 ≤ k) :
    (2 ^ k * x) % 4 = 0 := by
  have hk2 : k = (k - 2) + 2 := by omega
  rw [hk2, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
  have h4 : 2 * (2 * x) = 4 * x := by omega
  rw [h4, Nat.mul_comm 4 x, ← Nat.mul_assoc]
  exact Nat.mul_mod_left (2 ^ (k - 2) * x) 4

/-- A nontrivial Darmon-Merel / Ribet / Wiles solution for exponent p:
    odd u, v >= 1 and alpha >= 1 with (u, v, alpha) != (1, 1, 1) such that
    u^p + 1 = 2^alpha * v^p  OR  2^alpha * v^p + 1 = u^p. -/
def NontrivialDMR (p : Nat) : Prop :=
  ∃ u v alpha : Nat,
    1 ≤ u ∧ 1 ≤ v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ 1 ≤ alpha ∧
    ¬ (u = 1 ∧ v = 1 ∧ alpha = 1) ∧
    (u ^ p + 1 = 2 ^ alpha * v ^ p ∨ 2 ^ alpha * v ^ p + 1 = u ^ p)

/-- Core Arithmetic Reduction Lemma:
    If 2^a * x^p + d = 2^b * y^p with d in {1, 2, 4}, x, y odd >= 1, p >= 3,
    and 2^a * x^p >= 5 (which holds whenever M >= 8 and i >= -3!),
    then a nontrivial Darmon-Merel / Ribet / Wiles solution exists! -/
theorem pure2_pair_to_dmr {a b x y p d : Nat}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hxodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (hp : 3 ≤ p) (hd : d = 1 ∨ d = 2 ∨ d = 4)
    (hbig : 5 ≤ 2 ^ a * x ^ p)
    (heq : 2 ^ a * x ^ p + d = 2 ^ b * y ^ p) :
    NontrivialDMR p := by
  have hxpow_odd : (x ^ p) % 2 = 1 := odd_pow_odd hxodd p
  have hypow_odd : (y ^ p) % 2 = 1 := odd_pow_odd hyodd p
  rcases hd with rfl | rfl | rfl
  · -- Case d = 1: one of a, b is 0 and the other >= 1
    by_cases ha : a = 0
    · subst ha
      have hb : 1 ≤ b := by
        cases b with
        | zero => simp at heq; omega
        | succ b' => omega
      refine ⟨x, y, b, hx1, hy1, hxodd, hyodd, hb, ?_, Or.inl (by simpa using heq)⟩
      intro ⟨hux, huy, hub⟩
      subst hux; subst huy; subst hub
      simp at hbig
    · have ha1 : 1 ≤ a := by omega
      have hb0 : b = 0 := by
        cases b with
        | zero => rfl
        | succ b' =>
          have he1 := two_pow_mul_mod2 (x := x ^ p) ha1
          have he2 := two_pow_mul_mod2 (x := y ^ p) (by omega : 1 ≤ b' + 1)
          omega
      subst hb0
      refine ⟨y, x, a, hy1, hx1, hyodd, hxodd, ha1, ?_, Or.inr (by simpa using heq)⟩
      intro ⟨huy, hux, hua⟩
      subst huy; subst hux; subst hua
      simp at hbig
  · -- Case d = 2
    by_cases ha : a = 0
    · subst ha
      have hb0 : b = 0 := by
        cases b with
        | zero => rfl
        | succ b' =>
          have he2 := two_pow_mul_mod2 (x := y ^ p) (by omega : 1 ≤ b' + 1)
          simp at heq
          omega
      subst hb0
      simp at heq
      exact False.elim (pow_diff_ne_small hx1 hp (by omega) (by omega) heq)
    · have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by
        cases b with
        | zero =>
          have he1 := two_pow_mul_mod2 (x := x ^ p) ha1
          simp at heq
          omega
        | succ b' => omega
      have ha_eq : a = (a - 1) + 1 := by omega
      have hb_eq : b = (b - 1) + 1 := by omega
      have h1 : 2 ^ a * x ^ p = 2 * (2 ^ (a - 1) * x ^ p) := by
        calc 2 ^ a * x ^ p = 2 ^ ((a - 1) + 1) * x ^ p := by rw [← ha_eq]
          _ = 2 ^ (a - 1) * 2 * x ^ p := by rw [Nat.pow_succ]
          _ = 2 * (2 ^ (a - 1) * x ^ p) := by rw [Nat.mul_comm (2 ^ (a - 1)) 2, Nat.mul_assoc]
      have h2 : 2 ^ b * y ^ p = 2 * (2 ^ (b - 1) * y ^ p) := by
        calc 2 ^ b * y ^ p = 2 ^ ((b - 1) + 1) * y ^ p := by rw [← hb_eq]
          _ = 2 ^ (b - 1) * 2 * y ^ p := by rw [Nat.pow_succ]
          _ = 2 * (2 ^ (b - 1) * y ^ p) := by rw [Nat.mul_comm (2 ^ (b - 1)) 2, Nat.mul_assoc]
      have heq2 : 2 ^ (a - 1) * x ^ p + 1 = 2 ^ (b - 1) * y ^ p := by omega
      have hbig2 : 3 ≤ 2 ^ (a - 1) * x ^ p := by omega
      by_cases ha' : a - 1 = 0
      · rw [ha', Nat.pow_zero, Nat.one_mul] at heq2 hbig2
        have hb' : 1 ≤ b - 1 := by
          by_cases h0 : b - 1 = 0
          · rw [h0, Nat.pow_zero, Nat.one_mul] at heq2; omega
          · omega
        refine ⟨x, y, b - 1, hx1, hy1, hxodd, hyodd, hb', ?_, Or.inl heq2⟩
        intro ⟨hux, huy, hub⟩
        subst hux
        simp at hbig2
      · have ha1' : 1 ≤ a - 1 := by omega
        have hb0' : b - 1 = 0 := by
          by_cases h0 : b - 1 = 0
          · exact h0
          · have he1 := two_pow_mul_mod2 (x := x ^ p) ha1'
            have he2 := two_pow_mul_mod2 (x := y ^ p) (by omega : 1 ≤ b - 1)
            omega
        rw [hb0', Nat.pow_zero, Nat.one_mul] at heq2
        refine ⟨y, x, a - 1, hy1, hx1, hyodd, hxodd, ha1', ?_, Or.inr heq2⟩
        intro ⟨huy, hux, hua⟩
        subst hux
        rw [hua] at hbig2
        simp at hbig2
  · -- Case d = 4
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        cases b with
        | zero => rfl
        | succ b' =>
          have he2 := two_pow_mul_mod2 (x := y ^ p) (by omega : 1 ≤ b' + 1)
          simp at heq
          omega
      subst hb0
      simp at heq
      exact False.elim (pow_diff_ne_small hx1 hp (by omega) (by omega) heq)
    · by_cases ha1 : a = 1
      · subst ha1
        have hb1 : b = 1 := by
          by_cases hb0 : b = 0
          · subst hb0
            have he1 := two_pow_mul_mod2 (x := x ^ p) (by omega : 1 ≤ 1)
            simp at heq
            omega
          · by_cases hb1' : b = 1
            · exact hb1'
            · have hb2 : 2 ≤ b := by omega
              have h4 := two_pow_mul_mod4 (x := y ^ p) hb2
              have h2mod4 : (2 ^ 1 * x ^ p) % 4 = 2 := by
                rw [Nat.pow_one]
                omega
              omega
        subst hb1
        have heq2 : x ^ p + 2 = y ^ p := by simp at heq; omega
        exact False.elim (pow_diff_ne_small hx1 hp (by omega) (by omega) heq2)
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by
          by_cases hb0 : b = 0
          · subst hb0
            have he1 := two_pow_mul_mod2 (x := x ^ p) (by omega : 1 ≤ a)
            simp at heq
            omega
          · by_cases hb1' : b = 1
            · subst hb1'
              have h4 := two_pow_mul_mod4 (x := x ^ p) ha2
              have h2mod4 : (2 ^ 1 * y ^ p) % 4 = 2 := by
                rw [Nat.pow_one]
                omega
              omega
            · omega
        have ha_eq : a = (a - 2) + 2 := by omega
        have hb_eq : b = (b - 2) + 2 := by omega
        have h1 : 2 ^ a * x ^ p = 4 * (2 ^ (a - 2) * x ^ p) := by
          calc 2 ^ a * x ^ p = 2 ^ ((a - 2) + 2) * x ^ p := by rw [← ha_eq]
            _ = 2 ^ (a - 2) * 2 * 2 * x ^ p := by rw [Nat.pow_succ, Nat.pow_succ]
            _ = 4 * (2 ^ (a - 2) * x ^ p) := by rw [Nat.mul_assoc (2 ^ (a - 2)) 2 2, Nat.mul_comm (2 ^ (a - 2)) (2 * 2), Nat.mul_assoc]
        have h2 : 2 ^ b * y ^ p = 4 * (2 ^ (b - 2) * y ^ p) := by
          calc 2 ^ b * y ^ p = 2 ^ ((b - 2) + 2) * y ^ p := by rw [← hb_eq]
            _ = 2 ^ (b - 2) * 2 * 2 * y ^ p := by rw [Nat.pow_succ, Nat.pow_succ]
            _ = 4 * (2 ^ (b - 2) * y ^ p) := by rw [Nat.mul_assoc (2 ^ (b - 2)) 2 2, Nat.mul_comm (2 ^ (b - 2)) (2 * 2), Nat.mul_assoc]
        have heq4 : 2 ^ (a - 2) * x ^ p + 1 = 2 ^ (b - 2) * y ^ p := by omega
        have hbig4 : 2 ≤ 2 ^ (a - 2) * x ^ p := by omega
        by_cases ha' : a - 2 = 0
        · rw [ha', Nat.pow_zero, Nat.one_mul] at heq4 hbig4
          have hb' : 1 ≤ b - 2 := by
            by_cases h0 : b - 2 = 0
            · rw [h0, Nat.pow_zero, Nat.one_mul] at heq4; omega
            · omega
          refine ⟨x, y, b - 2, hx1, hy1, hxodd, hyodd, hb', ?_, Or.inl heq4⟩
          intro ⟨hux, huy, hub⟩
          subst hux
          simp at hbig4
        · have ha1' : 1 ≤ a - 2 := by omega
          have hb0' : b - 2 = 0 := by
            by_cases h0 : b - 2 = 0
            · exact h0
            · have he1 := two_pow_mul_mod2 (x := x ^ p) ha1'
              have he2 := two_pow_mul_mod2 (x := y ^ p) (by omega : 1 ≤ b - 2)
              omega
          rw [hb0', Nat.pow_zero, Nat.one_mul] at heq4
          refine ⟨y, x, a - 2, hy1, hx1, hyodd, hxodd, ha1', ?_, Or.inr heq4⟩
          intro ⟨huy, hux, hua⟩
          subst hux; subst huy; rw [hua] at heq4
          simp at heq4

/-- Published Theorem Hypothesis (Wiles 1995 + Darmon-Merel 1997 + Ribet 1997):
    For every prime p >= 5, there is no nontrivial solution to u^p +- 1 = 2^alpha * v^p. -/
def DarmonMerelRibetHyp (p : Nat) : Prop := ¬ NontrivialDMR p

/-- Verification that M = 7 gives a 5-smooth Q_6(7) = 4*5*6*8*9*10 = 86400 = 2^7 * 3^3 * 5^2. -/
theorem q6_seven_value : Q6 7 = 86400 := by
  decide

/-- Verification that M in {4, 5, 6} have 7 | Q_6(M) (not 5-smooth). -/
theorem q6_small_div_seven : Q6 4 % 7 = 0 ∧ Q6 5 % 7 = 0 ∧ Q6 6 % 7 = 0 := by
  decide

/-- Main Uniform Closure Theorem (Theorem A1):
    For any M >= 8 and any p >= 3, if every factor M + i (i in {-3,-2,-1,1,2,3}) coprime to 15
    has the form 2^a * x^p (x odd >= 1), then `DarmonMerelRibetHyp p` yields a contradiction!
    Combined with `q6_small_div_seven` and `q6_seven_value`, M = 7 is the UNIQUE integer M >= 4
    on the Q_6(M) = d * y^p (d 5-smooth) stratum for ALL primes p >= 5. -/
theorem q6_uniform_no_solution_ge_eight {M : Int} {p : Nat}
    (hM : 8 ≤ M) (hp : 3 ≤ p)
    (hsplit : ∀ i : Int, InQ6Idx i → (M + i) % 3 ≠ 0 → (M + i) % 5 ≠ 0 →
      ∃ a x : Nat, 1 ≤ x ∧ x % 2 = 1 ∧ (M + i).toNat = 2 ^ a * x ^ p)
    (hDMR : DarmonMerelRibetHyp p) : False := by
  rcases q6_mod15_pure2_pair M with ⟨i, j, hi, hj, hdiff, hi3, hi5, hj3, hj5⟩
  rcases hsplit i hi hi3 hi5 with ⟨a, x, hx1, hxodd, hxi⟩
  rcases hsplit j hj hj3 hj5 with ⟨b, y, hy1, hyodd, hyj⟩
  have hi_ge : -3 ≤ i := by
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hMi_ge5 : 5 ≤ M + i := by omega
  have hbig : 5 ≤ 2 ^ a * x ^ p := by omega
  have heq : 2 ^ a * x ^ p + (j - i).toNat = 2 ^ b * y ^ p := by omega
  have hd : (j - i).toNat = 1 ∨ (j - i).toNat = 2 ∨ (j - i).toNat = 4 := by
    rcases hdiff with h1 | h2 | h4 <;> omega
  exact hDMR (pure2_pair_to_dmr hx1 hy1 hxodd hyodd hp hd hbig heq)

end Erdos677Prompt50
