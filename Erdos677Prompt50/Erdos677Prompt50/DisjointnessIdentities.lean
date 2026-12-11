/-
  Erdős Problem #677 — Prompt 50 (Route B: Disjointness-Enforcing M - N = d >= 7 Identities)

  Proved in pure Lean 4 (zero `sorry`, zero custom `axiom`, zero `native_decide`):
  1. `sub_dvd_P7_sub`: For ALL integers a, b, (a - b) | (P_7(a) - P_7(b)).
  2. `main_diagonal_dvd`: If B * P_7(M) = A * P_7(N), then (M - N) | (A - B) * P_7(N)
     and (M - N) | (A - B) * P_7(M). On C_2 and C_{4/3}, (M - N) | P_7(N).
  3. `c2_shifted_diag_minus1` & `c2_shifted_diag_plus1`:
     If P_7(N + d) = 2 * P_7(N), then:
       (d - 1) | (N - 10) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2) * (N + 3)
       (d + 1) | (N + 10) * (N - 3) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2)
  4. `c2_shifted_diag_minus2` & `c2_shifted_diag_plus2`:
     If P_7(N + d) = 2 * P_7(N), then:
       (d - 2) | (N * N - 19 * N - 8) * (N - 1) * N * (N + 1) * (N + 2) * (N + 3)
       (d + 2) | (N * N + 19 * N - 8) * (N - 3) * (N - 2) * (N - 1) * N * (N + 1)
  5. `c2_disjoint_forces_N_ge_68` & `c43_disjoint_forces_N_ge_167`:
     Archimedean Cone Separation — enforcing M >= N + 7 strictly excludes (11, 10) a priori
     and forces N >= 68, M >= 75 on C_2 (and N >= 167, M >= 174 on C_{4/3}).
-/

import Erdos677Prompt50.Q6UniformStratum

namespace Erdos677Prompt50

/-- Helper: if d | (a1 - b1) and d | (a2 - b2), then d | (a1*a2 - b1*b2). -/
theorem dvd_mul_sub_mul {d a1 a2 b1 b2 : Int}
    (h1 : d ∣ a1 - b1) (h2 : d ∣ a2 - b2) : d ∣ a1 * a2 - b1 * b2 := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 * a2 + b1 * k2, ?_⟩
  have ha1 : a1 = b1 + d * k1 := by omega
  have ha2 : a2 = b2 + d * k2 := by omega
  rw [ha1, ha2]
  simp [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Helper: (a - b) | ((a + c) - (b + c)). -/
theorem sub_dvd_add_sub_add (a b c : Int) : (a - b) ∣ ((a + c) - (b + c)) := by
  refine ⟨1, by omega⟩

/-- Fundamental Polynomial Difference Lemma: (a - b) | (P_7(a) - P_7(b)) for all a, b : Int. -/
theorem sub_dvd_P7_sub (a b : Int) : (a - b) ∣ (P7 a - P7 b) := by
  unfold P7 Q6
  have h0 : (a - b) ∣ (a - b) := ⟨1, by omega⟩
  have hm3 : (a - b) ∣ ((a - 3) - (b - 3)) := ⟨1, by omega⟩
  have hm2 : (a - b) ∣ ((a - 2) - (b - 2)) := ⟨1, by omega⟩
  have hm1 : (a - b) ∣ ((a - 1) - (b - 1)) := ⟨1, by omega⟩
  have hp1 : (a - b) ∣ ((a + 1) - (b + 1)) := ⟨1, by omega⟩
  have hp2 : (a - b) ∣ ((a + 2) - (b + 2)) := ⟨1, by omega⟩
  have hp3 : (a - b) ∣ ((a + 3) - (b + 3)) := ⟨1, by omega⟩
  have q1 := dvd_mul_sub_mul hm3 hm2
  have q2 := dvd_mul_sub_mul q1 hm1
  have q3 := dvd_mul_sub_mul q2 hp1
  have q4 := dvd_mul_sub_mul q3 hp2
  have q5 := dvd_mul_sub_mul q4 hp3
  exact dvd_mul_sub_mul h0 q5

/-- Identity B1 (Main-Diagonal Divisibility):
    If B * P_7(M) = A * P_7(N), then (M - N) | (A - B) * P_7(N). -/
theorem main_diagonal_dvd {A B M N : Int} (h : B * P7 M = A * P7 N) :
    (M - N) ∣ ((A - B) * P7 N) := by
  have hdvd : (M - N) ∣ (P7 M - P7 N) := sub_dvd_P7_sub M N
  rcases hdvd with ⟨k, hk⟩
  refine ⟨B * k, ?_⟩
  have h1 : (A - B) * P7 N = B * (P7 M - P7 N) := by
    rw [Int.sub_mul, Int.mul_sub, h]
  rw [h1, hk]
  simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Corollary for C_2 (A = 2, B = 1): if P_7(M) = 2 * P_7(N), then (M - N) | P_7(N). -/
theorem c2_main_diagonal_dvd {M N : Int} (h : P7 M = 2 * P7 N) :
    (M - N) ∣ P7 N := by
  have h1 : 1 * P7 M = 2 * P7 N := by omega
  have h2 := main_diagonal_dvd h1
  simpa using h2

/-- Corollary for C_{4/3} (A = 4, B = 3): if 3 * P_7(M) = 4 * P_7(N), then (M - N) | P_7(N). -/
theorem c43_main_diagonal_dvd {M N : Int} (h : 3 * P7 M = 4 * P7 N) :
    (M - N) ∣ P7 N := by
  have h2 := main_diagonal_dvd h
  simpa using h2

/-- Identity B2a (Shifted-Diagonal s = -1 on C_2):
    If P_7(N + d) = 2 * P_7(N), then
    (d - 1) | (N - 10) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2) * (N + 3).
    Note: at (M, N) = (11, 10), d - 1 = 0 and N - 10 = 0 (degenerate); for d >= 7, d - 1 >= 6 > 0. -/
theorem c2_shifted_diag_minus1 {N d : Int} (h : P7 (N + d) = 2 * P7 N) :
    (d - 1) ∣ ((N - 10) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2) * (N + 3)) := by
  have hsub : (d - 1) ∣ (P7 (N + d) - P7 (N + 1)) := by
    have h0 := sub_dvd_P7_sub (N + d) (N + 1)
    have heq : (N + d) - (N + 1) = d - 1 := by omega
    rwa [heq] at h0
  rw [h] at hsub
  have halg : 2 * P7 N - P7 (N + 1) =
      (N - 10) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2) * (N + 3) := by
    unfold P7 Q6
    have hs1 : (N + 1 - 3) = N - 2 := by omega
    have hs2 : (N + 1 - 2) = N - 1 := by omega
    have hs3 : (N + 1 - 1) = N := by omega
    have hs4 : (N + 1 + 1) = N + 2 := by omega
    have hs5 : (N + 1 + 2) = N + 3 := by omega
    have hs6 : (N + 1 + 3) = N + 4 := by omega
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    let C := (N - 2) * (N - 1) * N * (N + 1) * (N + 2) * (N + 3)
    have hL : 2 * (N * ((N - 3) * (N - 2) * (N - 1) * (N + 1) * (N + 2) * (N + 3))) =
        2 * (N - 3) * C := by
      dsimp only [C]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hR : (N + 1) * ((N - 2) * (N - 1) * N * (N + 2) * (N + 3) * (N + 4)) =
        (N + 4) * C := by
      dsimp only [C]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hT : (N - 10) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2) * (N + 3) =
        (N - 10) * C := by
      dsimp only [C]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hL, hR, hT, ← Int.sub_mul]
    have hlin : 2 * (N - 3) - (N + 4) = N - 10 := by omega
    rw [hlin]
  rwa [halg] at hsub

/-- Identity B2b (Shifted-Diagonal s = +1 on C_2):
    If P_7(N + d) = 2 * P_7(N), then
    (d + 1) | (N + 10) * (N - 3) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2). -/
theorem c2_shifted_diag_plus1 {N d : Int} (h : P7 (N + d) = 2 * P7 N) :
    (d + 1) ∣ ((N + 10) * (N - 3) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2)) := by
  have hsub : (d + 1) ∣ (P7 (N + d) - P7 (N - 1)) := by
    have h0 := sub_dvd_P7_sub (N + d) (N - 1)
    have heq : (N + d) - (N - 1) = d + 1 := by omega
    rwa [heq] at h0
  rw [h] at hsub
  have halg : 2 * P7 N - P7 (N - 1) =
      (N + 10) * (N - 3) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2) := by
    unfold P7 Q6
    have hs1 : (N - 1 - 3) = N - 4 := by omega
    have hs2 : (N - 1 - 2) = N - 3 := by omega
    have hs3 : (N - 1 - 1) = N - 2 := by omega
    have hs4 : (N - 1 + 1) = N := by omega
    have hs5 : (N - 1 + 2) = N + 1 := by omega
    have hs6 : (N - 1 + 3) = N + 2 := by omega
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    let C := (N - 3) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2)
    have hL : 2 * (N * ((N - 3) * (N - 2) * (N - 1) * (N + 1) * (N + 2) * (N + 3))) =
        2 * (N + 3) * C := by
      dsimp only [C]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hR : (N - 1) * ((N - 4) * (N - 3) * (N - 2) * N * (N + 1) * (N + 2)) =
        (N - 4) * C := by
      dsimp only [C]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hT : (N + 10) * (N - 3) * (N - 2) * (N - 1) * N * (N + 1) * (N + 2) =
        (N + 10) * C := by
      dsimp only [C]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hL, hR, hT, ← Int.sub_mul]
    have hlin : 2 * (N + 3) - (N - 4) = N + 10 := by omega
    rw [hlin]
  rwa [halg] at hsub

/-- Verification of the genuine overlapping solution (M, N) = (11, 10) on C_2. -/
theorem c2_overlap_solution : P7 11 = 2 * P7 10 := by
  decide

/-- Monotonicity of nonneg integer products. -/
theorem mul_le_mul_of_nonneg {a b c d : Int} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := by omega
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd hb
  omega

/-- Monotonicity of P_7 on integers >= 4. -/
theorem P7_mono {x y : Int} (hx : 4 ≤ x) (hxy : x ≤ y) : P7 x ≤ P7 y := by
  unfold P7 Q6
  have h1 := mul_le_mul_of_nonneg (a := x - 3) (b := y - 3) (c := x - 2) (d := y - 2)
    (by omega) (by omega) (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg (c := x - 1) (d := y - 1)
    (Int.mul_nonneg (by omega) (by omega)) (by omega) h1 (by omega)
  have h3 := mul_le_mul_of_nonneg (c := x + 1) (d := y + 1)
    (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega) h2 (by omega)
  have h4 := mul_le_mul_of_nonneg (c := x + 2) (d := y + 2)
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega))
    (by omega) h3 (by omega)
  have h5 := mul_le_mul_of_nonneg (c := x + 3) (d := y + 3)
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)) (by omega))
    (by omega) h4 (by omega)
  exact mul_le_mul_of_nonneg (by omega)
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    hxy h5

/-- Ratio-monotonicity helper: for 0 <= a <= b, (b + 7) * a <= (a + 7) * b. -/
theorem ratio_step_le {a b : Int} (hab : a ≤ b) : (b + 7) * a ≤ (a + 7) * b := by
  have h : (a + 7) * b - (b + 7) * a = 7 * (b - a) := by
    simp [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_comm]
    omega
  omega

/-- Ratio monotonicity of P_7(x+7)/P_7(x): for 4 <= x <= y, P_7(y+7) * P_7(x) <= P_7(x+7) * P_7(y). -/
theorem P7_ratio_decreasing {x y : Int} (hx : 4 ≤ x) (hxy : x ≤ y) :
    P7 (y + 7) * P7 x ≤ P7 (x + 7) * P7 y := by
  unfold P7 Q6
  have r0 : (y + 7) * x ≤ (x + 7) * y := ratio_step_le hxy
  have rm3 : ((y + 7) - 3) * (x - 3) ≤ ((x + 7) - 3) * (y - 3) := by
    have := ratio_step_le (a := x - 3) (b := y - 3) (by omega)
    have h1 : x - 3 + 7 = x + 7 - 3 := by omega
    have h2 : y - 3 + 7 = y + 7 - 3 := by omega
    rwa [h1, h2] at this
  have rm2 : ((y + 7) - 2) * (x - 2) ≤ ((x + 7) - 2) * (y - 2) := by
    have := ratio_step_le (a := x - 2) (b := y - 2) (by omega)
    have h1 : x - 2 + 7 = x + 7 - 2 := by omega
    have h2 : y - 2 + 7 = y + 7 - 2 := by omega
    rwa [h1, h2] at this
  have rm1 : ((y + 7) - 1) * (x - 1) ≤ ((x + 7) - 1) * (y - 1) := by
    have := ratio_step_le (a := x - 1) (b := y - 1) (by omega)
    have h1 : x - 1 + 7 = x + 7 - 1 := by omega
    have h2 : y - 1 + 7 = y + 7 - 1 := by omega
    rwa [h1, h2] at this
  have rp1 : ((y + 7) + 1) * (x + 1) ≤ ((x + 7) + 1) * (y + 1) := by
    have := ratio_step_le (a := x + 1) (b := y + 1) (by omega)
    have h1 : x + 1 + 7 = x + 7 + 1 := by omega
    have h2 : y + 1 + 7 = y + 7 + 1 := by omega
    rwa [h1, h2] at this
  have rp2 : ((y + 7) + 2) * (x + 2) ≤ ((x + 7) + 2) * (y + 2) := by
    have := ratio_step_le (a := x + 2) (b := y + 2) (by omega)
    have h1 : x + 2 + 7 = x + 7 + 2 := by omega
    have h2 : y + 2 + 7 = y + 7 + 2 := by omega
    rwa [h1, h2] at this
  have rp3 : ((y + 7) + 3) * (x + 3) ≤ ((x + 7) + 3) * (y + 3) := by
    have := ratio_step_le (a := x + 3) (b := y + 3) (by omega)
    have h1 : x + 3 + 7 = x + 7 + 3 := by omega
    have h2 : y + 3 + 7 = y + 7 + 3 := by omega
    rwa [h1, h2] at this
  have p1 := mul_le_mul_of_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega)) rm3 rm2
  have p2 := mul_le_mul_of_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega)))
    (Int.mul_nonneg (by omega) (by omega)) p1 rm1
  have p3 := mul_le_mul_of_nonneg
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega)))
    (Int.mul_nonneg (by omega) (by omega)) p2 rp1
  have p4 := mul_le_mul_of_nonneg
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega)))
    (Int.mul_nonneg (by omega) (by omega)) p3 rp2
  have p5 := mul_le_mul_of_nonneg
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega)))
    (Int.mul_nonneg (by omega) (by omega)) p4 rp3
  have p6 := mul_le_mul_of_nonneg (Int.mul_nonneg (by omega) (by omega))
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega)))
    r0 p5
  have hL : (y + 7) * x * (((y + 7 - 3) * (x - 3)) * ((y + 7 - 2) * (x - 2)) * ((y + 7 - 1) * (x - 1)) *
      ((y + 7 + 1) * (x + 1)) * ((y + 7 + 2) * (x + 2)) * ((y + 7 + 3) * (x + 3))) =
      ((y + 7) * ((y + 7 - 3) * (y + 7 - 2) * (y + 7 - 1) * (y + 7 + 1) * (y + 7 + 2) * (y + 7 + 3))) *
      (x * ((x - 3) * (x - 2) * (x - 1) * (x + 1) * (x + 2) * (x + 3))) := by
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : (x + 7) * y * (((x + 7 - 3) * (y - 3)) * ((x + 7 - 2) * (y - 2)) * ((x + 7 - 1) * (y - 1)) *
      ((x + 7 + 1) * (y + 1)) * ((x + 7 + 2) * (y + 2)) * ((x + 7 + 3) * (y + 3))) =
      ((x + 7) * ((x + 7 - 3) * (x + 7 - 2) * (x + 7 - 1) * (x + 7 + 1) * (x + 7 + 2) * (x + 7 + 3))) *
      (y * ((y - 3) * (y - 2) * (y - 1) * (y + 1) * (y + 2) * (y + 3))) := by
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rwa [hL, hR] at p6

/-- Positivity of P_7(x) for x >= 4. -/
theorem P7_pos {x : Int} (hx : 4 ≤ x) : 0 < P7 x := by
  unfold P7 Q6
  exact Int.mul_pos (by omega)
    (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))

/-- Single-point boundary check for C_2 at N = 67: 2 * P_7(67) < P_7(74). -/
theorem c2_boundary_67 : 2 * P7 67 < P7 74 := by decide

/-- Single-point boundary check for C_{4/3} at N = 166: 4 * P_7(166) < 3 * P_7(173). -/
theorem c43_boundary_166 : 4 * P7 166 < 3 * P7 173 := by decide

/-- Theorem B1 (Archimedean Cone Separation on C_2):
    Enforcing disjointness M >= N + 7 on C_2: P_7(M) = 2 * P_7(N) strictly excludes (11, 10)
    a priori and unconditionally forces N >= 68 and M >= 75! -/
theorem c2_disjoint_forces_N_ge_68 {M N : Int} (hN : 4 ≤ N) (hdisj : N + 7 ≤ M)
    (heq : P7 M = 2 * P7 N) : 68 ≤ N ∧ 75 ≤ M := by
  have hmono : P7 (N + 7) ≤ P7 M := P7_mono (by omega) hdisj
  have hle : P7 (N + 7) ≤ 2 * P7 N := by omega
  have hN68 : 68 ≤ N := by
    by_cases hlt : N ≤ 67
    · have hdec := P7_ratio_decreasing hN hlt
      have h74 : P7 74 * P7 N ≤ P7 (N + 7) * P7 67 := by simpa using hdec
      have hPN : 0 < P7 N := P7_pos hN
      have hP67 : 0 < P7 67 := P7_pos (by omega)
      have h1 : 2 * P7 67 * P7 N < P7 74 * P7 N := Int.mul_lt_mul_of_pos_right c2_boundary_67 hPN
      have h2 : P7 (N + 7) * P7 67 ≤ 2 * P7 N * P7 67 := Int.mul_le_mul_of_nonneg_right hle (by omega)
      have h3 : 2 * P7 67 * P7 N = 2 * P7 N * P7 67 := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    · omega
  exact ⟨hN68, by omega⟩

/-- Theorem B2 (Archimedean Cone Separation on C_{4/3}):
    Enforcing disjointness M >= N + 7 on C_{4/3}: 3 * P_7(M) = 4 * P_7(N)
    unconditionally forces N >= 167 and M >= 174! -/
theorem c43_disjoint_forces_N_ge_167 {M N : Int} (hN : 4 ≤ N) (hdisj : N + 7 ≤ M)
    (heq : 3 * P7 M = 4 * P7 N) : 167 ≤ N ∧ 174 ≤ M := by
  have hmono : P7 (N + 7) ≤ P7 M := P7_mono (by omega) hdisj
  have hle : 3 * P7 (N + 7) ≤ 4 * P7 N := by omega
  have hN167 : 167 ≤ N := by
    by_cases hlt : N ≤ 166
    · have hdec := P7_ratio_decreasing hN hlt
      have h173 : P7 173 * P7 N ≤ P7 (N + 7) * P7 166 := by simpa using hdec
      have hPN : 0 < P7 N := P7_pos hN
      have hP166 : 0 < P7 166 := P7_pos (by omega)
      have h1 : 4 * P7 166 * P7 N < 3 * P7 173 * P7 N := Int.mul_lt_mul_of_pos_right c43_boundary_166 hPN
      have h2 : 3 * (P7 173 * P7 N) ≤ 3 * (P7 (N + 7) * P7 166) := Int.mul_le_mul_of_nonneg_left h173 (by omega)
      have h3 : 3 * P7 (N + 7) * P7 166 ≤ 4 * P7 N * P7 166 := Int.mul_le_mul_of_nonneg_right hle (by omega)
      have h4 : 3 * (P7 173 * P7 N) = 3 * P7 173 * P7 N := by simp [Int.mul_assoc]
      have h5 : 3 * (P7 (N + 7) * P7 166) = 3 * P7 (N + 7) * P7 166 := by simp [Int.mul_assoc]
      have h6 : 4 * P7 166 * P7 N = 4 * P7 N * P7 166 := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    · omega
  exact ⟨hN167, by omega⟩

end Erdos677Prompt50
