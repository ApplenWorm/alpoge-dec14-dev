import P.M53915

noncomputable section

namespace w439130.w902588.Height

open Module v581810 w144417
open scoped NNReal Classical

theorem w653428 : w678471 := by
  intro hC hA hB w833363 hL L Ω F _ _ _ _ _ _ t ht hg C x h hh E hE
  obtain ⟨μ, hμ, w817391, rfl⟩ := hh
  have hM := hA.mean L Ω t ht
  have w105040 := hA.degree L Ω t ht F F F
  have hg2 : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
  have w169809 : 0 ≤ E x := Finsupp.le_def.mp hE x
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 + E.v957260.natAbs + 2 * w236986 Ω F := ⟨_, rfl⟩
  have w795580 : ∀ m ≥ N, 2 * (w236986 Ω F : ℤ) ≤ (m • C.X.K + -E).v957260 := by
    intro m hm
    rw [v211053.w763942, v211053.w276862, v211053.w354840, hC.w350606 Ω F C.X]
    have : E.v957260 ≤ (E.v957260.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  choose u hu hl using fun r : ℕ => w833940 hC w833363 C.X x (N + r) E (w795580 _ (by omega))
  refine ⟨∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * v463997 (fun b => w553964 (μ b)) - w525959 (C.ν (N + r)) (u r)|,
    N, fun n hn => ?_⟩
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < 3 ∧ n = N + r + 3 * j :=
    ⟨((n - N) % 3).toNat, ((n - N) / 3).toNat, by omega, by omega⟩
  have hc : ((N + r : ℤ) : ℝ) * v463997 (fun b => w553964 (μ b)) - w525959 (C.ν (N + r)) (u r) ≤
      ∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * v463997 (fun b => w553964 (μ b)) - w525959 (C.ν (N + r)) (u r)| :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun r : ℕ => |((N + r : ℤ) : ℝ) * v463997 (fun b => w553964 (μ b)) - w525959 (C.ν (N + r)) (u r)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr))
  have w860678 := hu r
  have w870350 := hl r
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = N + r := ⟨_, rfl⟩
  rw [← hm] at hc w860678 w870350 ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = v325187 C.X m x.v901826 x (E x) (u r) := ⟨_, rfl⟩
  rw [← ha] at w870350
  have w304552 : 2 ≤ m := by omega
  have hu0 : u r ∈ C.X.R m 0 := w817434 hC C.X m hE w860678
  obtain ⟨lm, hlm⟩ := w102933 hC w833363 C.X x m (E x)
  have w235109 : u r ≠ 0 := fun h0 => w870350 (by rw [ha, ← hlm, h0, map_zero])
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, hs⟩ := (hμ b).unit
    rw [hb] at hs
    simp at hs
  have hba : ∀ b : w267866 L t, b.1 a ≠ 0 := fun b => (map_ne_zero b.1).mpr w870350
  have w221587 : ∀ b, C.ν m b (u r) ≠ 0 := by
    intro b h0
    have w974735 := (hμ b).upper m (by omega) (E x).toNat (u r) hu0 (by
      rw [Int.toNat_of_nonneg w169809]
      exact (w985406 (by simp; ring)).mp (((w788411 hC C.X m (-E) (u r)).mp w860678) x))
    rw [Int.toNat_of_nonneg w169809, ← ha] at w974735
    change _ ≤ C.ν m b (u r) at w974735
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at w974735
    rcases w974735 with h1 | h1
    · exact hba b h1
    · exact zpow_ne_zero _ (hμ0 b) h1
  obtain ⟨φ, hφ⟩ : ∃ φ : w267866 L t → ℝ≥0, φ = fun b => C.ν m b (u r) * (μ b ^ 3) ^ j * (b.1 a)⁻¹ :=
    ⟨_, rfl⟩
  have w018247 : ∀ b, φ b ≠ 0 := fun b => by
    rw [hφ]
    exact mul_ne_zero (mul_ne_zero (w221587 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b))
  have w581155 : (fun b => w553964 (φ b)) =
      fun b => w553964 (C.ν m b (u r)) + (3 * j : ℝ) * w553964 (μ b) + (-1) * w553964 (b.1 a) := by
    funext b
    rw [hφ, w309752 (mul_ne_zero (w221587 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b)),
      w309752 (w221587 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b))), w814998, w814998, w012748]
    push_cast
    ring
  have w975141 : v114827 fun b => w553964 (C.ν m b (u r)) :=
    (w105040.line (C.ν m) (C.X.R m 0) (u r) (hB L Ω F t ht hg C m w304552).1 hu0 w235109).1
  have w131807 := (hM.product a w870350).1
  have sM : v114827 ((3 * j : ℝ) • fun b : w267866 L t => w553964 (μ b)) :=
    hM.map₂ (fun p _ => (3 * j : ℝ) * p) _ _ (by simp) w817391 w817391
  have w388489 : v114827 ((-1 : ℝ) • fun b : w267866 L t => w553964 (b.1 a)) :=
    hM.map₂ (fun p _ => (-1) * p) _ _ (by simp) w131807 w131807
  have w301066 : v114827 ((fun b => w553964 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : w267866 L t => w553964 (μ b)) :=
    hM.map₂ (· + ·) _ _ (by simp) w975141 sM
  have w607904 : (fun b => w553964 (φ b)) = ((fun b => w553964 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : w267866 L t => w553964 (μ b)) +
      (-1 : ℝ) • fun b : w267866 L t => w553964 (b.1 a) := by
    rw [w581155]
    funext b
    simp [smul_eq_mul]
  have w848444 : v114827 fun b => w553964 (φ b) := by
    rw [w607904]
    exact hM.map₂ (· + ·) _ _ (by simp) w301066 w388489
  have w850081 : v463997 (fun b => w553964 (φ b)) = w525959 (C.ν m) (u r) + (3 * j : ℝ) * v463997 (fun b => w553964 (μ b)) := by
    rw [w607904, hM.w327158.add _ _ w301066 w388489, hM.w327158.add _ _ w975141 sM, hM.w327158.smul _ _ w817391,
      hM.w327158.smul _ _ w131807, (hM.product a w870350).2]
    simp [w525959]
  obtain ⟨l, hlq⟩ := w102933 hC w833363 C.X x (m + 3 * j) (E x)
  have w230834 : ∀ b : w267866 L t, ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R 3 0,
      C.ν (n + 3) b (q * q') ≤ C.ν n b q * C.ν 3 b q' := fun b n hn q hq q' hq' =>
    ((hB L Ω F t ht hg C n hn).2.2.2.2 3 (by norm_num) b q hq q' hq').1
  have hwit : ∀ b : w267866 L t, ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 ∧
      C.ν (m + 3 * j) b v ≤ b.1 (l v) * φ b := by
    intro b
    obtain ⟨s, hs, hs1, hsμ⟩ := (hμ b).unit
    obtain ⟨w456038, w475049, w303567⟩ := w794362 hC w833363 C.X x (fun n q => C.ν n b q) (w230834 b) w304552 hE w860678 hs j
    rw [← ha] at w475049
    have hcs : b.1 (v325187 C.X 3 x.v901826 x 0 s) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsμ
      exact zero_ne_one hsμ
    refine ⟨u r * s ^ j, w456038, ?_, ?_⟩
    · rw [hlq, w475049]
      exact mul_ne_zero w870350 (pow_ne_zero _ fun h0 => hcs (by rw [h0, map_zero]))
    · rw [hlq, w475049]
      have e1 : b.1 a * (b.1 a)⁻¹ = 1 := mul_inv_cancel₀ (hba b)
      calc C.ν (m + 3 * j) b (u r * s ^ j) ≤ C.ν m b (u r) * C.ν 3 b s ^ j := w303567
        _ ≤ C.ν m b (u r) := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs1)
        _ = C.ν m b (u r) * (b.1 (v325187 C.X 3 x.v901826 x 0 s) * μ b ^ 3) ^ j * (b.1 a * (b.1 a)⁻¹) := by
          rw [hsμ, one_pow, mul_one, e1, mul_one]
        _ = b.1 (a * v325187 C.X 3 x.v901826 x 0 s ^ j) * φ b := by
          rw [hφ, map_mul, map_pow]
          ring
  have w342354 := w105040.sub (C.ν (m + 3 * j)) _ _ (hB L Ω F t ht hg C (m + 3 * j) (by omega)).1 (w817434 hC C.X _ hE)
  have hex : ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 := by
    obtain ⟨v, w573381, hv'⟩ := w833940 hC w833363 C.X x (m + 3 * j) E (w795580 _ (by omega))
    exact ⟨v, w573381, by rw [hlq]; exact hv'⟩
  have key := ((hL L Ω t ht F (C.ν (m + 3 * j)) _ l φ w342354 hex w018247).2 w848444).2 hwit
  have w441061 : C.X.R (m + 3 * j) (-E) ⊓ LinearMap.ker l = C.X.R (m + 3 * j) (-(E + Finsupp.single x 1)) := by
    ext q
    rw [Submodule.mem_inf, LinearMap.mem_ker, hlq, w182805 hC w833363]
  rw [w441061, w850081] at key
  unfold v201174
  push_cast at hc ⊢
  linarith

end w439130.w902588.Height
