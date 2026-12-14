import P.M74246
import P.M66878

open scoped NNReal
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

theorem w693725 {A : v746865} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).v885041 ((m : ℝ≥0) • x)) ((A.pl q).v885041 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).w453492 _ _).1.trans ?_
  rw [w560912.w500733, w560912.w500733, w903466.v039638, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (w560912.w473092 (A.pl q).w136977 x y) (Nat.cast_nonneg m)

theorem w831889 {A : v746865} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast]

theorem w496188 {A : v746865} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [w831889 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul w578897 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem w270583 : w853339 := by
  intro w763812 w806775 w693471 w400779 A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w058054, w072029⟩ := w763812.var
  have hN := hK.num
  obtain ⟨h, w467552, w869096⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, w869096⟩ := w869096
  refine ⟨B, hB, fun q hqW w713750 m w328243 w513829 => ?_⟩
  have w424931 := w869096 q hqW w713750 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have w504035 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have w740289 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.w922789) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), w504035, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.w922789) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.w654653 60), mul_comm]
      exact hN.w987722.2.1
    have h3 := hN.v170258 hN.w987722.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.w987722.1.le (hN.w654653 60).le
    rw [mul_assoc]
    linarith
  have w651147 := hc.w024166
  have w274414 := w058054 Z z 0 w651147 α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := w072029 Z (w519805 Z α γ 1 (u : ℤ)) z 0 _ w651147 w274414
  have w479898 : w932892 (w060389 g Z) (w519805 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold w932892 at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.w987722.1.le (hN.v523752 20)
  have w320935 : w932892 (w060389 g Z) (w519805 Z α γ 1 (u : ℤ)) K.π := by
    unfold w932892 at w479898 ⊢
    linarith
  have happ : v987712 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = w519805 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [v987712, w519805, hu]
    · simp [v987712, w519805, hβ]
  refine ⟨g, happ ▸ w479898, ?_⟩
  have w578897 : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.w485201 60 := hN.w829988 le_rfl
  have hL := w806775 K hN σ
  have w977455 := w693471 K hN Z (w519805 Z α γ 1 (u : ℤ)) z g w651147 hc.w641148 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.w118401.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.w765278 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.w485201 60) 100 1 :=
    hL.w456294 Z a y (K.w485201 60) 100 hc.w456294 hc.w460362
  have w445181 : w519805 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [w519805]
    · simp [w519805, hβ]
  have h0 : K.w765278 Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.w485201 60)) 98 2 := by
    have := w467552 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [w445181] at this
  have d0 := w400779 K hN Z _ _ _ _ _ _ 100 98 1 2 w977455.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.w485201 60 := by
    refine w496188 w578897 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [w504035]
    exact Real.exp_le_exp.2 w513829
  have hU := w467552 u hu_le
  have hgy : K.w765278 (w519805 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.w485201 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ w320935 (hL.mv Z _ _ _ _ _ g w651147.1 hy)
  have d1 := w400779 K hN (w519805 Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (w977455.2.2 w320935) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.w527087 g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.w485201 60 := by
    refine w496188 w578897 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have w247376 : g • (A.pl q).v885041 ((m : ℝ≥0) • y) = (A.pl q).v885041 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.w504797 q g ((m : ℝ≥0) • y) 0 ((A.pl q).v885041 0)).1]
    exact congrArg _ (A.w527087 g _ y)
  have e1 := (w693725 q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have w694113 := (w693725 q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left w160042 (Nat.cast_nonneg m))
  rw [dist_comm] at w694113 w424931
  have w620640 := mul_le_mul_of_nonneg_left (hN.w059576 (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have w049095 : 0 ≤ (m : ℝ) * K.w485201 60 := mul_nonneg (Nat.cast_nonneg m) (hN.w317451 60).le
  rw [w247376]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.w485201 60) + m * K.w485201 60 + m * (4 * K.w485201 60) := add_le_add (add_le_add e1 w424931) w694113
    _ ≤ m * K.w485201 59 := by linarith

end w439130.E.w816080
