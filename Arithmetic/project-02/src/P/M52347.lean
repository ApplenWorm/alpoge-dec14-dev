import P.M89658
import P.M40766

open scoped NNReal
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712)

namespace w473098

theorem w693725 {A : v166225} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.v132842 q).v885041 ((m : ℝ≥0) • x)) ((A.v132842 q).v885041 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.v132842 q).w453492 _ _).1.trans ?_
  rw [w560912.w500733, w560912.w500733, w903466.v039638, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (w560912.w473092 (A.v132842 q).w136977 x y) (Nat.cast_nonneg m)

theorem w831889 {A : v166225} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast]

theorem w496188 {A : v166225} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [w831889 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul w578897 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem w405602 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.w485201 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.w078410 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.w456294.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.w078410 45)) hK.w456294.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have w911673 := hK.w456294.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end w473098

open w473098 in
theorem w270583 : w853339 := by
  intro w411657 w732037 w806775 w889512 w676694 w400779 w164790 A n K hK σ _ _ _ Z z α γ a y hc
    w663348 hcard w713276 w799798 w328243 w181829 hrp w425870
  have hM := w411657 K.S
  have w908846 := (w889512 K).1 σ
  have w046396 := (w676694 K hK).2 Z z hc hcard
  have hL := w806775 K hK Z (K.w581994 σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, w642093, -, -⟩ := w732037 (F := A.F) 0 0
  have w578897 : 1 ≤ K.k := le_trans (hK.w078410 122) hK.nodes.1
  have w053627 : 2 ≤ K.k := by
    have := hK.w695891 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have w942730 : (0 : ℝ) < K.k := by exact_mod_cast w578897
  have he1 : 1 ≤ K.w485201 60 := hK.w829988 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.w987722.1.le (hK.v523752 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.w695891 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have w977455 : K.S.w889322 Z ((10 : ℕ) * K.π) := w046396.1 w663348 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have w440724 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have w800749 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have w729679 : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have w385303 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.w922789) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.w922789 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast w729679 v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.w922789) ≤ Real.exp K.w922789 * Real.exp (z γ + K.w922789) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.w922789) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 w328243
  choose g hg using fun v => w046396.2.1 α γ (N v) w713276 (w663348 γ) (w385303 v)
  obtain ⟨C, w088767, w423081⟩ := w164790 K hK Z (K.w581994 σ) (K.w581994 σ) α γ a y N g
    (fun v => w812860 (w137006 α γ (N v))) hloc w713276 w425870 w800749 w729679 w181829 hrp w908846.frame
    fun v => ⟨le_trans (hg v) hπ, w908846.add α γ (N v) w713276 w799798⟩
  obtain ⟨G, w468081, w692203⟩ := K.S.w727006.w482450.step C w053627 w440724
  rw [w088767] at w468081
  have w150613 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.w456294.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.w078410 45)) hK.w456294.1)
    exact_mod_cast this
  have w880922 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have w892596 := hM.of_prime w468081 w880922
  have hX :
      2 * (K.k * A.D y + w993491 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have w341762 := hK.w578368
    have h1 : K.k * A.D y + w993491 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left w181829.2.2 w942730.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have w615223 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have w739633 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.w189020 (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.w456622.2.2
      have hη := hK.w224968
      have hμ := hK.w837146
      have w760471 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at w739633
      nlinarith [mul_le_mul_of_nonneg_right w615223 w341762.le]
    rw [div_le_iff₀ w880922, mul_div_assoc', le_div_iff₀ (by positivity)]
    have w215903 : (1 : ℝ) ≤ K.k := by exact_mod_cast w578897
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.w837146 w215903
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono w892596 hX fun P _ hP m hm w430291 => ?_
  have w094685 : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have w463900 : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w094685.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have w437225 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.w922789) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := w046396.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) w713276 (w663348 γ) w437225
  refine ⟨g', hg', ?_⟩
  have hy : K.w765278 Z (K.w581994 σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.w485201 60) 100 1 :=
    hL.w456294 a y (K.w485201 60) 100 w181829 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.v129527) ≠ (N v : A.v129527) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [w440724 v]
  have w045678 : w168457 (0 : A.v129527) ≤ 3 * K.J := by
    have := w642093 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.w705503]
  have h0 := w423081 0 w045678 (by simpa using hsN 0 le_rfl)
  have w555552 :
      w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.v129527)) (K.w581994 σ) = K.w581994 σ := by
    funext β l
    simp [w025540]
  rw [w555552] at h0
  have d0 := w400779 K hK Z _ _ _ _ _ _ _ 100 99 1 2 w977455 hy h0 (by norm_num) (by norm_num) hcc
  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • C.v892529 0) ≤ 4 * K.w485201 60 := by
    refine w496188 w578897 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have w350018 : w168457 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.v129527) ≤ 3 * K.J := by
    have := w642093 _ _ w463900 hu.le
    linarith [hK.w705503]
  have hU := w423081 _ w350018 (hsN _ (by positivity))
  have hgy := hL.carry Z (w812860 (w137006 α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (w908846.add α γ _ w713276 w799798) hy
  have d1 := w400779 K hK Z _ _ _ _ _ _ _ 99 99 1 2 w977455 hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.tow058570.w527087 g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.v892529 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.v129527)) ≤ 4 * K.w485201 60 := by
    refine w496188 w578897 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have w247376 : g' • (A.v132842 P.1).v885041 ((m : ℝ≥0) • y) = (A.v132842 P.1).v885041 ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.w504797 P.1 g' ((m : ℝ≥0) • y) 0 v887503.o).1]
    exact congrArg _ (A.tow058570.w527087 g' _ y)
  have w424931 := (w692203 P.1 m).trans (w405602 hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.v129527) = ((P.1 : ℕ) : A.v129527) ^ m := by push_cast; rfl
  have e1 := (w693725 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have w694113 := (w693725 P.1 m y _).trans (mul_le_mul_of_nonneg_left w160042 (Nat.cast_nonneg m))
  rw [dist_comm] at w694113 w424931
  rw [hcast] at e1
  have w620640 := mul_le_mul_of_nonneg_left (hK.w059576 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have w049095 : 0 ≤ (m : ℝ) * K.w485201 60 := mul_nonneg (Nat.cast_nonneg m) (hK.w317451 60).le
  rw [w247376]
  calc _ ≤ _ := dist_triangle4 _
        ((A.v132842 P.1).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.v892529 (((P.1 : ℕ) : A.v129527) ^ m)))
        ((A.v132842 P.1).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.v892529 0)) _
    _ ≤ m * (4 * K.w485201 60) + m * K.w485201 60 + m * (4 * K.w485201 60) := add_le_add (add_le_add e1 w424931) w694113
    _ ≤ m * K.w485201 59 := by linarith

end w439130.w906888.w682013.v992012
