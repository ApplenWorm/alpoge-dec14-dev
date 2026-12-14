import Mathlib
import P.M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w920401.B

open Filter Topology Finset

noncomputable section

theorem v743440 {μ : Type} [Fintype μ] [DecidableEq μ] {B : Matrix μ μ ℝ} {b : μ → ℝ} (h : ∀ i j, |B i j| ≤ b i) :
    |B.det| ≤ (Fintype.card μ).factorial * ∏ i, b i := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, abs_prod, ← Equiv.prod_comp σ b]
  gcongr with i
  exact h _ _

theorem w545837 : w222084 := by
  rintro A μ _ r ε U y w P ⟨V, v1, v2⟩ hr h0 hw hy hε
  classical
  by_contra hc
  have top : Submodule.span ℝ (Set.range fun a : P => y a) = ⊤ := by_contra fun n => by
    obtain ⟨f, w085608, f1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e := LinearMap.pi_apply_eq_sum_univ f
    refine hc ⟨fun l => f fun j => if l = j then 1 else 0, fun z => w085608 (LinearMap.ext fun x => (e x).trans
      (sum_eq_zero fun l _ => smul_eq_zero_of_right _ (congrFun z l))), fun a ha => ?_⟩
    exact (sum_congr rfl fun l _ => mul_comm _ _).trans ((e _).symm.trans (f1 (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)))
  obtain ⟨κ, s, -, s1, s2⟩ := exists_linearIndependent' ℝ fun a : P => y a
  obtain ⟨σ, li⟩ : ∃ σ : μ → P, LinearIndependent ℝ fun l => y (σ l) :=
    ⟨_, s2.comp _ ((Pi.basisFun ℝ μ).indexEquiv (Module.Basis.mk s2 (s1.trans top).ge)).injective⟩
  have d0 := ((Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit
    (A := Matrix.of fun l => y (σ l))).1 li)).ne_zero
  choose v u1 w780697 using fun l => v2 (σ l) (σ l).2
  choose w223984 Z w512847 using fun l l' => hy (σ l) (σ l).2 l'
  obtain ⟨w702372⟩ := Fintype.card_pos_iff.1 h0
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ, 0 ≤ δ ∧ ε = δ ^ 2 :=
    ⟨_, Real.sqrt_nonneg ε, (Real.sq_sqrt ((abs_nonneg _).trans (w780697 w702372 w702372))).symm⟩
  have w383021 := (hw w702372).1.trans (hw w702372).2
  have w064955 : (1 : ℝ) ≤ Fintype.card μ := by exact_mod_cast h0
  rw [← mul_pow, sq_lt_one_iff₀ (by positivity)] at hε
  have w930011 : δ ≤ 1 := (le_mul_of_one_le_right δ0 (by nlinarith)).trans hε.le
  have w579066 : ∀ l, 0 < w l := fun l => one_pos.trans_le (hw l).1
  have e : (((Matrix.of Z).det : ℤ) : ℝ) = (∏ l, w l) * (Matrix.of fun l => y (σ l)).det := by
    rw [Int.cast_det, ← Matrix.det_mul_row]
    exact congrArg _ (Matrix.ext fun i j => ((mul_comm _ _).trans (w512847 i j)).symm)
  have w617143 : (1 : ℝ) ≤ |(((Matrix.of Z).det : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 (e ▸ mul_ne_zero (prod_pos fun l _ => w579066 l).ne' d0))
  have b : |(Matrix.of fun l => y (σ l)).det| ≤ 2 ^ Fintype.card μ * (Fintype.card μ ^ Fintype.card μ *
      (2 ^ Fintype.card μ * δ ^ Fintype.card μ)) := by
    have := (Matrix.detRowAlternating (n := μ) (R := ℝ)).map_add_univ v fun l => y (σ l) - v l
    rw [show (v + fun l => y (σ l) - v l) = fun l => y (σ l) from funext fun l => add_sub_cancel _ _] at this
    refine (congrArg abs this).trans_le ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun t _ => ?_).trans_eq
      (by simp; rfl)))
    rcases eq_or_ne (Matrix.det (t.piecewise v fun l => y (σ l) - v l)) 0 with z | z
    · exact (abs_eq_zero.2 z).trans_le (by positivity)
    have c := (LinearIndependent.of_comp V.subtype (v := fun l : t => ⟨_, u1 l⟩) ((congrArg (fun f => LinearIndependent ℝ f) (funext fun l : t =>
      t.piecewise_eq_of_mem v (fun l => y (σ l) - v l) l.2)).mp ((Matrix.linearIndependent_rows_of_det_ne_zero z).comp _
        Subtype.val_injective))).fintype_card_le_finrank.trans v1
    refine (v743440 (b := t.piecewise (fun _ => 2) fun _ => δ ^ 2) fun i j => ?_).trans (mul_le_mul
      (by exact_mod_cast Nat.factorial_le_pow _) ?_ (prod_nonneg fun i _ => by unfold Finset.piecewise; positivity) (by positivity))
    · by_cases m : i ∈ t
      · rw [t.piecewise_eq_of_mem _ _ m, t.piecewise_eq_of_mem _ _ m]
        have := abs_sub_abs_le_abs_sub (v i j) (y (σ i) j)
        rw [abs_sub_comm] at this
        nlinarith [w780697 i j, w223984 i j]
      · rw [t.piecewise_eq_of_notMem _ _ m, t.piecewise_eq_of_notMem _ _ m]
        exact w780697 i j
    · rw [Fintype.card_coe] at c
      rw [prod_piecewise, prod_const, prod_const, ← pow_mul, card_univ_diff]
      exact mul_le_mul (pow_le_pow_right₀ one_le_two (card_le_univ _)) (pow_le_pow_of_le_one δ0 w930011 (by omega))
        (by positivity) (by positivity)
  rw [e, abs_mul, abs_of_pos (prod_pos fun l _ => w579066 l)] at w617143
  refine (pow_lt_one₀ (by positivity) hε h0.ne').not_ge (w617143.trans ((mul_le_mul (b := ∏ _l : μ, U)
    (by gcongr with l; exacts [fun l _ => (w579066 l).le, (hw l).2]) b (abs_nonneg _) (by positivity)).trans_eq ?_))
  rw [prod_const, card_univ, show (4 : ℝ) = 2 * 2 by norm_num]
  simp only [mul_pow]
  ring

end

end w920401.B
