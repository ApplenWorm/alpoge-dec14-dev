module

public import P.M21139
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756
public import P.M10674
public import P.M70436
public import P.M68977
public import P.M75375

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

namespace w406330

variable {p : ℕ} [Fact p.Prime]

theorem w980481 (σ : Type) [Fintype σ] [DecidableEq σ] : w012146 (1 : Matrix σ σ (v608917 p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (v608917 p)) α l).coeff 0) = fun α => Pi.single α (1 : w080701.w702044 p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold w012146
  rw [key]
  convert (Pi.basisFun (w080701.w702044 p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem w566744 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem w226222 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x y x' y' : X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |w530770 x y - w530770 x' y'| ≤ w225675 x * ε + (w225675 y + ε) * ε := by
  have first : |w530770 x y - w530770 x y'| ≤ w225675 x * ε :=
    (w366186 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (w603083 x))
  have hny : w225675 y' ≤ w225675 y + ε := by
    have := dist_triangle y' y 0
    simp only [w903466.w225675] at *
    linarith
  have second : |w530770 x y' - w530770 x' y'| ≤ (w225675 y + ε) * ε := by
    rw [w044525 x y', w044525 x' y']
    exact (w366186 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((w603083 y').trans hny))
  calc |w530770 x y - w530770 x' y'| = |(w530770 x y - w530770 x y') + (w530770 x y' - w530770 x' y')| := by ring_nf
    _ ≤ |w530770 x y - w530770 x y'| + |w530770 x y' - w530770 x' y'| := abs_add_le _ _
    _ ≤ w225675 x * ε + (w225675 y + ε) * ε := add_le_add first second

end w406330

open w406330 in
theorem w151852 : w406330 := by
  intro w188591 p _ _ W n ζ ξ κ _ _ hex w693142 w592256 A σ _ _ _ _ Z w a b w512847 hw
  obtain ⟨κ₁, l, w023143⟩ := hex.zeta
  obtain ⟨E, hE, w752278⟩ := w592256 (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (v608917 p)))
    (fun i => if i then a else b) w512847 hw fun _ => w980481 σ
  have hG := w023143.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |w530770 (ξ Z w a) (ξ Z w b) - G| ≤
      (w225675 (ξ Z w a) + w225675 (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := w752278 ε hε
    have w547871 : ∀ c : σ × Fin n → ℝ≥0, w623087 (w169362 hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (w169362 hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [w693142.base E c hE] at h
      exact (w188591 p W.M fun _ => w169362 hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have w015032 := w547871 a (by simpa using hN true)
    have w271599 := w547871 b (by simpa using hN false)
    have hip : w530770 (w169362 hΦ (ζ E a)) (w169362 hΦ (ζ E b)) = G := by
      rw [w322504.w948989]; exact hG
    have := w226222 (ξ Z w a) (ξ Z w b) _ _ w015032 w271599
    rw [hip] at this
    nlinarith
  have h0 := w566744 (add_nonneg (w603083 _) (w603083 _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end w920300.w296662.w565755.v249888
