module
public import P.M85829
public import P.M80717

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466 w081155
universe u

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem w792011 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) :
    w023178 fun b => w104239 v fun i => (y i).step (b - β i) := by
  simpa only [w560912.w328518] using
    w560912.w022878 (w646740 (M := M) v) (w581486 w573381) (w160644 v)
    (fun U V h => w225972 v U V h) fun i => (y i).v933416 (β i)

def w830773 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) : w560912 (M.Sub ρ) :=
  w560912.v376620 (fun b => w104239 v fun i => (y i).step (b - β i)) (w792011 w573381 y β)

theorem w051043 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (w830773 w573381 y β).step b = w104239 v fun i => (y i).step (b - β i) := rfl

theorem w239925 (w573381 : w803745 v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (w830773 w573381 y β).step b ≤ S ↔ ∀ i, v747052.Sub.v345744 (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S := by
  rw [w051043]
  exact ⟨fun h i => (w844134 v _ i).trans h, w100862⟩

omit [DecidableEq ρ] in
theorem w414012 (hm : M.v296260 = 1) : v296260 (M.Sub ρ) = Fintype.card ρ := by
  classical
  have top : w104239 (1 : Matrix ρ ρ ℤ) (fun _ => (⊤ : M.Sub Unit)) = ⊤ :=
    w785837 fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩
  change w322504.w553964 (⊤ : M.Sub ρ) = _
  rw [← top, w788181, show w322504.w553964 (⊤ : M.Sub Unit) = 1 from hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem w619263 (hm : M.v296260 = 1) (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) :
    w704412 v y β = fun b => val ((w830773 w573381 y β).step b) - if b < 0 then v296260 (M.Sub ρ) else 0 := by
  funext b
  rw [w704412, w051043, w414012 hm]
  rfl

theorem w076941 (hm : M.v296260 = 1) (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) :
    w083718 v y β = (w830773 w573381 y β).v463997 := by
  rw [w083718, w560912.w740753, w619263 hm w573381]

theorem w432903 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    w830773 w573381 y (fun i => β i + c) = (w830773 w573381 y β).v933416 c := by
  refine w560912.ext (funext fun b => ?_)
  rw [w560912.w328518, w051043, w051043]
  congr 1
  funext i
  rw [sub_add_eq_sub_sub, sub_right_comm]

theorem w509397 (w573381 : w803745 v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    w830773 w573381 (fun i => ξ • y i) (fun i => ξ * β i) = ξ • w830773 w573381 y β := by
  refine w560912.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [w903466.v720974, w051043, w560912.w767154, NNReal.coe_zero, zero_mul, sub_zero]
    split_ifs
    · exact w581486 (M := M) w573381
    · exact w160644 (M := M) v
  · rw [w560912.w927538 hξ, w051043, w051043]
    congr 1
    funext i
    rw [w560912.w927538 hξ]
    congr 1
    field_simp

theorem w337123 (w573381 : w803745 v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (w830773 w573381 y fun i => s * β i + t * β' i).step c ≤
      (s • w830773 w573381 y β ⊞₂ t • w830773 w573381 y β').step c := by
  rw [w560912.w823686]
  refine le_iInf₂ fun c' hc' =>
    ((w830773 w573381 y _).anti (le_of_lt hc')).trans ((w239925 w573381).2 fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have col : ∀ (γ : κ → ℝ) (b : ℝ), b - γ i = w →
      v747052.Sub.v345744 (fun j => (v j i : K)) ((y i).step w) ≤ (w830773 w573381 y γ).step b :=
    fun γ b e => e ▸ (w239925 w573381).1 le_rfl i
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · rw [w560912.w927538 hs, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hs)]
    exact col β _ (add_sub_cancel_right w _)
  · rw [w560912.w927538 ht, e, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
    exact col β' _ (add_sub_cancel_right w _)

end w357961
