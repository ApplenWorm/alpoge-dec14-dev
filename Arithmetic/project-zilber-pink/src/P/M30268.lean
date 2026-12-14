module
public import P.M03106
public import P.M47067
public import P.M91936
public import P.M52545
public import P.M30220
public import P.M03228

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w573395 {A : v746865} {y : A.M.F} (h : y.v463997 = 0) : y.w219048 = y := by
  have h1 := w883580.w986819 y
  rw [h, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem w538099 {K : Type} [Field K] (W : w058570 K) {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) :
    (w851296 W Z).v463997 = 0 :=
  (W.w292090 (w437213 h)).1

theorem w163679 {A : v746865} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (w392675 A.tow058570 Z t).v463997 = 0 := by
  unfold w392675
  rw [w883580.w586851]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [w560912.w064075, w538099 A.tow058570 (hL j), mul_zero]

theorem w293663 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (h : w369767 Z) : H Z = Real.log (Fintype.card Γ) := by
  unfold H
  rw [finsum_eq_sum_of_fintype]
  simp only [h.2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hpos
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp

theorem w552122 {K : Type} [Field K] (W : w058570 K) {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, w131897 → Γ α} (w512847 : w380137 Z) {β α : σ} (w713276 : β ≠ α) {Δ : Type} (f : Γ β → Δ) :
    w530770 (w851296 W (f ∘ Z β)) (w851296 W (Z α)) = 0 := by
  obtain ⟨g, I, hd, w578199⟩ := w512847.w731748
  have hL : Loc (f ∘ Z β) := (w512847.1 β).comp f
  rw [← w446982 g, w700113 g hL, w700113 g (w512847.1 α)]
  have h1 : DependsOn (w205776 g (f ∘ Z β)) (I β : Set v642603) := fun _ _ hxy => congrArg f (w578199 β hxy)
  exact (w878789 (w188743 h1 (w578199 α) (hd w713276))).2

end w883580
