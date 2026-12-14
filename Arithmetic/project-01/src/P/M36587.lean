import P.M86899
import P.M41797
import P.M34828

set_option autoImplicit false
noncomputable section
namespace w258468
open MvPolynomial IntermediateField Set GT
open w803620 (w558847 w558999)
open w803620.v893965 (v468098 v566686)
open w341306.w618655 (w686899)
def w732326 (k : Type) [Field k] (σ C : ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w, Fintype.card ι + Fintype.card κ ≤ σ →
  (∀ a, (q a).totalDegree ≤ σ) → w.totalDegree ≤ σ → w056723.w437932.w488775 C ((· ∘ π) '' w056723.w437932.w381933 q w)
def w671498 : Prop := w686899 (w732326 ℂ)
def w986330 : Prop := w686899 fun σ C => w558999 fun k _ => w732326 k σ C
def w720525 : Prop := w671498 → w986330
def w476712 : Prop := w986330 → w720146
def w878692 : Prop := ∀ μ : ℕ → ℕ, Computable μ → w096640 fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, w848704.w508020 X Z ∧ ∃ e ≤ B, σ ≤ e ∧ v468098 e Z ∧ ¬ w685947 (μ e) Z
def w353307 : Prop := w720146 → v419420 → w878692
def w290664 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => w803620.v775441 k K → ∀ m > 0, w803620.v080436 k K m → ∀ w ≥ (Fintype.card σ + 2) * (m + 1) ^ 2, w803620.w194778 k (w803620.w392597 D w : Set K)
def w106277 : Prop := w686899 fun σ C => w558999 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), v468098 σ X → w446596 σ X → w685947 C X
def w769723 : Prop := w106277 → v419420 → w878692 → v406858 ∧ v083320
def w756060 : Prop := w803620.v893965.v992012 → w057328
def w881677 : Prop := v419420 → v341710
theorem w121725 (u : v419420) (cmp : w720146) (w907023 : w353307) (bne : w106277) (w730204 : w769723) (w563670 : w756060) (b : w803620.v893965.v992012) (w711549 : w881677) : w579039 :=
  have l := w730204 bne u (w907023 cmp u)
  ⟨l.1, l.2, w563670 b, w711549 u⟩
end w258468
