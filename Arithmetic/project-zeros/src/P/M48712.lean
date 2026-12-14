module

public import P.M91504
public import P.M23127
public import P.M89999
public import P.M49480
public import P.M67056
public import P.M12085
public import P.M86308

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w388227 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a s : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → w354910.w662836 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.w328791 m r (E.Z ^ k')⁻¹ s →
      E.w328791 m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨k₁, c₁, w264725⟩ := v169328 (L := L) k
  obtain ⟨k₂, c₂, w890221⟩ := w400053 (L := L) 0 k₁
  obtain ⟨k₃, c₃, w169087⟩ := w964170.w464261 (L := L) k₂
  obtain ⟨c₄, w752278⟩ := w964170.w305471 (L := L) k₂
  obtain ⟨w319233, hframe⟩ := w964170.v761929 (L := L)
  obtain ⟨c₆, w604799⟩ := w964170.w988617 (L := L)
  refine ⟨k₃, max c₁ (max c₂ (max c₃ (max c₄ (max w319233 c₆)))), ?_⟩
  intro E hE m r a s hm w677183 hmn ha hs hr hle w561876
  have h₁ : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have h₂ : E.v364617 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : E.v364617 c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h₄ : E.v364617 c₄ := hE.mono ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _))
  have h₅ : E.v364617 w319233 := hE.mono (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  have h₆ : E.v364617 c₆ := hE.mono (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  refine w264725 E h₁ m r a hm w677183 hmn ha hr ?_
  intro w910240
  obtain ⟨D, D₁, D₂, A₁, A₂, W, Ê, H₁, H₂, hU, hA₁, hA₂, w605465, w776315, hD, w285079, w332206, w643499, w694722, w691389, w524750,
    w226145⟩ := hframe E h₅ m r a hm w677183 hmn ha hr w910240
  have w596599 : E.w323743 m s E.top := (w604799 E h₆ m r s hm w677183 hmn hs hr w910240).1
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (0 : ℕ) := by simp
  exact w890221 E h₂ m r a (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) Ê H₁ H₂ A₁ A₂
    (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D) hcard hm w677183 hmn ha hr (fun _ => w596599) hU hA₁ hA₂ w605465 w776315
    (w752278 E h₄ m r a s hm w677183 hmn ha hs hr w910240 D W w285079)
    (w169087 E h₃ m r a s hm w677183 hmn ha hs hr hle w561876 w910240 D D₁ A₁ W hD w332206 hA₁ w694722 w524750)
    (w169087 E h₃ m r a s hm w677183 hmn ha hs hr hle w561876 w910240 D D₂ A₂ W hD w643499 hA₂ w691389 w226145) w910240

end w920300.w541013

end
