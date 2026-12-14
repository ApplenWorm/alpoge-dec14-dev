module
public import P.M30483
public import P.M98436
public import P.M24116

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w959719
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

open Classical in
theorem w740334 {ν : Type} [Fintype ν] [DecidableEq ν] (P : Nat.Primes) (n : ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i))
    (E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o i => E i o)
    (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0) :
    (w381257 Finset.univ fun γ => w381257 Finset.univ fun τ' =>
        if (γ, τ') ∈ w381627 then w.v886128.v439092 P n (a (γ, τ')) (E (γ, τ')) else 0) =
      w381257 Finset.univ fun i => w.v886128.v439092 P n (a i) (E i) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have w413653 := w883580.w684230 hE
    obtain ⟨K, hK, hmem, -⟩ := w525773 (w883580.w003893 hE)
      (x := fun i => w255659 (w.v886128.sys P h7) n (a i) (E i))
      fun i => ⟨(w883580.Cone.w005909 (w.v886128.sys P h7) (ha i)).w252960 _ (w413653 i),
        (w883580.Cone.w005909 (w.v886128.sys P h7) (ha i)).eqv.v062926 (w413653 i)⟩
    have w366007 : (w.v886128.core P).v133105 0 = 0 := by
      have h := w883580.Core.w544622 (w.v886128.core P) (∅ : Finset Unit) (fun _ => 0)
      simpa [w381257] using h
    have hif : ∀ i, (if i ∈ w381627 then w.v886128.v439092 P n (a i) (E i) else 0) =
        (w.v886128.core P).v133105 (w255659 (w.v886128.sys P h7) n (a i) (E i)) := by
      intro i
      simp only [w883580.w178017.v439092, dif_pos h7]
      split_ifs with hi
      · rfl
      · rw [ha0 i hi, w883580.Cone.w549911 (w.v886128.sys P h7) (w413653 i), w366007]
    have w660186 : (fun γ => w381257 Finset.univ fun τ' =>
        if (γ, τ') ∈ w381627 then w.v886128.v439092 P n (a (γ, τ')) (E (γ, τ')) else 0) =
        fun γ => (w.v886128.core P).v133105 (w381257 Finset.univ fun τ' => w255659 (w.v886128.sys P h7) n (a (γ, τ')) (E (γ, τ'))) := by
      funext γ
      rw [w883580.Core.w544622 (w.v886128.core P)]
      exact w660159 fun τ' _ => hif (γ, τ')
    rw [w660186, ← w883580.Core.w544622 (w.v886128.core P)]
    have hr : (fun i => w.v886128.v439092 P n (a i) (E i)) =
        fun i => (w.v886128.core P).v133105 (w255659 (w.v886128.sys P h7) n (a i) (E i)) := by
      funext i
      simp only [w883580.w178017.v439092, dif_pos h7]
    rw [hr, ← w883580.Core.w544622 (w.v886128.core P)]
    congr 1
    rw [← w883580.Cone.w231364.w886462 hK Finset.univ Finset.univ (fun q => hmem q),
      Finset.univ_product_univ]
  · have hz : ∀ i, w.v886128.v439092 P n (a i) (E i) = 0 := fun i => by
      simp only [w883580.w178017.v439092, dif_neg h7]
    simp only [hz, ite_self, w883580.w375732]

end w883580.Field.v690086.w959719
