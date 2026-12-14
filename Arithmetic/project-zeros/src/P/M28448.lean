module

public import P.M98452
import P.M90789
import P.M74270
import P.M74183
import P.M07851
import P.M28661
import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w874615.w422878.w565040
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w261860 (w : w883580.Field.v690086.w178017 L) (P : Nat.Primes) {ν ν' : Type} [Fintype ν] [Fintype ν']
    {n n' : ℕ} {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {A' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, w849085 n (A i)) (hA' : ∀ i, w849085 n' (A' i))
    {E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} {E' : ν' × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n')}
    {V : ν → w131897 → 𝓞 L} {V' : ν' → w131897 → 𝓞 L} {ε ε' : ℝ} (hE : w.w356504 P n ε E V) (w745764 : w.w356504 P n' ε' E' V') :
    0 ≤ w530770 (w381257 Finset.univ fun i => w.v886128.v439092 P n (A i) (E i))
      (w381257 Finset.univ fun i => w.v886128.v439092 P n' (A' i) (E' i)) := by
  classical
  have w076856 : w369767 fun o i => E i o := hE.1
  have w796217 : w369767 fun o i => E' i o := w745764.1
  have w952469 : ∀ i, w369767 (E i) := (w357961.w080701.w834876.mp w076856).1
  have w515480 : ∀ j, w369767 (E' j) := (w357961.w080701.w834876.mp w796217).1
  have single : ∀ i j, 0 ≤ w530770 (w.v886128.v439092 P n (A i) (E i)) (w.v886128.v439092 P n' (A' j) (E' j)) := by
    intro i j
    simp only [w883580.w178017.v439092]
    split_ifs with h
    · rw [((w.v886128.core P).w870966 _ _).1]
      exact w883580.Cone.w086207 _ (hA i) (w952469 i)
        ((w883580.Cone.w061780.w811294 _ (hA' j) (w515480 j)).w982659 (w515480 j).1)
    · simp
  set u := fun i => w.v886128.v439092 P n (A i) (E i)
  set v := fun j => w.v886128.v439092 P n' (A' j) (E' j)
  calc (0 : ℝ) ≤ ∑ i, ∑ j, w530770 (u i) (v j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => single i j
    _ ≤ ∑ i, w530770 (u i) (w381257 Finset.univ v) := Finset.sum_le_sum fun i _ => w667358 _ _ _
    _ = ∑ i, w530770 (w381257 Finset.univ v) (u i) := Finset.sum_congr rfl fun i _ => w044525 _ _
    _ ≤ w530770 (w381257 Finset.univ v) (w381257 Finset.univ u) := w667358 _ _ _
    _ = w530770 (w381257 Finset.univ u) (w381257 Finset.univ v) := w044525 _ _

end w920300.v476373.w874615.w422878.w565040
