module
public import P.M98452
public import P.M52545
public import P.M01095
public import P.M90789

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w985645
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

open Classical in
theorem w358247 (P : Nat.Primes) {n : ℕ} {a a' : w354910 L} (ha : ∀ τ, w849085 n (a τ))
    (ha' : ∀ τ, w849085 n (a' τ)) (E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 fun o i => E i o) :
    (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P n ((a + a') p.2) (E p)) =
      (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P n (a p.2) (E p)) ⊞₂
        (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P n (a' p.2) (E p)) := by
  have hu : ∀ p, w369767 (E p) := ((w834876 (E := E)).1 hE).1
  simp only [Pi.add_apply]
  unfold w883580.w178017.v439092
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.v886128.sys P h7).w500293 (n := n) (E := E) hE
    have hx : ∀ p : Unit × (L ≃ₐ[ℚ] L), w255659 (w.v886128.sys P h7) n (a p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (w883580.Cone.w616143 _ (ha p.2))
    have hx' : ∀ p : Unit × (L ≃ₐ[ℚ] L), w255659 (w.v886128.sys P h7) n (a' p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (w883580.Cone.w616143 _ (ha' p.2))
    have w081924 : ∀ p : Unit × (L ≃ₐ[ℚ] L), w255659 (w.v886128.sys P h7) n (a p.2 + a' p.2) (E p) =
        w255659 (w.v886128.sys P h7) n (a p.2) (E p) ⊞₂ w255659 (w.v886128.sys P h7) n (a' p.2) (E p) :=
      fun p => w883580.Cone.w890105 _ (ha p.2) (ha' p.2) (hu p)
    have e1 := w883580.Core.w544622 (w.v886128.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => w255659 (w.v886128.sys P h7) n (a p.2 + a' p.2) (E p)
    have e2 := w883580.Core.w544622 (w.v886128.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => w255659 (w.v886128.sys P h7) n (a p.2) (E p)
    have w694113 := w883580.Core.w544622 (w.v886128.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => w255659 (w.v886128.sys P h7) n (a' p.2) (E p)
    rw [← e1, ← e2, ← w694113, ← (w.v886128.core P).w046540, w883580.w201865 hfl _ hx hx']
    simp only [w081924]
  · simp only [dif_neg h7, w883580.w375732, w903466.w360789]

end w920300.v476373.w985645
