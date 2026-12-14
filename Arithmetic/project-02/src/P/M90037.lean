import P.M31453

noncomputable section
namespace w439130.v240138.w327514
open w563048.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
  {Q : Fin m → v921748 K L}

theorem w431130 (V : v005280 L W) (s : Set (v921748 (ResidueField W) V.v760515)) :
    Set.InjOn (fun P : v921748 (ResidueField W) V.v760515 => (⟨V, P⟩ : v782116 L W)) s := fun _ _ _ _ h => by simpa using h

def spec (ν : w984841 W f Q) (V : v005280 L W) : Finset (v921748 (ResidueField W) V.v760515) :=
  (ν.N ∪ Finset.univ.image ν.w538610).preimage (fun P => (⟨V, P⟩ : v782116 L W)) (w431130 V _)

theorem w309092 (ν : w984841 W f Q) {V : v005280 L W} {P : v921748 (ResidueField W) V.v760515} :
    P ∈ spec ν V ↔ ⟨V, P⟩ ∈ ν.N ∨ ⟨V, P⟩ ∈ Set.range ν.w538610 := by
  rw [spec, Finset.mem_preimage]
  simp

theorem w537335 (ν : w984841 W f Q) (V : v005280 L W) : ((spec ν V).card : ℤ) ≤ ν.w156835 V := by
  have h1 : (spec ν V).card ≤ ((ν.N ∪ Finset.univ.image ν.w538610).filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => ⟨V, P⟩) (fun P hP => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨Finset.mem_preimage.1 (Finset.mem_coe.1 hP), trivial⟩) (w431130 V _)
  have h2 : ((ν.N ∪ Finset.univ.image ν.w538610).filter fun b => b.1 = V).card ≤
      (ν.N.filter fun b => b.1 = V).card + (Finset.univ.filter fun j => (ν.w538610 j).1 = V).card := by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [Finset.filter_image]
    exact Finset.card_image_le
  simp only [w984841.w156835, w984841.v259673]
  omega

end w439130.v240138.w327514
