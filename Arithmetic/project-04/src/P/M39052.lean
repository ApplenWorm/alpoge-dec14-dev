module

public import P.M88228

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961.w738040.v463352
open v747052 v747052.Sub w145762
universe u
variable {R : Type} [CommRing R] {N N' : w738040.{u} R} (e : N.v463352 N') {ι κ : Type} [Fintype ι] [Fintype κ]

def w003027 (A : N.tov747052.Sub ι) (A' : N'.tov747052.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem w028487 (φ : ℝ) : e.w003027 (N.w206993 φ ι) (N'.w206993 φ ι) :=
  ⟨w685977 φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.w217317 ι⟩).trans (by rw [e.o]))⟩

theorem w239380 : e.w003027 (N.o.pow ι) (N'.o.pow ι) := ⟨N.w217317 ι, congrArg Subtype.val (e.o ι)⟩

namespace w003027
variable {e} {A B : N.tov747052.Sub ι} {A' B' : N'.tov747052.Sub ι} {C : N.tov747052.Sub κ} {C' : N'.tov747052.Sub κ}

theorem v509008 (h : e.w003027 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem v633342 (h : e.w003027 A A') (h' : e.w003027 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.w003027 A A') (hB : e.w003027 B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem w907786 (hA : e.w003027 A A') : N'.w907786 A' = N.w907786 A := by
  rw [w738040.w907786, w738040.w907786, hA.rel e.w239380, e.w239380.rel hA]

theorem mono (hA : e.w003027 A A') (hB : e.w003027 B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.w644840 h))

theorem v479243 (hA : e.w003027 A A') (hB : e.w003027 B B') : e.w003027 (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem w088030 (t : Matrix κ ι R) (hA : e.w003027 A A') (hC : e.w003027 C C') :
    e.w003027 (A ⊓ C.v663963 t) (A' ⊓ C'.v663963 t) :=
  ⟨N.w911396 t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.w088030 t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem w530411 (hA : e.w003027 A A') (hC : e.w003027 C C') : e.w003027 (A.w530411 C) (A'.w530411 C') :=
  ⟨N.w529293 _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.w530411 ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : w446596 t) (hA : e.w003027 A A') : e.w003027 (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := w524835.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem v732127 (t : Matrix κ ι R) (hA : e.w003027 A A') (hC : e.w003027 C C') :
    e.w003027 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [w182493, Sub.v117787] using (hA.w530411 hC).map (w611291 t)

theorem w898605 (v : Matrix ι κ R) {U : κ → N.tov747052.Sub Unit} {U' : κ → N'.tov747052.Sub Unit}
    (hU : ∀ i, e.w003027 (U i) (U' i)) (hA : e.w003027 A A') : e.w003027 (v814383 v U ⊔ A) (v814383 v U' ⊔ A') := by
  classical
  unfold v814383
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).v732127 _ ih

theorem shift (s : ℝ) (hA : e.w003027 A A') :
    e.w003027 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.v509008⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.tov747052.Sub Unit} {U' : T → N'.tov747052.Sub Unit} (hU : ∀ a, e.w003027 (U a) (U' a))
    (x : w801853 R T ι) : e.w003027 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | w530411 _ _ h h' => exact h.w530411 h'
  | map _ ht _ h => exact h.map ht
  | w636857 t _ _ h h' => exact h.w088030 t h'
end w003027

theorem gen {T : Type} {U : T → N.tov747052.Sub Unit} {U' : T → N'.tov747052.Sub Unit} (hU : ∀ a, e.w003027 (U a) (U' a))
    (h : N.v893965 U) : N'.v893965 U' := by
  refine ⟨fun a => (hU a).v509008, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.w003027 S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (w003027.eval hU x), (w003027.eval hU x).rel hS]⟩

end w357961.w738040.v463352
