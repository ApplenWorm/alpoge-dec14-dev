import Mathlib
import R.M73586
import R.M18840
import R.M91027
import R.M56247
import R.M32825
import R.M59391
import R.M52022
import R.M33294
import R.M76172
import R.M17238
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w027093

private theorem w033433 {X Y : Scheme.{u}} (p : Y ⟶ X)
    (B : List X.IdealSheafData) (E' : List Y.IdealSheafData) (j : ℕ)
    (w550553 : w933046.w189128 (List.map (fun D => D.comap p) B) E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (List.map (fun D => D.comap p) B))
    (hj : j < B.length) (w618255 : j < E'.length) :
    w933046.w189128 (List.take (E'.length - 1) (E'.eraseIdx j))
      (List.map (fun D => D.comap p) (List.take (B.length - 1) (B.eraseIdx j))) := by
  have e1 : List.take (E'.length - 1) (E'.eraseIdx j) = E'.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt w618255))
  have e2 : List.take (B.length - 1) (B.eraseIdx j) = B.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))
  rw [e1, e2, ← List.eraseIdx_map]
  exact w550553.symm.v305169 j w967991

private theorem w610939 {X : Type u} [TopologicalSpace X]
    (w825371 : ∀ x : X, IsOpen (connectedComponent x)) (P : Set X) :
    IsClosed {x : X | connectedComponent x ⊆ P} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, w825371 x, mem_connectedComponent⟩
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
  intro hsub
  refine hx ?_
  rw [connectedComponent_eq hy]
  exact hsub

theorem w826347 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData)
    (w550553 : w933046.w189128 (T.v288993 K f).boundary E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary)
    (w618255 : j < E'.length) :
    w933046.w189128
      (List.take (E'.length - 1)
        ((w207566 ((T.v288993 K f).w430183 E')).eraseIdx j))
      (List.map (fun D => D.comap (w164210 T K f))
        (List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j))) := by
  rw [w367353 ((T.v288993 K f).w430183 E'), w367353 T]
  exact w033433 (w164210 T K f) T.boundary E' j w550553 w967991 hj w618255

theorem w774237 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) : w558238 T j hj := by
  intro h
  have := hV.v980632
  have := w947660.w105573 (T.boundary.get ⟨j, hj⟩)
  have w072596 : TopologicalSpace.NoetherianSpace
      ↥((w743576 T j hj h).toScheme) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace ↥(w867846 T j hj))
  have hqc : AlgebraicGeometry.QuasiCompact
      ((w743576 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) := by
    constructor
    intro V _ _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  have hclosed : IsClosed (w867846 T j hj) :=
    w610939
      (fun x => w701224 _ x) _
  have hinj : Function.Injective ⇑(T.boundary.get ⟨j, hj⟩).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).injective
  have w102701 : IsClosed (⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' w867846 T j hj) :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).isClosedMap _ hclosed
  have hU : Set.range ⇑(w743576 T j hj h).ι = w867846 T j hj :=
    Scheme.Opens.range_ι _
  have hcomp : ⇑((w743576 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
      = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ∘ ⇑(w743576 T j hj h).ι := by
    funext x
    simp
  have hrange :
      Set.range ⇑((w743576 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
        = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' w867846 T j hj := by
    rw [hcomp, Set.range_comp, hU]
  have hsupp : ((AlgebraicGeometry.Scheme.Hom.ker
        ((w743576 T j hj h).ι ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme)
      = closure (Set.range
          ⇑((w743576 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [hsupp, hrange, w102701.closure_eq]
  exact Set.preimage_image_eq _ hinj

end w027093

end w947660
