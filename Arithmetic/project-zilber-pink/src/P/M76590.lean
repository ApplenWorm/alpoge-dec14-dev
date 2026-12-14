module
public import P.M27645

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v477383
open w439130.One

namespace w613565
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem w765631 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem w245046 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    v015178 (M.map f) τ i l = f (v015178 M τ i l) :=
  w765631 f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : w289150 σ s s' r)
  (z : w636955 (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem w635571 : κ.w382262 (z.map f) = (κ.w382262 z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [w289150.w382262, w636955.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem w586248 (i : Fin (s + r + 1)) : κ.v408170 (z.map f) i = f (κ.v408170 z i) := by
  unfold w289150.v408170
  rw [w635571, w765631]

omit [Fintype σ] [DecidableEq σ] in
theorem w544951 : κ.v929462 (z.map f) = f (κ.v929462 z) := by
  unfold w289150.v929462
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem w124579 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem w170181 (a : Fin r') : (Matrix.of fun l' => Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [w636955.map]

end w613565

open w613565 in
theorem w325973 : w613565 := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨w586248 f κ z, w544951 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [w289150.v493246, w124579, w586248, w544951, w635571, w245046, w170181, w765631, apply_ite f, map_ofNat]
  · simp [w289150.w464261, w124579, w586248, map_prod]

end w439130.v262029.w988133.v477383
