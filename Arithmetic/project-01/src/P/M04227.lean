module
public import P.M19729

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open v160468 Matrix

variable {k : Type} [Field k] {𝒮 : w192698 k} {T : Type} [CommRing T] [Algebra k T] (M : v827334 𝒮 T)

theorem w861498 (l : v493898 𝒮) (ω : M.w335355.w382262) :
    w238639 M l ω = (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.w823243.form (l.2 i) (j.elim 0 fun b => M.w335355.v690442 (M.w823243.func (l.1 b)))) none
      fun i => M.w823243.form (l.2 i) ω).det := by
  unfold w238639
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply]

theorem w627228 (l : v493898 𝒮) (ω ω' : M.w335355.w382262) : w238639 M l (ω + ω') = w238639 M l ω + w238639 M l ω' := by
  have h : (fun i => M.w823243.form (l.2 i) (ω + ω')) =
      (fun i => M.w823243.form (l.2 i) ω) + fun i => M.w823243.form (l.2 i) ω' :=
    funext fun i => map_add _ _ _
  rw [w861498, w861498, w861498 M l ω', h, det_updateCol_add]

theorem w614324 (l : v493898 𝒮) (t : T) (ω : M.w335355.w382262) : w238639 M l (t • ω) = t * w238639 M l ω := by
  have h : (fun i => M.w823243.form (l.2 i) (t • ω)) = t • fun i => M.w823243.form (l.2 i) ω :=
    funext fun i => map_smul _ _ _
  rw [w861498, w861498, h, det_updateCol_smul]

def w492406 (l : v493898 𝒮) : M.w335355.w382262 →ₗ[T] T where
  toFun := w238639 M l
  map_add' := w627228 M l
  map_smul' := w614324 M l

@[simp] theorem w439907 (l : v493898 𝒮) (ω : M.w335355.w382262) : w492406 M l ω = w238639 M l ω := rfl

theorem w928759 (l : v493898 𝒮) (z : M.w335355.v124024 𝒮.order) :
    w238639 M l (M.w335355.v690442 z) = 0 := by
  have h := M.w903289 (fun j => Option.elim (finSuccEquiv 𝒮.rank j) z fun b => M.w823243.func (l.1 b))
    fun i => l.2 (finSuccEquiv 𝒮.rank i)
  rw [w238639, ← det_submatrix_equiv_self (finSuccEquiv 𝒮.rank)]
  convert h using 2
  ext i j
  simp only [submatrix_apply, of_apply]
  cases finSuccEquiv 𝒮.rank j <;> rfl

theorem w322440 {T' : Type} [CommRing T'] [Algebra k T'] {M' : v827334 𝒮 T'}
    {φ : M.w335355.w556910 M'.w335355} {u v : T'} (hc : M.w823243.v414766 M'.w823243 φ u v) (l : v493898 𝒮)
    (ω : M.w335355.w382262) : φ.w830426 (w238639 M l ω) = u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * w238639 M' l (φ.push ω) := by
  have hdiff : ∀ γ j, φ.w830426 (M.w823243.form γ (M.w335355.v690442 (M.w823243.func j))) =
      v * u * M'.w823243.form γ (M'.w335355.v690442 (M'.w823243.func j)) := by
    intro γ j
    have hz : (⟨φ.onFun (M.w823243.func j), φ.w624573 (M.w823243.func j).2⟩ :
        M'.w335355.v124024 𝒮.order) = u • M'.w823243.func j := Subtype.ext (hc.1 j)
    rw [hc.2, φ.w356212, hz, map_smul, map_smul, smul_eq_mul, mul_assoc]
  have hM : φ.w830426.mapMatrix (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.w823243.form (l.2 i) (j.elim ω fun b => M.w335355.v690442 (M.w823243.func (l.1 b)))) =
      Matrix.of fun i j => (Option.elim j v fun _ => v * u) *
        (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
          M'.w823243.form (l.2 i) (j.elim (φ.push ω) fun b => M'.w335355.v690442 (M'.w823243.func (l.1 b)))) i j := by
    ext i (_ | b)
    · simp [hc.2]
    · simp [hdiff]
  rw [w238639, RingHom.map_det, hM, det_mul_row, Fintype.prod_option]
  simp only [Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin, w238639]
  ring

end w439130.w611278.w960669
