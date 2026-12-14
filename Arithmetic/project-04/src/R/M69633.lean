import Mathlib
import R.M86160
import R.M67315
import R.M81565
import R.M97060
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

section w581168

private theorem w023118 {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  have key : ∀ x : A, algebraMap R A r * x = 0 → x = 0 := by
    intro x hx
    have w387345 : r • x = r • (0 : A) := by
      rw [smul_zero, Algebra.smul_def]
      exact hx
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors hr w387345
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

private theorem w224341 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : w624375 p U m) (j : Fin m) :
    c.v724479 j ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) := by
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    c.w295334 hU
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    inferInstance
  have halg : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      = c.w501774 := c.w163235
  have w822548 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have w973272 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k)
      ∈ nonZeroDivisors (MvPolynomial (ULift.{u} (Fin m)) k) :=
    mem_nonZeroDivisors_of_ne_zero w822548
  have key : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      (MvPolynomial.X (ULift.up.{u} j)) ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) :=
    w023118 w973272
  rw [halg] at key
  rwa [c.w162317 j] at key

end w581168

section w096641

variable {R : Type*} [CommRing R]

theorem w893351 {a b : R} (hb : b ∈ nonZeroDivisors R)
    (h : Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R)) :
    ∃ u : Rˣ, a = (u : R) * b := by
  have ha : a ∈ Ideal.span ({b} : Set R) := by
    rw [← h]
    exact Ideal.mem_span_singleton_self a
  have hb' : b ∈ Ideal.span ({a} : Set R) := by
    rw [h]
    exact Ideal.mem_span_singleton_self b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hb'
  have w651705 : ∀ z : R, z * b = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hb).2
  have w579418 : (d * c - 1) * b = 0 := by
    have hx : d * c * b = b := by rw [mul_assoc, hc, hd]
    rw [sub_mul, one_mul, hx, sub_self]
  have hdc : d * c = 1 := sub_eq_zero.mp (w651705 _ w579418)
  refine ⟨⟨c, d, by rw [mul_comm]; exact hdc, hdc⟩, hc.symm⟩

end w096641

section w812493

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem w165414 {B : Type*} [CommRing B] [Algebra k B]
    (D : Derivation k B B) (h : B) (hD : D h = 0) :
    ∀ x ∈ Ideal.span ({h} : Set B), D x ∈ Ideal.span ({h} : Set B) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Derivation.leibniz, hD, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self h)

theorem w923454 (π : R →ₐ[k] S) (h : R)
    (w441061 : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) :
    ∀ r : R, π r = 0 → π (D r) = 0 := by
  intro r hr
  have hrk : r ∈ Ideal.span ({h} : Set R) := by
    rw [← w441061]
    exact hr
  have h2 : D r ∈ Ideal.span ({h} : Set R) := w165414 D h hD r hrk
  rw [← w441061] at h2
  have h3 : π.toRingHom (D r) = 0 := RingHom.mem_ker.mp h2
  exact h3

def w981223 (π : R →ₐ[k] S) (hπ : Function.Surjective π) (h : R)
    (w441061 : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) : Derivation k S S :=
  D.liftOfSurjective hπ (w923454 π h w441061 D hD)

theorem w545335 (π : R →ₐ[k] S) (hπ : Function.Surjective π)
    (h : R) (w441061 : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) (r : R) :
    w981223 π hπ h w441061 D hD (π r) = π (D r) :=
  D.liftOfSurjective_apply hπ (w923454 π h w441061 D hD) r

end w812493

section w366216

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem w842169 (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ b : Fin (n + 1), M 0 b = if b = 0 then (1 : R) else 0) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [h, Fin.succAbove_zero]
  · intro b _ hb
    simp [h b, hb]
  · intro hb
    exact absurd (Finset.mem_univ (0 : Fin (n + 1))) hb

theorem w253790 (e : ι ≃ Fin (n + 1)) (M : Matrix ι ι R)
    (h : ∀ b : ι, M (e.symm 0) b = if b = e.symm 0 then (1 : R) else 0) :
    M.det =
      (M.submatrix (fun i : Fin n => e.symm i.succ) (fun i : Fin n => e.symm i.succ)).det := by
  have hN : ∀ b : Fin (n + 1),
      (M.submatrix e.symm e.symm) 0 b = if b = 0 then (1 : R) else 0 := by
    intro b
    simp only [Matrix.submatrix_apply]
    rw [h (e.symm b)]
    by_cases hb : b = 0
    · simp [hb]
    · have w713276 : ¬ (e.symm b = e.symm 0) := fun hc => hb (e.symm.injective hc)
      rw [if_neg w713276, if_neg hb]
  have h2 := w842169 (M.submatrix e.symm e.symm) hN
  rw [Matrix.det_submatrix_equiv_self] at h2
  rw [h2, Matrix.submatrix_submatrix]
  rfl

theorem w827501 (e : ι ≃ Fin (n + 1)) (M : Matrix ι ι R)
    (h : ∀ a : ι, M a (e.symm 0) = if a = e.symm 0 then (1 : R) else 0) :
    M.det =
      (M.submatrix (fun i : Fin n => e.symm i.succ) (fun i : Fin n => e.symm i.succ)).det := by
  have h' : ∀ b : ι, M.transpose (e.symm 0) b = if b = e.symm 0 then (1 : R) else 0 :=
    fun b => h b
  have h1 := w253790 e M.transpose h'
  rw [Matrix.det_transpose] at h1
  rw [h1, ← Matrix.transpose_submatrix, Matrix.det_transpose]

end w366216

section w858333

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem w976722 {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B) (hx : ∀ b : ι, x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have h1 : (Matrix.of fun a b : ι => δ a (v b * x b)).map (Ideal.Quotient.mk m)
      = ((Matrix.of fun a b : ι => δ a (x b)).map (Ideal.Quotient.mk m))
          * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rw [Matrix.mul_diagonal]
    simp only [Matrix.map_apply, Matrix.of_apply]
    have hl : δ a (v b * x b) = v b * δ a (x b) + x b * δ a (v b) := by
      rw [Derivation.leibniz]
      simp [smul_eq_mul]
    rw [hl, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hx b),
      zero_mul, add_zero]
    ring
  have key : (Ideal.Quotient.mk m) ((Matrix.of fun a b : ι => δ a (v b * x b)).det
      - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b) = 0 := by
    rw [map_sub, map_mul, map_prod, RingHom.map_det, RingHom.map_det,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, h1, Matrix.det_mul,
      Matrix.det_diagonal]
    ring
  exact Ideal.Quotient.eq_zero_iff_mem.mp key

theorem w331223 {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (q : R →+* S) (δ : ι → Derivation k R R) (δ' : ι → Derivation k S S)
    (w119278 : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S) (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤) (hx : ∀ b : ι, x b ∈ m)
    (w557112 : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hmem
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det ∈ m := Ideal.mem_comap.mp hmem
  have h1 : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    refine congrArg Matrix.det ?_
    ext a b
    simp only [Matrix.map_apply, Matrix.of_apply]
    rw [w119278 a (f b), hf b]
  rw [h1] at hq
  have h2 : ((Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det
      - (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, (v b : S)) ∈ m :=
    w976722 δ' (fun b : ι => (v b : S)) x m hx
  have h3 : ((Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, (v b : S)) ∈ m := by
    have h4 := m.sub_mem hq h2
    simpa using h4
  have hpu : IsUnit (∏ b : ι, (v b : S)) := by
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one ?_
    intro b _
    exact (v b).isUnit
  obtain ⟨w, hw⟩ := w557112.mul hpu
  have w554065 : (w : S) ∈ m := by rw [hw]; exact h3
  exact hm (Ideal.eq_top_of_isUnit_mem m w554065 w.isUnit)

end w858333

section w938652

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem w351360 (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : w624375 p U n) (j : Fin n) (g : Γ(X, U))
    (h : Ideal.span ({g} : Set Γ(X, U)) = Ideal.span ({c.v724479 j} : Set Γ(X, U))) :
    ∃ v : (Γ(X, U))ˣ, g = (v : Γ(X, U)) * c.v724479 j :=
  w893351 (w224341 hU c j) h

end w938652

end w947660
