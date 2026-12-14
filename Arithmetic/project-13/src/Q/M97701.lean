module
public import Q.M31110

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem w695311 (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem w968919 (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem w732962 (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (w317477 p k i) = z i := by
  ext j; simp [ev, w317477]
theorem w285209 (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (w220534 p k S c) = w220534 p k S' c := by
  ext j; simp [w220534]
theorem v252849 (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (v089970 B z i) =
      v089970 B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [v089970, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, w285209]
theorem w009150 (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (w261492 p y) = w261492 p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [w261492, h]
theorem w126144 (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (w667821 p e i0 y i) = w667821 p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [w667821, h, w009150]
theorem w240270 (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    v089970 B' (v089970 B z) = v089970 (B' * B) z := by
  simp only [v089970, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem v834731 (z : Fin n → WittVector p S) :
    v089970 (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [v089970]
theorem w228837 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    v089970 B (fun i => z i + z' i) = fun i => v089970 B z i + v089970 B z' i :=
  Matrix.mulVec_add _ z z'
theorem w323136 (P : MvPolynomial (V n) k) : ev k (w317477 p k) P = P := by
  have : ev k (w317477 p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, w317477]
  rw [this]; rfl
theorem w480998 {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v w573381 _
    simpa [ev] using w763967.1 (h v.1) v.2 (hP w573381)
theorem w325968 {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (v089970 B z i) = WittVector.truncate m (v089970 B z' i) := by
  simp only [v089970, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end w548559
