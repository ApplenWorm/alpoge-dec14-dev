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
  simp only [ev, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [WittVector.map_coeff]
theorem w732962 (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (w317477 p k i) = z i := by
  ext j
  simp [w317477, ev, WittVector.map_coeff]
theorem w285209 (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (w220534 p k S c) = w220534 p k S' c := by
  ext j
  simp [w220534, WittVector.map_coeff]
theorem v252849 (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (v089970 B z i) =
      v089970 B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp [v089970, Matrix.mulVec, dotProduct, map_sum, w285209]
theorem w009150 (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (w261492 p y) = w261492 p fun j => φ (y j) := by
  ext j
  by_cases hj : j = 0 <;> simp [w261492, hj, WittVector.map_coeff]
theorem w126144 (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (w667821 p e i0 y i) = w667821 p e i0 (fun v => φ (y v)) i := by
  simp only [w667821, map_mul, map_pow, WittVector.map_teichmuller, w009150]
  split_ifs <;> simp [w009150]
theorem w240270 (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    v089970 B' (v089970 B z) = v089970 (B' * B) z := by
  unfold v089970
  rw [Matrix.mulVec_mulVec, Matrix.map_mul]
theorem v834731 (z : Fin n → WittVector p S) :
    v089970 (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  unfold v089970
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
theorem w228837 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    v089970 B (fun i => z i + z' i) = fun i => v089970 B z i + v089970 B z' i := by
  unfold v089970
  exact Matrix.mulVec_add _ z z'
theorem w323136 (P : MvPolynomial (V n) k) : ev k (w317477 p k) P = P := by
  have hX : (fun v : V n => (w317477 p k v.1).coeff v.2) = X := by
    funext v
    simp [w317477]
  simp only [ev, hX, aeval_X_left_apply]
theorem w480998 {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨Q, rfl⟩ := hP
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  refine congrArg (fun f : _ → S => aeval f Q) (funext fun ⟨v, w573381⟩ => ?_)
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.2, Nat.lt_succ_of_le w573381⟩) (h v.1)
theorem w325968 {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (v089970 B z i) = WittVector.truncate m (v089970 B z' i) := by
  simp only [v089970, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, h]
end w548559
