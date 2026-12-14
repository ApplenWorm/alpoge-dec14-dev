module
public import P.M51909
public import P.M07945

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

open Matrix w357961.w560388

private theorem w262569 (r : ℕ) (u : ℤ) : (w846005 r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [w846005]
  · intro i l hli
    simp [w846005, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

private def w641267 (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => w846005 r u).submatrix Prod.swap Prod.swap

private theorem w009262 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    (w641267 Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => w846005 r u)
  rw [w641267, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [w262569]

private theorem w540632 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ} (u : ℤ)
    (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((w641267 Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = w786356 (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w641267, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [w786356, w846005, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

private theorem w714461 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
    {E : w131897 → σ → ZMod N} (hE : w369767 E) (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) :
    w369767 fun ω => M *ᵥ E ω :=
  w063112.w523873 hE
    { toFun := fun z => M *ᵥ z
      invFun := fun z => M⁻¹ *ᵥ z
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

private theorem w591837 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((w641267 Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (w641267 Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (w641267 Φ r u)
    from rfl, ← RingHom.map_det, w009262, map_one]

private theorem w026412 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
    {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (a : Φ → w228079 r) (ha : ∀ φ i, w849085 n (a φ i))
    {E : w131897 → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : w369767 E) (u : ℤ) :
    (w381257 Finset.univ fun φ => Cone.v896483 S n (a φ) fun ω => w786356 (u : ZMod (p ^ n)) fun l => E ω (φ, l)) =
      Cone.v896483 S n (fun q => a q.1 q.2) fun ω => (w641267 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω := by
  have hF : w369767 fun ω => (w641267 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω :=
    w714461 hE _ (by rw [w591837]; exact isUnit_one)
  obtain ⟨ℒ, w900957, hmem, -, -⟩ :=
    S.w500293 (E := fun q ω => ((w641267 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) hF
  have hu : ∀ q : Φ × Fin (r + 1), w255659 S n (a q.1 q.2)
      (fun ω => ((w641267 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) ∈ ℒ :=
    fun q => hmem q _ (w883580.Cone.w616143 S (ha q.1 q.2))
  rw [Cone.v896483, w900957.w010747 hu]
  refine w660159 fun φ _ => ?_
  rw [Cone.v896483]
  refine w660159 fun i _ => ?_
  simp only [w540632]

theorem w251024 {w : w883580.w178017} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {r : ℕ} (a : Φ → w228079 r) (ha : ∀ φ i, w849085 n (a φ i)) {s : ℕ → ℝ → ℝ≥0} (hs : w849085 n s)
    (hle : ∀ φ i m μ, a φ i m μ ≤ s m μ) {E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (u : ℤ)
    {Γ : Type} {V : w131897 → Γ} (hV : Loc V) :
    w530770 (v173046.w720366 (w := w) P n a E (some u)) (w851296 (w.core P).W' V) ≤
      w530770 (Cone.v896483 (w.sys P hP) n (fun _ => s) E) (w851296 (w.core P).W' V) := by
  have w434411 : v173046.w720366 (w := w) P n a E (some u) = Cone.v896483 (w.sys P hP) n (fun q => a q.1 q.2)
      fun ω => (w641267 Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) *ᵥ E ω := by
    simp only [v173046.w720366, hP, ↓reduceDIte]
    exact w026412 (w.sys P hP) a ha hE u
  rw [w434411]
  have key := w920300.v476208.w506749 (w.sys P hP) (fun q => ha q.1 q.2) hs (fun q => hle q.1 q.2) (w641267 Φ r u)
    (by rw [w009262, Int.cast_one]; exact isUnit_one) hE hV
  exact key

end w920300.v468098.w990366
