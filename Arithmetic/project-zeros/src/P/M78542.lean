module
public import P.M01731
public import P.M07945

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765.w045333

open w883580 w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

open Matrix

section Frame

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem w251025 (r : ℕ) (u : ℤ) : (w846005 r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [w846005]
  · intro i l hli
    simp [w846005, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

def w138799 (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) : Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => w846005 r u).submatrix Prod.swap Prod.swap

theorem w406156 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) : (w138799 Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => w846005 r u)
  rw [w138799, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [w251025]

theorem w005503 {N : ℕ} (u : ℤ) (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((w138799 Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = w786356 (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w138799, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [w786356, w846005, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

theorem w639574 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((w138799 Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (w138799 Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (w138799 Φ r u)
    from rfl, ← RingHom.map_det, w406156, map_one]

end Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w390774 {N : ℕ} [NeZero N] {E₁ E₂ : w131897 → σ → ZMod N} (h : w369767 fun o => (E₁ o, E₂ o))
    (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) : w369767 fun o => (M *ᵥ E₁ o, M *ᵥ E₂ o) :=
  w063112.w523873 h
    { toFun := fun z => (M *ᵥ z.1, M *ᵥ z.2)
      invFun := fun z => (M⁻¹ *ᵥ z.1, M⁻¹ *ᵥ z.2)
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

theorem w674271 {N : ℕ} [NeZero N] {E₁ E₂ : w131897 → σ → ZMod N} (h : w369767 fun o => (E₁ o, E₂ o)) :
    w369767 fun o => (E₁ o, E₁ o + E₂ o) :=
  w063112.w523873 h
    { toFun := fun x => (x.1, x.1 + x.2)
      invFun := fun x => (x.1, x.2 - x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w262185 (S : w911996 D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → w228079 r)
    (hb : ∀ φ i, w849085 n (b φ i)) {E : w131897 → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : w369767 E) :
    (w381257 Finset.univ fun φ => Cone.v896483 S n (b φ) fun o l => E o (φ, l)) =
      Cone.v896483 S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), w255659 S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (w883580.Cone.w616143 S (hb q.1 q.2))
  rw [Cone.v896483, w900957.w010747 hu]
  rfl

theorem w121396 (S : w911996 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α))
    (M : Matrix σ σ (ZMod (p ^ n))) (hM : IsUnit M.det) {F₁ F₂ : w131897 → σ → ZMod (p ^ n)}
    (h : w369767 fun o => (F₁ o, F₂ o)) :
    Cone.v896483 S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.v896483 S n A (fun o => M *ᵥ F₂ o) =
      Cone.v896483 S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.v896483 S n A (fun o => M *ᵥ (F₁ o + F₂ o)) := by
  rw [w539702 S hA (w390774 h M hM)]
  simp only [Matrix.mulVec_add]

theorem w403784 {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)
    (a : Φ → w228079 r) (ha : ∀ φ, w192414 n (a φ)) {E₁ E₂ : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (h : w369767 fun o => (E₁ o, E₂ o)) (v : v617641) :
    v173046.w720366 (w := w) P n a E₁ v ⊞₂ v173046.w720366 (w := w) P n a E₂ v =
      v173046.w720366 (w := w) P n a E₁ v ⊞₂ v173046.w720366 (w := w) P n a (fun o => E₁ o + E₂ o) v := by
  unfold v173046.w720366
  split_ifs with h7
  · have h₁ : w369767 E₁ := w063112.w812984 h
    have h₂ : w369767 E₂ := w063112.w949131 h
    have h₃ : w369767 fun o => E₁ o + E₂ o := w063112.w949131 (w674271 h)
    cases v with
    | none =>
      simp only [w497057, w541456]
      rw [w262185 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₁,
        w262185 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₂,
        w262185 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₃]
      have hA : ∀ q : Φ × Fin (r + 1), w849085 n ((a q.1 ∘ Fin.rev) q.2) := fun q => ha q.1 _
      have t1 := w539702 (w.sys P h7) hA h
      exact t1
    | some u =>
      simp only [w497057, w085783]
      set M := (w138799 Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) with w357003
      have hM : IsUnit M.det := by rw [w357003, w639574]; exact isUnit_one
      have key : ∀ E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n),
          (fun φ => Cone.v896483 (w.sys P h7) n (a φ) fun o => w786356 (u : ZMod ((P : ℕ) ^ n)) fun l => E o (φ, l)) =
            fun φ => Cone.v896483 (w.sys P h7) n (a φ) fun o l => (M *ᵥ E o) (φ, l) := by
        intro E
        funext φ
        congr 1
        funext o l
        rw [w357003, w005503]
      have hu : ∀ {E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, w369767 E → w369767 fun o => M *ᵥ E o :=
        fun hE => w063112.w523873 hE
          { toFun := fun z => M *ᵥ z
            invFun := fun z => M⁻¹ *ᵥ z
            left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
            right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }
      have hb : ∀ φ i, w849085 n (a φ i) := fun φ i => ha φ i
      rw [key, key, key, w262185 _ a hb (hu h₁), w262185 _ a hb (hu h₂), w262185 _ a hb (hu h₃)]
      have hA : ∀ q : Φ × Fin (r + 1), w849085 n (a q.1 q.2) := fun q => ha q.1 q.2
      have t1 := w121396 (w.sys P h7) hA M hM h
      exact t1
  · rfl

end w920300.v468098.w990366.w027765.w045333
