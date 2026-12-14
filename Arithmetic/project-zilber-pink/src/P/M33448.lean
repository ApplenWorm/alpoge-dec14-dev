import P.M02518

set_option autoImplicit false
noncomputable section
namespace w228282.LT.w605654
open Matrix Complex w810138

variable {g₁ r₁ g r : ℕ}

def w232167 (g₁ r₁ g r : ℕ) : w613553 (g₁ + r₁) ⊕ w613553 (g + r) ≃ w613553 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((w573246 g₁ r₁ g r).sumCongr (w573246 g₁ r₁ g r))

theorem w287992 {R : Type} [Zero R] (A : v460876 (g₁ + r₁) R) (B : v460876 (g + r) R) :
    w496204 A B = reindex (w232167 g₁ r₁ g r) (w232167 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

@[simp] theorem w919717 (a : Fin (g₁ + r₁)) :
    w232167 g₁ r₁ g r (.inl (.inl a)) = .inl (w573246 g₁ r₁ g r (.inl a)) := by
  simp [w232167, Equiv.sumSumSumComm]
@[simp] theorem w456227 (a : Fin (g₁ + r₁)) :
    w232167 g₁ r₁ g r (.inl (.inr a)) = .inr (w573246 g₁ r₁ g r (.inl a)) := by
  simp [w232167, Equiv.sumSumSumComm]
@[simp] theorem w752734 (b : Fin (g + r)) :
    w232167 g₁ r₁ g r (.inr (.inl b)) = .inl (w573246 g₁ r₁ g r (.inr b)) := by
  simp [w232167, Equiv.sumSumSumComm]
@[simp] theorem w229421 (b : Fin (g + r)) :
    w232167 g₁ r₁ g r (.inr (.inr b)) = .inr (w573246 g₁ r₁ g r (.inr b)) := by
  simp [w232167, Equiv.sumSumSumComm]

theorem w462249 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) :
    fromRows (w228578 s T) (1 : w300491 ((g₁ + g) + (r₁ + r))) =
      reindex (w232167 g₁ r₁ g r) (w573246 g₁ r₁ g r)
        (fromBlocks (fromRows s (1 : w300491 (g₁ + r₁))) 0 0 (fromRows T (1 : w300491 (g + r)))) := by
  ext p c
  obtain ⟨q, rfl⟩ := (w232167 g₁ r₁ g r).surjective p
  obtain ⟨d, rfl⟩ := (w573246 g₁ r₁ g r).surjective c
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases q with (a | a) | (b | b) <;> rcases d with d | d <;>
    simp [w059633, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply]

theorem w379874 {A : v460876 (g₁ + r₁) ℂ} {B : v460876 (g + r) ℂ} {s : w300491 (g₁ + r₁)} {T : w300491 (g + r)}
    (hA : A * fromRows s (1 : w300491 (g₁ + r₁)) = I • fromRows s (1 : w300491 (g₁ + r₁)))
    (hB : B * fromRows T (1 : w300491 (g + r)) = I • fromRows T (1 : w300491 (g + r))) :
    w496204 A B * fromRows (w228578 s T) (1 : w300491 ((g₁ + g) + (r₁ + r))) =
      I • fromRows (w228578 s T) (1 : w300491 ((g₁ + g) + (r₁ + r))) := by
  rw [w462249, w287992, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hA, hB]
  have hfb : (fromBlocks (I • fromRows s (1 : w300491 (g₁ + r₁))) 0 0 (I • fromRows T (1 : w300491 (g + r))) :
      Matrix (w613553 (g₁ + r₁) ⊕ w613553 (g + r)) (Fin (g₁ + r₁) ⊕ Fin (g + r)) ℂ) =
      I • fromBlocks (fromRows s (1 : w300491 (g₁ + r₁))) 0 0 (fromRows T (1 : w300491 (g + r))) := by
    simp only [fromBlocks_smul, smul_zero]
  rw [hfb]
  rfl

theorem w787428 {A : v460876 (g₁ + r₁) ℂ} {B : v460876 (g + r) ℂ} {μ : ℂ} {w : w613553 (g₁ + r₁) ⊕ w613553 (g + r) → ℂ}
    (h : fromBlocks A 0 0 B *ᵥ w = μ • w) :
    w496204 A B *ᵥ (w ∘ (w232167 g₁ r₁ g r).symm) = μ • (w ∘ (w232167 g₁ r₁ g r).symm) := by
  rw [w287992, reindex_apply, submatrix_mulVec_equiv]
  have hw : (w ∘ ⇑(w232167 g₁ r₁ g r).symm) ∘ ⇑(w232167 g₁ r₁ g r).symm.symm = w := by
    funext x; simp
  rw [hw, h]
  rfl

theorem w152498 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim u (0 : n → ℂ) = Sum.elim (A *ᵥ u) (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem w960920 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : n → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → ℂ) u = Sum.elim (0 : m → ℂ) (B *ᵥ u) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem w188134 {m n : Type} (μ : ℂ) (u : m → ℂ) : Sum.elim (μ • u) (0 : n → ℂ) = μ • Sum.elim u (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp
theorem w994720 {m n : Type} (μ : ℂ) (u : n → ℂ) : Sum.elim (0 : m → ℂ) (μ • u) = μ • Sum.elim (0 : m → ℂ) u := by
  ext x; rcases x with x | x <;> simp

theorem w189068 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) (d : Fin (g₁ + r₁) ⊕ Fin (g + r)) :
    (star fun a => fromRows (w228578 s T) (1 : w300491 ((g₁ + g) + (r₁ + r))) a (w573246 g₁ r₁ g r d)) =
      (star fun k => fromBlocks (fromRows s (1 : w300491 (g₁ + r₁))) 0 0 (fromRows T (1 : w300491 (g + r))) k d) ∘
        (w232167 g₁ r₁ g r).symm := by
  funext a
  simp [w462249, reindex_apply]

theorem w679912 {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : a) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inl d)) = Sum.elim (star fun k => X k d) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp
theorem w258149 {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : b) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inr d)) = Sum.elim (0 : m → ℂ) (star fun k => Y k d) := by
  funext k; rcases k with k | k <;> simp

theorem w455295 {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (k : α) :
    (Pi.single (e k) (1 : ℂ) : β → ℂ) = (Pi.single k (1 : ℂ) : α → ℂ) ∘ e.symm := by
  funext x; simp [Pi.single_apply, Equiv.symm_apply_eq]
theorem w035793 {m n : Type} [DecidableEq m] [DecidableEq n] (x : m) :
    (Pi.single (Sum.inl x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (Pi.single x (1 : ℂ)) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]
theorem w861782 {m n : Type} [DecidableEq m] [DecidableEq n] (x : n) :
    (Pi.single (Sum.inr x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (0 : m → ℂ) (Pi.single x (1 : ℂ)) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]

theorem w364650 {s : w300491 (g₁ + r₁)} {T : w300491 (g + r)} {A : v460876 (g₁ + r₁) ℂ} {B : v460876 (g + r) ℂ}
    (hA : w576305 s A) (hB : w576305 T B) : w576305 (w228578 s T) (w496204 A B) := by
  refine ⟨w379874 hA.1 hB.1, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left w674330 =>
      rw [← w350908 (r := r), w189068, w679912]
      exact w787428 (by rw [w152498, hA.2.1 w674330, w188134])
    | right w399631 =>
      rw [← w983547 (r₁ := r₁), w189068, w258149]
      exact w787428 (by rw [w960920, hB.2.1 w399631, w994720])
  · intro j
    induction j using Fin.addCases with
    | left w630743 =>
      have h3 := hA.2.2 w630743
      simp only [low] at h3 ⊢
      rw [← w713734 (g := g), ← w919717 (g := g) (r := r), w455295, w035793]
      exact w787428 (by rw [w152498, h3, w188134])
    | right w367541 =>
      have h3 := hB.2.2 w367541
      simp only [low] at h3 ⊢
      rw [← w489493 (g₁ := g₁), ← w752734 (g₁ := g₁) (r₁ := r₁), w455295, w861782]
      exact w787428 (by rw [w960920, h3, w994720])

theorem w750750 (h4 : w781981) {s : w300491 (g₁ + r₁)} {T : w300491 (g + r)} (hs : s ∈ w982834 g₁ r₁) (hT : T ∈ w982834 g r)
    (hX : w228578 s T ∈ w982834 (g₁ + g) (r₁ + r)) : w779923 (w228578 s T) = w496204 (w779923 s) (w779923 T) := by
  have hA : w576305 s (w779923 s) := ((h4 g₁ r₁ s hs).2.1 _).2 rfl
  have hB : w576305 T (w779923 T) := ((h4 g r T hT).2.1 _).2 rfl
  exact (((h4 (g₁ + g) (r₁ + r) (w228578 s T) hX).2.1 _).1 (w364650 hA hB)).symm

end w228282.LT.w605654
