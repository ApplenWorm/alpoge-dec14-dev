import P.M32302

set_option autoImplicit false
noncomputable section
namespace w228282.LT.w605654
open Matrix Complex w810138

variable {g₁ r₁ g r : ℕ}

theorem w857132 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) (x y) :
    w228578 s T x y = fromBlocks s 0 0 T ((w573246 g₁ r₁ g r).symm x) ((w573246 g₁ r₁ g r).symm y) := by
  simp [w228578, reindex_apply]
@[simp] theorem w341091 (i : Fin g₁) : (w573246 g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.castAdd g i)) = .inl (Fin.castAdd r₁ i) := by
  rw [Equiv.symm_apply_eq, w350908]
@[simp] theorem w477060 (j : Fin r₁) : (w573246 g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = .inl (Fin.natAdd g₁ j) := by
  rw [Equiv.symm_apply_eq, w713734]
@[simp] theorem w039875 (i : Fin g) : (w573246 g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i)) = .inr (Fin.castAdd r i) := by
  rw [Equiv.symm_apply_eq, w983547]
@[simp] theorem w839214 (j : Fin r) : (w573246 g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = .inr (Fin.natAdd g j) := by
  rw [Equiv.symm_apply_eq, w489493]

theorem w149901 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) : v918804 (w228578 s T) = w026565 (v918804 s) (v918804 T) := by
  apply w764084 <;> intro i j <;> simp [v918804, w857132]
theorem w826247 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) : w476996 (w228578 s T) = w026565 (w476996 s) (w476996 T) := by
  apply w764084 <;> intro i j <;> simp [w476996, w857132]
theorem w818645 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) :
    (w228578 s T).submatrix (Fin.natAdd (g₁ + g)) (Fin.natAdd (g₁ + g)) =
      w026565 (s.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  apply w764084 <;> intro i j <;> simp [w857132]
theorem w734980 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) : (w228578 s T)ᵀ = w228578 sᵀ Tᵀ := by
  ext x y; simp only [transpose_apply, w857132]
  rcases (w573246 g₁ r₁ g r).symm x with a | a <;> rcases (w573246 g₁ r₁ g r).symm y with b | b <;> simp
theorem w857999 {s s' : w300491 (g₁ + r₁)} {T T' : w300491 (g + r)} (h : w228578 s T = w228578 s' T') : s = s' ∧ T = T' := by
  constructor
  · ext a b; have := congrFun (congrFun h (w573246 g₁ r₁ g r (.inl a))) (w573246 g₁ r₁ g r (.inl b))
    simpa [w857132] using this
  · ext a b; have := congrFun (congrFun h (w573246 g₁ r₁ g r (.inr a))) (w573246 g₁ r₁ g r (.inr b))
    simpa [w857132] using this


section PD
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem w736821 {k : Type} [Fintype k] {M : Matrix k k ℝ} (hM : M.PosDef) (v : k → ℝ) : 0 ≤ star v ⬝ᵥ M *ᵥ v := by
  by_cases w573381 : v = 0
  · simp [w573381]
  · exact le_of_lt (hM.dotProduct_mulVec_pos w573381)
theorem w982559 {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) ?_
  intro x hx
  have e : star x ⬝ᵥ fromBlocks A 0 0 B *ᵥ x =
      star (fun a => x (Sum.inl a)) ⬝ᵥ A *ᵥ (fun a => x (Sum.inl a)) + star (fun a => x (Sum.inr a)) ⬝ᵥ B *ᵥ (fun a => x (Sum.inr a)) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, mulVec]
  rw [e]
  by_cases hu : (fun a => x (Sum.inl a)) = 0
  · have w573381 : (fun a => x (Sum.inr a)) ≠ 0 := by
      intro w573381; apply hx; funext c; rcases c with a | a
      · exact congrFun hu a
      · exact congrFun w573381 a
    have := hB.dotProduct_mulVec_pos w573381; have := w736821 hA (fun a => x (Sum.inl a)); linarith
  · have := hA.dotProduct_mulVec_pos hu; have := w736821 hB (fun a => x (Sum.inr a)); linarith
end PD

section w388337
variable {m₁ m₂ : ℕ}
theorem w340979 {R : Type} [Zero R] {n₁ n₂ : ℕ} {A A' : Matrix (Fin m₁) (Fin n₁) R} {B B' : Matrix (Fin m₂) (Fin n₂) R}
    (h : w026565 A B = w026565 A' B') : A = A' ∧ B = B' := by
  constructor
  · ext i j; have := congrFun (congrFun h (Fin.castAdd m₂ i)) (Fin.castAdd n₂ j); simpa using this
  · ext i j; have := congrFun (congrFun h (Fin.natAdd m₁ i)) (Fin.natAdd n₁ j); simpa using this
theorem w529083 (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (w026565 A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    have e1 : (w026565 A B).submatrix (Fin.castAdd m₂) (Fin.castAdd m₂) = A := by ext i j; simp
    have e2 : (w026565 A B).submatrix (Fin.natAdd m₁) (Fin.natAdd m₁) = B := by ext i j; simp
    exact ⟨e1 ▸ h.submatrix (Fin.castAdd_injective _ _), e2 ▸ h.submatrix (Fin.natAdd_injective _ _)⟩
  · rintro ⟨hA, hB⟩
    have : w026565 A B = (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp [w026565, reindex_apply]
    rw [this]; exact (w982559 hA hB).submatrix finSumFinEquiv.symm.injective
theorem w628231 {R : Type} [CommRing R] (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₂) (Fin m₂) R) :
    (w026565 A B).IsSymm ↔ A.IsSymm ∧ B.IsSymm := by
  constructor
  · intro h
    have : w026565 Aᵀ Bᵀ = w026565 A B := by
      rw [← h.eq]; apply w764084 <;> intro i j <;> simp
    exact ⟨(w340979 this).1, (w340979 this).2⟩
  · rintro ⟨hA, hB⟩
    show (w026565 A B)ᵀ = w026565 A B
    apply w764084 <;> intro i j <;> simp [hA.apply, hB.apply]
end w388337

variable {g₁ r₁ g r : ℕ}
theorem w716168 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) : (w228578 s T).IsSymm ↔ s.IsSymm ∧ T.IsSymm := by
  constructor
  · intro h
    have := w857999 (h.eq.symm.trans (w734980 s T)).symm
    exact ⟨this.1, this.2⟩
  · rintro ⟨h1, h2⟩
    show (w228578 s T)ᵀ = w228578 s T
    rw [w734980, h1.eq, h2.eq]

theorem w505129 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) :
    w228578 s T ∈ w982834 (g₁ + g) (r₁ + r) ↔ s ∈ w982834 g₁ r₁ ∧ T ∈ w982834 g r := by
  have e : (w228578 s T).submatrix (Fin.castAdd (r₁ + r)) (Fin.castAdd (r₁ + r)) = w026565 (v918804 s) (v918804 T) := w149901 s T
  simp only [w982834, Set.mem_setOf_eq, w499241]
  rw [e, w339742 _ (by simp), w529083, w628231, w716168]
  simp only [v918804]
  tauto


section w202300
variable {g₁ r₁ g r : ℕ}
theorem w579181 {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) (x : Fin (m₁ + m₂) → ℝ) :
    x ⬝ᵥ w026565 A B *ᵥ x = (fun i => x (Fin.castAdd m₂ i)) ⬝ᵥ A *ᵥ (fun i => x (Fin.castAdd m₂ i)) +
      (fun i => x (Fin.natAdd m₁ i)) ⬝ᵥ B *ᵥ (fun i => x (Fin.natAdd m₁ i)) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add]

theorem w661205 {k : ℕ} {τ : w300491 k} (h : τ ∈ w499241 k) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 (ne_of_gt h.2.det_pos)

theorem w328379 {s : w300491 (g₁ + r₁)} {T : w300491 (g + r)} (hs : s ∈ w982834 g₁ r₁) (hT : T ∈ w982834 g r) :
    w340883 (w228578 s T) = fromRows (w026565 (w340883 s).toRows₁ (w340883 T).toRows₁) (w026565 (w340883 s).toRows₂ (w340883 T).toRows₂) := by
  have h1 : IsUnit ((v918804 s).map im).det := w661205 hs.2
  have h2 : IsUnit ((v918804 T).map im).det := w661205 hT.2
  simp only [w340883, w149901, w826247, w339742 _ Complex.zero_re, w339742 _ Complex.zero_im, w838501 _ _ h1 h2, w210994,
    w629853, w994158, toRows₁_fromRows, toRows₂_fromRows]

theorem w783054 {s : w300491 (g₁ + r₁)} {T : w300491 (g + r)} (hs : s ∈ w982834 g₁ r₁) (hT : T ∈ w982834 g r) :
    w833695 (w228578 s T) = w026565 (w833695 s) (w833695 T) := by
  have e : (w340883 (w228578 s T)).toRows₂ = w026565 (w340883 s).toRows₂ (w340883 T).toRows₂ := by rw [w328379 hs hT, toRows₂_fromRows]
  simp only [w833695, e, v708981, w339742 _ Complex.ofReal_zero, w027768, w826247, w210994, w465775, w782912, w818645]

theorem w101396 {m₁ m₂ : ℕ} {c : ℝ} {τ₁ : w300491 m₁} {τ₂ : w300491 m₂} (h1 : v354052 c τ₁) (h2 : v354052 c τ₂)
    (h : w026565 τ₁ τ₂ ∈ w499241 (m₁ + m₂)) : v354052 c (w026565 τ₁ τ₂) := by
  have p1 : ∀ i, 0 < (τ₁ i i).im := fun i => by simpa using h1.1.2.diag_pos (i := i)
  have p2 : ∀ i, 0 < (τ₂ i i).im := fun i => by simpa using h2.1.2.diag_pos (i := i)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h1.2.1 i
    · simpa using h2.2.1 i
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.1 i j
    · simpa using (p1 i).le
    · simpa using (p2 i).le
    · simpa using h2.2.2.1 i j
  · intro x
    rw [w339742 _ Complex.zero_im, w579181, Fin.sum_univ_add]
    have a1 := h1.2.2.2.1 (fun i => x (Fin.castAdd m₂ i))
    have a2 := h2.2.2.2.1 (fun i => x (Fin.natAdd m₁ i))
    simp only [w378048, w858568]
    linarith [mul_add c (∑ i, (τ₁ i i).im * x (Fin.castAdd m₂ i) ^ 2) (∑ i, (τ₂ i i).im * x (Fin.natAdd m₁ i) ^ 2)]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.2.2 i j
    · norm_num
    · norm_num
    · simpa using h2.2.2.2.2 i j

theorem w021868 (c : ℝ) (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) (hs : w869835 c s) (hT : w869835 c T) :
    w869835 c (w228578 s T) := by
  have hm : w228578 s T ∈ w982834 (g₁ + g) (r₁ + r) := (w505129 s T).2 ⟨hs.1, hT.1⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [w149901]; exact w101396 hs.2.1 hT.2.1 (w149901 s T ▸ hm.2)
  · rw [w328379 hs.1 hT.1]
    intro i j
    rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [toRows₁] using hs.2.2.1 (.inl i) j
    · simp
    · simp
    · simpa [toRows₁] using hT.2.2.1 (.inl i) j
    · simpa [toRows₂] using hs.2.2.1 (.inr i) j
    · simp
    · simp
    · simpa [toRows₂] using hT.2.2.1 (.inr i) j
  · rw [w783054 hs.1 hT.1]
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hs.2.2.2 i j
    · simp
    · simp
    · simpa using hT.2.2.2 i j
end w202300

end w228282.LT.w605654
