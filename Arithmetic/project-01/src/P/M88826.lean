import P.M50399
import P.M06476
import P.M82723
import P.M92845

namespace w892023

open w217432 w123946 w242173.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def w314679 (i : ι) : w811617 (Σ i, n i) →ₗ[ℚ] w811617 (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def v569708 (a : ∀ i, w811617 (n i)) : w811617 (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def w728112 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def w262090 {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) : (n i → R) × (n i → R) :=
  (w728112 a.1 i, w728112 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem w626890 {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, w728112 x i ⬝ᵥ w728112 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem w390050 {R : Type} [CommRing R] (A : ∀ i, Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    w728112 (blockDiagonal' A *ᵥ x) i = A i *ᵥ w728112 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [w626890, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem w166971 (a : V (Σ i, n i)) (i) :
    w728112 (w443008 (blockDiagonal' Ω) a) i = w443008 (Ω i) (w262090 a i) :=
  congrArg (· + w040329 (w728112 a.2 i)) (w390050 Ω (w040329 a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem w661076 (h : ∀ i, w421579 (Ω i)) : w421579 (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, w626890]
  simp only [w390050]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem w688526 {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : w811617 m → k} (h : w702885 r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem w749777 (a b : w811617 (Σ i, n i)) (x : ∀ i, w811617 (n i)) : (∀ i, w314679 i (v569708 x) = x i) ∧
    (v569708 fun i => w314679 i a) = a ∧ w419095 a b = ∑ i, w419095 (w314679 i a) (w314679 i b) ∧
      (a ∈ w123946.w829584 _ ↔ ∀ i, w314679 i a ∈ w123946.w829584 _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [w419095, w626890, ← Finset.sum_sub_distrib]
    rfl
  · simp only [w123946.w829584, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem w203326 (a b : w811617 (Σ i, n i)) : w419095 a b = ∑ i, w419095 (w314679 i a) (w314679 i b) :=
  (w749777 a b 0).2.2.1

theorem w285992 {a : w811617 (Σ i, n i)} : a ∈ w123946.w829584 _ ↔ ∀ i, w314679 i a ∈ w123946.w829584 _ :=
  (w749777 a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem w953828 {a b : w811617 (Σ i, n i)} (h : ∀ i, w314679 i a = w314679 i b) : a = b :=
  congrArg v569708 (funext h)

def w259928 (U : ∀ i, w811617 (n i) →ₗ[ℚ] w811617 (n i)) : w811617 (Σ i, n i) →ₗ[ℚ] w811617 (Σ i, n i) where
  toFun a := v569708 fun i => U i (w314679 i a)
  map_add' a b := w953828 fun i => by rw [map_add]; exact (U i ∘ₗ w314679 i).map_add a b
  map_smul' c a := w953828 fun i => by rw [map_smul]; exact (U i ∘ₗ w314679 i).map_smul c a

noncomputable def w858142 {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    w811617 m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => w443008 Ω (v382633 a)) fun a b => by
    rw [← w479325]
    congr 1
    ext <;> simp [v382633]

end w892023
