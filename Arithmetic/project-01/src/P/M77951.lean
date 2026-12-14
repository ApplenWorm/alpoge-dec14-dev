import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.w721387
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem w213541 (L : w872523.w911996 Γ ι) (s : Γ) : (L.pow ι).ρ s = blockDiagonal fun _ => L.ρ s := rfl
theorem w822886 (L : w872523.w911996 Γ ι) : (L.pow ι).j = blockDiagonal fun _ => L.j := rfl

def ev (n : ℕ+) : w872523.w603599 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp w872523.w603599.subtype

theorem w191849 (n : ℕ+) {κ μ : Type} (u : Matrix κ μ w872523.w603599) : w872523.w293067 n u = u.map (ev n) := rfl

theorem w305434 (n : ℕ+) (a b : Matrix ι ι w872523.w603599) : w872523.w293067 n (a * b) = w872523.w293067 n a * w872523.w293067 n b := by
  rw [w191849, w191849, w191849, Matrix.map_mul]

theorem w231350 (n : ℕ+) : w872523.w293067 n (1 : Matrix ι ι w872523.w603599) = 1 := by
  rw [w191849, Matrix.map_one _ (map_zero _) (map_one _)]

theorem w237113 (n : ℕ+) (a : Matrix ι ι w872523.w603599) :
    w872523.w293067 n (blockDiagonal fun _ : ι => a) = blockDiagonal fun _ : ι => w872523.w293067 n a := by
  rw [w191849, w191849, blockDiagonal_map _ _ (map_zero _)]

section
variable {R : Type} [Ring R]

theorem w430122 (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (A * blockDiagonal fun _ : ι => D).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      A.submatrix (fun i => (i, k)) (fun i => (i, k')) * D := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem w980527 (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (blockDiagonal (fun _ : ι => D) * A).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      D * A.submatrix (fun i => (i, k)) (fun i => (i, k')) := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]
end

theorem w131586 (L : w872523.w911996 Γ ι) {u : Matrix (ι × ι) (ι × ι) ℤ}
    (hu : u ∈ w872523.Hom (L.pow ι) (L.pow ι) ⊤) (k k' : ι) :
    u.submatrix (fun i => (i, k)) (fun i => (i, k')) ∈ w872523.Hom L L ⊤ := by
  have hu' : _ ∧ _ := hu
  refine (show _ ∧ _ from ⟨?_, fun s _ => ?_⟩)
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k'))) hu'.1
    simp only [w822886, w430122, w980527] at h
    exact h
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k')))
      (hu'.2 s trivial)
    simp only [w213541, w430122, w980527] at h
    exact h

theorem v473848 (L : w872523.w911996 Γ ι) (n : ℕ+) (φ : Matrix ι ι (ZMod n))
    (hφ : ∀ u ∈ w872523.Hom L L ⊤, φ * w872523.v930430 (ZMod n) u = w872523.v930430 (ZMod n) u * φ)
    {u : Matrix (ι × ι) (ι × ι) ℤ} (hu : u ∈ w872523.Hom (L.pow ι) (L.pow ι) ⊤) :
    blockDiagonal (fun _ : ι => φ) * w872523.v930430 (ZMod n) u =
      w872523.v930430 (ZMod n) u * blockDiagonal (fun _ : ι => φ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun (hφ _ (w131586 L hu k k')) i) i'
  have e1 := congrFun (congrFun (w980527 (w872523.v930430 (ZMod n) u) φ k k') i) i'
  have e2 := congrFun (congrFun (w430122 (w872523.v930430 (ZMod n) u) φ k k') i) i'
  simp only [submatrix_apply] at e1 e2
  rw [e1, e2]
  exact h

def w951490 (n : ℕ+) : (ι × ι → ZMod n) →+ Matrix ι ι (ZMod n) where
  toFun p := Matrix.of fun i k => p (i, k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w744109 (n : ℕ+) (p : ι × ι → ZMod n) (i k : ι) : w951490 n p i k = p (i, k) := rfl

theorem w899248 (n : ℕ+) (D : Matrix ι ι (ZMod n)) (p : ι × ι → ZMod n) :
    w951490 n (blockDiagonal (fun _ : ι => D) *ᵥ p) = D * w951490 n p := by
  ext i k
  simp [w744109, mulVec, dotProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem v114539 (n : ℕ+) (x : Matrix ι ι (ZMod n)) : -x = ((n : ℕ) - 1) • x := by
  have h : (n : ℕ) • x = 0 := by ext i j; simp
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n.ne_zero), h]

theorem w991768 (n : ℕ+) (a : Matrix ι ι (ZMod n)) (f : Γ → Matrix ι ι (ZMod n)) (l : List Γ) :
    a * (l.map f).sum = (l.map fun s => a * f s).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

def S (L : w872523.w911996 Γ ι) (n : ℕ+) : AddSubgroup (ι × ι → ZMod n) where
  carrier := {p | ∃ l : List Γ, w951490 n p = (l.map fun s => w872523.w293067 n (L.ρ s)).sum}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l ++ l', by simp [map_add, hl, hl']⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨(List.replicate ((n : ℕ) - 1) l).flatten, ?_⟩
    rw [map_neg, hl, v114539]
    simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

theorem w006465 (L : w872523.w911996 Γ ι) (n : ℕ+) : w872523.Stab (L.pow ι) n (S L n) := by
  rintro t p ⟨l, hl⟩
  refine ⟨l.map (t * ·), ?_⟩
  rw [w213541, w237113, w899248, hl, w991768, List.map_map]
  simp [Function.comp_def, map_mul, w305434]

theorem v044035 (L : w872523.w911996 Γ ι) (X : ℕ) (h : w872523.Sub (L.pow ι) X) : w872523.w671985 L X := by
  intro n
  obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := h n (S L n) (w006465 L n)
  refine ⟨N, hN, hNX, fun φ hφ => ?_⟩
  let v : ι × ι → ZMod n := fun p => (1 : Matrix ι ι (ZMod n)) p.1 p.2
  have hv1 : w951490 n v = 1 := by ext i k; rfl
  have w573381 : v ∈ S L n := ⟨[1], by rw [hv1]; simp [w231350]⟩
  obtain ⟨q, hq⟩ := h2 v w573381
  have hc := v473848 L n φ hφ hu
  have key : N • (blockDiagonal (fun _ : ι => φ) *ᵥ v) ∈ S L n := by
    rw [← mulVec_smul, ← hq, mulVec_mulVec, hc, ← mulVec_mulVec]
    exact h1 _
  obtain ⟨l, hl⟩ := key
  refine ⟨l, ?_⟩
  rw [← hl, map_nsmul, w899248, hv1, mul_one]

end w872523.P.w721387

theorem w872523.P.w373349 : w872523.w721387 := by
  intro Γ ι _ _ _ L X h
  exact w872523.P.w721387.v044035 L X h
