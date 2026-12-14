module
public import P.M87410

@[expose] public section

noncomputable section

namespace w439130.w408040.w064542

open MvPolynomial

section w738162

variable {F : Type} [Field F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}

def w043340 (s : v329938 ρ) {n : ℕ} (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1))
    (a : Fin s.N) : MvPolynomial (Fin n) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => ∑ j, C (y j l) * X j) (s.σ a b)

def w438239 (s : v329938 ρ) (v : AbsoluteValue F ℝ) : ℝ :=
  ∏ a, ∏ b, ∏ μ ∈ (s.σ a b).support, max 1 (v ((s.σ a b).coeff μ))

abbrev w848456 (r n : ℕ) : Type := Fin (r + 1) ⊕ (Fin n × Fin (r + 1)) ⊕ Fin n

def w819356 (n : ℕ) (l : Fin (r + 1)) : MvPolynomial (w848456 r n) F := X (Sum.inl l)

def w459249 {n : ℕ} (j : Fin n) (l : Fin (r + 1)) : MvPolynomial (w848456 r n) F := X (Sum.inr (Sum.inl (j, l)))

def w979090 (r : ℕ) {n : ℕ} (j : Fin n) : MvPolynomial (w848456 r n) F := X (Sum.inr (Sum.inr j))

def w733341 (s : v329938 ρ) (n : ℕ) (b : Fin (r + 1)) : Ideal (MvPolynomial (w848456 r n) F) :=
  Ideal.span (Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun p : ι × Fin n => ∑ l, w459249 p.2 l * rename Sum.inl (pderiv l (ρ p.1))) ∪
    Set.range (fun a => aeval (Sum.elim (w819356 (F := F) n) fun l =>
      ∑ j, w979090 (F := F) r j * w459249 j l) (s.σ a b)))

end w738162

section Algebra

variable {K : Type} [CommRing K] {n : ℕ}

def w352313 {κ : Type} (z : κ → K) (y : Fin n → κ → K) (p : κ × κ) : MvPolynomial (Fin n) K :=
  C (z p.1) * ∑ j, C (y j p.2) * X j - C (z p.2) * ∑ j, C (y j p.1) * X j

def w153806 {α π : Type} {a N₀ : ℕ} (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K)
    (A : Fin a → α) (B : Fin N₀ → π) : MvPolynomial (Fin n) K :=
  (∏ i, ω (A i)) * ∏ j, l (B j)

def subst (G : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  aeval (fun i => ∑ j, C (G i j) * X j) q

def w459914 {D : ℕ} (τ : Fin D → Fin n → ℤ) (e : Fin D → MvPolynomial (Fin n) K) :
    Matrix (Fin D) (Fin D) K :=
  Matrix.of fun k k' => eval (fun i => (τ k i : K)) (e k')

end Algebra

def w524712 (K : Type) [Field K] {n D : ℕ} (τ : Fin D → Fin n → ℤ) (N : ℕ) : Prop :=
  (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N → (∀ k, eval (fun i => (τ k i : K)) q = 0) → q = 0) ∧
    ∀ c : Fin D → K, ∃ q : MvPolynomial (Fin n) K, q.IsHomogeneous N ∧ ∀ k, eval (fun i => (τ k i : K)) q = c k

theorem w614160 {K : Type} [Field K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K) {N : ℕ}
    {q : MvPolynomial (Fin n) K} (hq : q ∈ homogeneousSubmodule (Fin n) K N) :
    subst G q ∈ homogeneousSubmodule (Fin n) K N := by
  rw [mem_homogeneousSubmodule] at hq ⊢
  have h := hq.aeval (fun i => ∑ j, C (G i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (G i j) j)
  rwa [one_mul] at h

def w185053 {K : Type} [Field K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    homogeneousSubmodule (Fin n) K N →ₗ[K] homogeneousSubmodule (Fin n) K N where
  toFun q := ⟨subst G q, w614160 G q.2⟩
  map_add' p q := Subtype.ext (map_add (aeval fun i => ∑ j, C (G i j) * X j) _ _)
  map_smul' c q := Subtype.ext (by simp [subst])

end w439130.w408040.w064542
