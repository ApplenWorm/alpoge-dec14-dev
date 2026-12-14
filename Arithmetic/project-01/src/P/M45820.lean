import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V.v817492 w439130.V.w618655 w545473

private theorem w586498 (hL : w450958) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem w002415 (hL : w450958) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : v992012 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem w167743 (hL : w450958) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : v992012 g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem w480969 (hL : w450958) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) : v992012 g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem w996726 (hL : w450958) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem w248387 (hL : w450958) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w266155 (hL : w450958) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem w383737 (hL : w450958) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) ∧ v992012 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem w975226 (hL : w450958) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, v992012 g (M i j)) :
    v992012 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem w826910 (hL : w450958) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : v992012 1 (w907641 (γ := γ) j f q) := by
  apply w002415 hL
  unfold w907641
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem w620143 (hL : w450958) (𝓛 : v963597 (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    v992012 ((s + r) * (1 + (s + r))) ((w551600 (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := w975226 hL (g := 1) ((w551600 (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply w002415 hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact w826910 hL j f (a, b))
  simpa using h

private theorem w398816 (hL : w450958) {g : ℕ} (P : w308973 s r φ)
    (𝓛 : v963597 (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : v992012 (g + 2) (w293657 P 𝓛 j f l k) := by
  have hu : v992012 1 (w405995 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    w002415 hL (Or.inl ⟨_, rfl⟩)
  have w573381 : v992012 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply w002415 hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : v992012 1 (P.v761929 (w696835 (γ := 𝓛.γ)) j l k) := by
    apply w002415 hL
    unfold w308973.v761929
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := w248387 hL (w248387 hL hu (w266155 hL w573381 (P.σ j k))) hF
  refine w586498 hL ?_ h
  have := hσ j k
  omega

theorem w408773 : w171711 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, w689286, w811323, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (w811323 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : v992012 (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((w293657 P 𝓛 j f * (w551600 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (w383737 hL Finset.univ _ (fun k _ =>
      w248387 hL (w398816 hL P 𝓛 hσ j f l k) (w620143 hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : v992012 g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply w167743 hL
    have h1 := (w689286 f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : v992012 1 (w049674 (γ := 𝓛.γ) P j f i) := by
    apply w002415 hL
    unfold w049674
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : v992012 ((s + r) * 1) (∏ i' : Fin (s + r), w907641 (γ := 𝓛.γ) j f (i', i')) := by
    have h := (w383737 hL Finset.univ _ (fun i' _ =>
      w826910 (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := w248387 hL (w248387 hL he hy) hd
  have hB' : v992012 (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := w586498 hL (by omega) hB
  have hsub := w996726 hL hA (w480969 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine w586498 hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end w439130.w078010
