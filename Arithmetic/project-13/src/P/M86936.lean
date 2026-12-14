import P.M29086

namespace w439130.w078010
open Fintype (card)
open w545473 (w033810)

namespace w163286

theorem w482821 (s r : ℕ) (φ : Type) [Fintype φ] :
    card (w033810 s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [w033810, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem w628012 {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem w522362 {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end w163286

theorem w486265 : w163286 := by
  intro s r φ _
  rw [w163286.w482821]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := w163286.w628012 (n := s + r) hs
  have h2 := w163286.w522362 (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V.w618655
open Fintype (card)

theorem w164562 : w388015 := by
  intro hL σ ι _ F a N B b k ha hF
  have w462571 : ∀ i, v992012 (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have w728137 : v992012 (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => w462571 i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha w728137

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open Fintype (card)

namespace w368317

variable {σ : Type}

theorem w586498 (hL : w450958) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem w231464 (hL : w450958) (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem w721313 (hL : w450958) (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem w002415 (hL : w450958) : v992012 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem w954167 (hL : w450958) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (i : σ) :
    v992012 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem w903527 {τ : Type} (hL : w450958) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 g P)
    (f : σ → τ) : v992012 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem w975226 (hL : w450958) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, v992012 g (M i j)) : v992012 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem w939727 (hL : w450958) {s r : ℕ} {φ γ : Type} (P : w308973 s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    v992012 1 (P.v761929 (w696835 (γ := γ) (φ := φ)) j l k) := by
  unfold w308973.v761929
  split_ifs
  · exact w721313 hL _
  · exact w002415 hL
  · exact w231464 hL 1

theorem w268673 (hL : w450958) {s r : ℕ} {φ γ : Type} (P : w308973 s r φ) (j : ℕ) :
    v992012 ((s + r) * (1 + (s + r))) (w982110 (γ := γ) (φ := φ) P j) :=
  w975226 hL _ fun _ _ => w939727 hL P j _ _

theorem w753561 (hL : w450958) {s r g : ℕ} {φ : Type} (𝓛 : v963597 (Fin s) r)
    (h : 𝓛.v074912 g) : v992012 (r * (2 * g + r)) (w200581 (φ := φ) 𝓛) := by
  unfold w200581 v882934
  refine w903527 hL (w975226 hL _ fun i j => ?_) _
  exact w954167 hL (w903527 hL (h.2.2 i) _) _

end w368317

open w368317 in
theorem w057865 : w368317 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact w586498 hL h1 (w721313 hL _)
  · exact w586498 hL h1 (w721313 hL _)
  · exact w586498 hL h1 (by simpa [w252402, size] using w721313 hL _)
  · refine w586498 hL ?_ (w268673 hL P j)
    nlinarith
  · refine w586498 hL h1 ?_
    show v992012 1 (w907641 _ _ _)
    simpa [w907641] using w721313 hL _
  · refine w586498 hL ?_ (w753561 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open Fintype (card)

namespace w987452

theorem w344873 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (w991129 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [w991129, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem w185658 (hL : w450958) (hF : w388015) (hU : w368317)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : w308973 s r φ} {𝓛 : v963597 (Fin s) r}
    (hP : w359020 D W T θ e t g P 𝓛) (k : w991129 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : v992012 b a) : v992012 (b + 9 * (g + 2) ^ 7) (v022325 P 𝓛 g k a) := by
  have hc : card (w991129 s r φ) ≤ (g + 2) ^ 3 :=
    w344873 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (w252402 P 𝓛) a (v495401 g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (w991129 s r φ) * (v495401 g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (v495401 g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have w586233 : (g + 2) ^ 3 * (v495401 g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [v495401]; ring
  omega

theorem w802182 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end w987452

open w987452 in
theorem w629855 : w987452 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have w754179 := w802182 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : v992012 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ w033810 s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := w185658 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : v022325 P 𝓛 g (fun _ => 0) 1 = v796865 P 𝓛 g := by
      simp [v022325, v796865]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := w185658 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

namespace w405494

variable {σ : Type}

private lemma mono (hL : w450958) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma w219426 (hL : w450958) (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma w723306 (hL : w450958) (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma w796450 (hL : w450958) (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma w340147 (hL : w450958) (i : σ) (k : ℕ) :
    v992012 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (w219426 hL i) k

private lemma w559723 (hL : w450958) (i i' : σ) (k : ℕ) :
    v992012 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (w219426 hL i) (w340147 hL i' k)

end w405494

open w405494 in
theorem w528175 : w405494 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, v992012 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (w219426 hL i)
  have h0 : v992012 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := w723306 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact w796450 hL _
  · unfold w907641
    split_ifs
    · exact hX _
    · exact h0
  · unfold w049674
    split_ifs
    · exact hX _
    · exact h0
  · unfold w479048 v724479 w405995
    have := hW f l
    exact mono hL (by omega) (w559723 hL _ _ _)
  · unfold w759651 w405995
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (w340147 hL _ _)
  · unfold w206809 v724479
    exact mono hL (by split_ifs <;> omega) (w340147 hL _ _)

end w439130.w078010

end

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

end
