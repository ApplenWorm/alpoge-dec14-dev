import P.M61294
import P.M06258

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open w439130.V.w214750.v126221 (subst)

namespace w270349

variable {s r : ℕ} {φ : Type} (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r)

private theorem w586498 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : v992012 a p) : v992012 b p :=
  (w951798 σ σ a b p 0).1 h hp

private theorem w721313 {σ : Type} (v : σ) : v992012 1 (X v : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.2.1 v

private theorem w002415 {σ : Type} : v992012 1 (1 : MvPolynomial σ ℤ) := by
  have h := (w951798 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem w231464 {σ : Type} : v992012 1 (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.1

private theorem w078165 (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    v992012 1 (P.v761929 (w696835 (γ := 𝓛.γ)) j l k) := by
  unfold w308973.v761929
  split_ifs
  · exact w721313 _
  · exact w002415
  · exact w231464

private theorem w215462 (j : ℕ) :
    v992012 ((s + r) * (1 + (s + r))) (w982110 (γ := 𝓛.γ) P j) := by
  have h := (w951798 (𝓛.γ ⊕ w033810 s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.v761929 (w696835 (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => w078165 P 𝓛 j _ _)
  simpa [w982110, Fintype.card_fin] using h

private theorem w385245 {g : ℕ} (w940077 : 𝓛.v074912 g) :
    v992012 (r * (2 * g + r)) (w200581 (φ := φ) 𝓛) := by
  have hρ : ∀ i, v992012 g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (w951798 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1 (w940077.2.2 i) _
  have hd : ∀ i (k : Fin r), v992012 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (w951798 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have w557112 := (w951798 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r) (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at w557112
  exact (w951798 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (𝓛.γ ⊕ w033810 s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 w557112 _

private theorem w982050 [Fintype φ] {D W T θ e t g : ℕ} (w181343 : w359020 D W T θ e t g P 𝓛)
    (i : w991129 s r φ) : v992012 ((g + 2) ^ 4) (w252402 P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := w181343.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact w586498 h1 (w721313 _)
  · exact w586498 h1 (w721313 _)
  · exact w586498 h1 (w721313 _)
  · refine w586498 ?_ (w215462 P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show v992012 _ (w907641 j f (k, k))
    simp only [w907641, le_refl, ↓reduceIte]
    exact w586498 h1 (w721313 _)
  · refine w586498 ?_ (w385245 𝓛 w181343.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R)

private theorem w359675 (g : ℕ) :
    w021680 c x (v796865 P 𝓛 g) = ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g := by
  simp [v796865, map_prod, map_pow]

private theorem w066188 (g : ℕ) (k : w991129 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    w021680 c x (v022325 P 𝓛 g k a) =
      w021680 c x a * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ (v495401 g - k i) := by
  simp [v022325, map_mul, map_prod, map_pow]

private theorem w071623 (hFE : w989151) {g : ℕ}
    (w762077 : ∀ k a, v992012 ((g + 2) ^ 4) a → v992012 ((g + 2) ^ 20) (v022325 P 𝓛 g k a))
    (E : R) (hE : w021680 c x (v796865 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : v992012 ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ w033810 s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      w021680 c x a = E * w021680 c x A := by
  have w745764 : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [← w359675, mul_comm]; exact hE
  have h := hFE R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g) 0 E
    (w021680 c x a) (fun _ => Nat.zero_le _) w745764
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨v022325 P 𝓛 g 0 a, (w762077 0 a ha).1, ?_⟩
  rw [w066188]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem w040298 [DecidableEq φ] (hFE : w989151) {g : ℕ}
    (w762077 : ∀ k a, v992012 ((g + 2) ^ 4) a → v992012 ((g + 2) ^ 20) (v022325 P 𝓛 g k a))
    (E : R) (hE : w021680 c x (v796865 P 𝓛 g) * E = 1) (i : w991129 s r φ) :
    ∃ a', w021680 c x (w252402 P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ w033810 s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * w021680 c x A := by
  have w745764 : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [← w359675, mul_comm]; exact hE
  have hk : ∀ i', v565515 i 1 i' ≤ v495401 g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold v565515 v495401
    split_ifs <;> omega
  have h := hFE R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g)
    (v565515 i 1) E 1 hk w745764
  have w728137 : ∏ i', w021680 c x (w252402 P 𝓛 i') ^ v565515 i 1 i' = w021680 c x (w252402 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [v565515]
    · intro b _ hb; simp [v565515, hb]
    · simp
  rw [w728137] at h
  refine ⟨E * w021680 c x (v022325 P 𝓛 g (v565515 i 1) 1), ?_,
    v022325 P 𝓛 g (v565515 i 1) 1, (w762077 _ 1 (w586498 (Nat.one_le_pow _ _ (by omega)) w002415)).1, rfl⟩
  rw [w066188, map_one]
  linear_combination h

end w270349

open w270349 in
theorem w482144 : w270349 := by
  intro hFE w617340 w513829 s r D W T θ e t g φ _ _ P 𝓛 w181343 w762077 R _ c x E hE q q' z
  have key : ∀ i, q' (w021680 c x (w252402 P 𝓛 i)) := fun i =>
    ⟨w071623 P 𝓛 c x hFE w762077 E hE _ (w982050 P 𝓛 w181343 i),
      w040298 P 𝓛 c x hFE w762077 E hE i⟩
  have w313712 : q' 1 := by
    have h1 : v992012 ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      w586498 (Nat.one_le_pow _ _ (by omega)) w002415
    obtain ⟨A, hA, hA'⟩ := w071623 P 𝓛 c x hFE w762077 E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (w021680 c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact w313712
    · exact key (.inr (.inr (.inl ())))
  · rw [← (w617340 s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => w021680 c x (v724479 l)) _)
    rw [w513829 s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end w439130.w078010
