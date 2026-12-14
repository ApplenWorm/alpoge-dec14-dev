import P.M29086
import P.M51896

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w545473

namespace w673163

variable {s r : ℕ} {φ : Type}

theorem w515303 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : w991129 s r φ → R) (i₀ : w991129 s r φ) (n : ℕ) :
    ∏ i, F i ^ w545473.v565515 i₀ n i = F i₀ ^ n := by
  simp [w545473.v565515, pow_ite]

theorem w898346 {ι : Type} [Fintype ι] (κ : v088177 ι) (D W : ℕ) :
    κ.v798554 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold v088177.v798554
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem w878828 {κ : v088177 (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.w225876 W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem w594580 [Fintype φ] [DecidableEq φ] {P : w308973 s r φ} {D W T θ g : ℕ}
    (hP : P.w626514 W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : w991129 s r φ) : w050994 P D W j f i ≤ v495401 g := by
  obtain ⟨-, -, -, w068746, hG, -⟩ := hP
  have h1 := w898346 (P.shape f) D W
  have h2 := w878828 (w068746 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : w991129 s r φ) n, w545473.v565515 i₀ n i ≤ n := fun i₀ n => by
    unfold w545473.v565515
    split_ifs <;> omega
  have hk : w050994 P D W j f i ≤ (P.shape f).v798554 D W + P.G j := by
    have h5 := hs (w756120 (P.shape f).real) ((P.shape f).v798554 D W)
    have w911673 := hs w871733 (P.G j)
    simp only [w050994, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold v495401
  nlinarith

theorem w840545 [Fintype φ] [DecidableEq φ] (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : w033810 s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, w021680 c x (w252402 P 𝓛 i) ^ w050994 P D W j f i =
      w021680 c x (w405995 (P.shape f).real) ^ (P.shape f).v798554 D W *
        w021680 c x (size (P.shape f).real) ^ P.G j := by
  simp only [w050994, Pi.add_apply, pow_add, Finset.prod_mul_distrib, w515303]
  cases (P.shape f).real
  · simp [w252402, w756120, size]
  · simp only [↓reduceIte, w515303]
    simp [w252402, w756120, w871733, size]

end w673163

open w673163 in
theorem w606902 : w673163 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 w181343 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := w181343
  have hden : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [mul_comm, ← hE]
    simp [v796865, map_prod, map_pow]
  have key := hFE R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g)
    (w050994 P D W j f) E (w021680 c x (w698790 P 𝓛 D T j f))
    (fun i => w594580 hP (by omega) j f i) hden
  rw [w840545] at key
  calc z.β (some j) f * u ^ κ.v798554 D W * v ^ P.G j
      = E * (w021680 c x (w698790 P 𝓛 D T j f) * ∏ i, w021680 c x (w252402 P 𝓛 i) ^
          (v495401 g - w050994 P D W j f i)) * (w021680 c x (w405995 (P.shape f).real) ^
          (P.shape f).v798554 D W * w021680 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, w515368, w441624, v022325, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = w021680 c x (w698790 P 𝓛 D T j f) := key
    _ = _ := by simp [z, w515368, w698790, map_prod, map_pow]

end w439130.w078010

end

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
    (w951798 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1
        (w940077.2.2 i) _
  have hd : ∀ i (k : Fin r), v992012 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (w951798 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have w557112 := (w951798 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r)
      (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k)
        (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at w557112
  exact (w951798 ((𝓛.γ ⊕ Fin s) ⊕ Fin r)
      (𝓛.γ ⊕ w033810 s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 w557112 _

private theorem w982050 [Fintype φ] {D W T θ e t g : ℕ}
    (w181343 : w359020 D W T θ e t g P 𝓛)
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
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
        Nat.mul_le_mul le_rfl (by nlinarith)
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
  have w728137 : ∏ i', w021680 c x (w252402 P 𝓛 i') ^ v565515 i 1 i' =
      w021680 c x (w252402 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [v565515]
    · intro b _ hb; simp [v565515, hb]
    · simp
  rw [w728137] at h
  refine ⟨E * w021680 c x (v022325 P 𝓛 g (v565515 i 1) 1), ?_,
    v022325 P 𝓛 g (v565515 i 1) 1, (w762077 _ 1
        (w586498 (Nat.one_le_pow _ _ (by omega)) w002415)).1, rfl⟩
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

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

private lemma w525111 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    v992012 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma w824403 {σ : Type} (n : ℕ) : v992012 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma w806128 {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    v992012 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact w824403 n
  · exact w525111 hn _

private lemma w344780 (hF : w989151) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : w033810 s r φ → R) (E : R) (hE : w021680 c x (v796865 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : w021680 c x a = E * w021680 c x (v022325 P 𝓛 g 0 a) := by
  have w745764 : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [mul_comm]
    simpa [v796865, map_prod, map_pow] using hE
  have h := hF R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g) 0 E
    (w021680 c x a) (fun _ => Nat.zero_le _) w745764
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [v022325, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem w261514 : w625564 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr w023342 R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, v992012 ((g + 2) ^ 4) a → q (w021680 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, w344780 hF P 𝓛 g c x E hE a⟩
  have w536605 : ∀ j f i, q (E * w021680 c x (w811814 P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (w023342 j f i).1, rfl⟩
  have w348245 : ∀ j f i a, w811814 P 𝓛 g j f i = v022325 P 𝓛 g 0 a → q (w021680 c x a) :=
    fun j f i a h => ⟨_, (w023342 j f i).1, by rw [h]; exact w344780 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (w525111 hpos _), fun k => free _ (w525111 hpos _)⟩,
    fun a => ⟨free _ (w525111 hpos _), free _ (w806128 hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact w348245 0 f (.inl (.inl (.inl none))) _ rfl
  · exact w536605 0 f _
  · exact w536605 0 f _
  · exact w536605 _ f _
  · exact w348245 0 f (.inr none) _ rfl
  · exact w348245 (j.getD 0) f (.inr (some q')) _ rfl

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

namespace w820714

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem w642458 (hF : w989151) (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r)
    (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R)
    (hden : w021680 c x (v796865 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * w021680 c x (v022325 P 𝓛 g 0 a) = w021680 c x a := by
  have hE : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [v796865, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g) 0 E
    (w021680 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [v022325, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end w820714

open w820714 in
theorem w244931 : w820714 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, w308973.v493246, w515368, w811814, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (w642458 hF P 𝓛 c x E hden _).symm

end w439130.w078010

end

namespace w439130.w078010
open w545473

theorem w145390 : w653146 := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open w439130.V.w214750.v126221 (subst)

namespace w244392

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem w998682 (c : γ → F) (z : v295377 s r φ F) (l : Fin s ⊕ Fin r) :
    w021680 c (w452128 z) (v724479 (γ := γ) (φ := φ) l) = z.x l := by
  simp [w021680, v724479, w452128]

theorem w214718 (c : γ → F) (z : v295377 s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    w021680 c (w452128 z) (w697876 (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [w021680, w697876, w452128]

theorem w829749 (c : γ → F) (z : v295377 s r φ F) (a : Bool) :
    w021680 c (w452128 z) (w405995 (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [w021680, w405995, w452128]

theorem w428968 (c : γ → F) (z : v295377 s r φ F) :
    w021680 c (w452128 z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [w021680, size, w452128]

theorem w017114 (c : γ → F) (z : v295377 s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    w021680 c (w452128 z) (w907641 (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [w021680, w907641, w452128]

end w244392

open w244392 in
theorem w659812 : w244392 := by
  intro hF w513829 s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU w083319
  rw [v796865, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show w252402 P 𝓛 (.inl l) = v724479 l from rfl, w998682]
    exact hU.1 l
  · rw [show w252402 P 𝓛 (.inr (.inl a)) = w405995 a from rfl, w829749]
    exact (hU.2.1 a).1
  · rw [show w252402 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, w428968]
    exact (hU.2.1 true).2
  · rw [show w252402 P 𝓛 (.inr (.inr (.inr (.inl j)))) = w982110 P j from rfl,
      (hF s r φ 𝓛.γ F P c (w452128 z) z fun l k => (w214718 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show w252402 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      w907641 j f (i, i) from rfl, w017114]
    exact (hU.2.2 j).2 f i
  · rw [show w252402 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = w200581 𝓛 from rfl,
      ← w513829 s r φ F 𝓛 c (w452128 z)]
    simpa only [w998682] using w083319

end w439130.w078010

end
