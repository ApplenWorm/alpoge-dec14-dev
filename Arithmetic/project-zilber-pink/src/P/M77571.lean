module
public import P.M09459
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w842788.w645874
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492
open w439130.V.w564828 (w440787)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem w652960 {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.v739766 c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => w930919 c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    w930919 c t ϑ (Polynomial.derivative f) * w930919 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      w930919 c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [w156643.v739766, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem w206972 {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.w481404 c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := w652960 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := w652960 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / w930919 c t ϑ (𝒮.A l) - D' k / w930919 c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [w156643.w481404, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem w839541 {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

theorem w997271 (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < w440787 w q := by
  rcases w with _ | p
  · simpa [w440787] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [w440787, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

theorem w233267 (w : Option Nat.Primes) : w440787 w 0 = 0 := by
  rcases w with _ | p <;> simp [w440787]

theorem w026216 (𝓛 : v963597 σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (w552858 : 𝓛.w588642 x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : w156643 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (w721131 : 𝒮.v724479 c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.w481404 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (w477261 : 𝒮.v862333 c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.w679957 ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.v015178 c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', w440787 w (𝒮.v015178 c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          w440787 w (𝒮.v015178 c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.w481404 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          w440787 w (m₀ * 𝒮.w481404 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.v645707 x A (fun b l => x l * 𝒮.w481404 c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => w206972 𝒮 c t ϑ l
  have hx := w552858.ne_zero
  have w748681 : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, w839541] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.w481404 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.w481404 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, w839541, w748681, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have w346771 : ∀ I, 𝒮.v015178 c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [w156643.v015178]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.v015178 c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have w313712 : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, w552858.w108307]
    rw [w346771, w313712, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  refine ⟨fun b i => ?_, fun w011396 => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [w721131] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [w439130.V.w021680, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', w315725⟩ := w477261 fun i => w011396 i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := w315725 i
    rw [hL, w839541, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, w839541, w748681, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, -, w651298⟩ := Finset.exists_max_image Finset.univ (fun I => w440787 w (𝒮.v015178 c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.v015178 c t ϑ I ≠ 0 := by
      intro w579418
      have h := w651298 _ (Finset.mem_univ (fun i => .inl (𝓛.e i)))
      simp only [w579418, w233267] at h
      exact absurd h (not_le.2 (w997271 w hI₀))
    refine ⟨I, fun w557112 => hI (by rw [w346771, w557112, mul_zero]), fun b y w579418 l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => w651298 I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := w579418 j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)

end w439130.v262029.w988133.v645707.w842788.w645874
