module
public import P.M35996
public import P.M31305
public import P.M40388
public import P.M68225

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open MvPolynomial w439130.V.v801307 w439130.V.v801307.w739217
open v074912.w466299 (w996726 w248387 w586498)
open w798481.w134627 (w903527 w480969)

namespace w454415

abbrev w803328 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (w803328 σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (w803328 σ κ) := Fintype.ofFinite _

theorem w386268 (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (w803328 σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : w803328 σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem w522420 {τ : Type} (s : τ →₀ ℕ) : v992012 s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem w721313 {τ : Type} (i : τ) : v992012 1 (X i : MvPolynomial τ ℤ) := by
  have h := w522420 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem w815197 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact w996726 hP (w480969 hQ)

theorem w595856 {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : v992012 g den)
    (hnum : ∀ l, v992012 g (num l)) (ha : a ≤ g) (hE : E ≤ g) (w295639 : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : v992012 (2 * g + 4) (w824710 den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [w824710]
    exact w586498 (by omega) (w815197 (w248387 (w903527 _ hden) (w721313 _))
      (w586498 (by omega) (w903527 _ (hnum l))))
  · cases b
    · simp only [w824710]
      exact w586498 (by omega) (w815197 (w586498 (by omega : 1 ≤ 1 + g) (w721313 _))
        (w248387 (w721313 _) (w903527 _ hden)))
    · simp only [w824710]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := w522420 ((Finsupp.single (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ v409706 α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact w586498 (by omega) (w815197 (w586498 (by omega : 1 ≤ 2 * g + 3) (w721313 _))
        (w586498 (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [w824710]
    have h1 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ v409706 α β μ))
      (w903527 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (w522420 (mon i)))
    have h2 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ v409706 α β μ))
      (w721313 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ v409706 α β μ))
    have h3 := w996726 (w586498 (by have := w295639 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (w586498 (by omega : 1 + 1 ≤ g + 1) h2)
    exact w586498 (by omega) (w815197 (w586498 (by omega : 1 ≤ g + 1 + 1) (w721313 _)) h3)

section w057328
variable {G : ℕ → ℕ} {b i j x y : ℕ}

theorem w113933 (h : w767388 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.v707039 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem w029396 (h : w767388 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.v904578 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem w728256 (h : w767388 G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.v049081 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem w140403 (h : w767388 G) (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := h.v073861 hx

end w057328

theorem w820749 (A W r : ℝ) (d B Q : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j)
    (hB : A ≤ r / 4 * B) (hQ : W * d ≤ r / 4 * ((Q : ℝ) - 1)) (j : ℕ) :
    A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j := by
  simp only [hΓ]
  have w969259 : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have w663595 : (0 : ℝ) ≤ B := by positivity
  have hX : 0 ≤ (B : ℝ) * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        have := mul_le_mul_of_nonneg_right hQ hX
        linarith
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, w969259]
        ring

theorem w036831 (B Q d : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j) (hQ : 1 ≤ Q) :
    ∑ j ∈ Finset.range d, Γ j ≤ d * (B * Q ^ d) := by
  calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ j ∈ Finset.range d, B * Q ^ d :=
        Finset.sum_le_sum fun j hj => by
          rw [hΓ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (Finset.mem_range.mp hj).le)
    _ = d * (B * Q ^ d) := by simp

theorem w532774 {c x y : ℝ} (hx : 1 ≤ c * x) (hy : 1 ≤ c * y) : 1 ≤ c * min x y := by
  rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

theorem w258843 {b g C E d N G : ℕ} {r ρ' : ℝ} (f1 : 1 ≤ b) (f2 : g * (4 * (C + 1)) ≤ b)
    (w207706 : 8 * E * d ^ 2 + 1 ≤ b) (w816711 : G * (N + 1) ≤ b) (hr : 1 ≤ g * r) (hr0 : 0 < r) (w694965 : 1 ≤ G * ρ')
    (w953708 : 0 < ρ') :
    1 ≤ (b : ℝ) * min (min 1 (r / (4 * (C + 1)))) (min (1 / (8 * E * d ^ 2 + 1)) (ρ' / (N + 1))) := by
  refine w532774 (w532774 ?_ ?_) (w532774 ?_ ?_)
  · have : (1 : ℝ) ≤ b := by exact_mod_cast f1
    linarith
  · have h2 : (g : ℝ) * (4 * (C + 1)) ≤ b := by exact_mod_cast f2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hr0.le
    have h4 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 4 * (C + 1))
    linarith
  · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast w207706
  · have h2 : (G : ℝ) * (N + 1) ≤ b := by exact_mod_cast w816711
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h2 w953708.le
    have w911673 := mul_le_mul_of_nonneg_left w694965 (by positivity : (0 : ℝ) ≤ N + 1)
    linarith

end w454415

end w439130.V.w618655.v477383
