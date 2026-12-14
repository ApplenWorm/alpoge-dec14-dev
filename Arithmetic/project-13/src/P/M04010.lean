import P.M80674
import P.M06796
import P.M85575
import P.M12534

section

noncomputable section
namespace w439130.V.w618655.v477383
open MvPolynomial w439130.V.v801307 w439130.V.v801307.w739217
open v074912.w466299 (w996726 w248387 w586498)
open w798481.w134627 (w903527 w480969)

namespace w454415

abbrev w803328 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (w803328 σ κ) :=
    (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (w803328 σ κ) :=
    Fintype.ofFinite _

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

theorem w815197 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : v992012 g P)
    (hQ : v992012 g Q) :
    v992012 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact w996726 hP (w480969 hQ)

theorem w595856 {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ)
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
      have hm := w522420 ((Finsupp.single
          (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ v409706 α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact w586498 (by omega) (w815197
          (w586498 (by omega : 1 ≤ 2 * g + 3) (w721313 _))
        (w586498 (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [w824710]
    have h1 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ v409706 α β μ))
      (w903527 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (w522420 (mon i)))
    have h2 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ v409706 α β μ))
      (w721313 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ v409706 α β μ))
    have h3 := w996726 (w586498 (by have := w295639 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (w586498 (by omega : 1 + 1 ≤ g + 1) h2)
    exact w586498 (by omega) (w815197
        (w586498 (by omega : 1 ≤ g + 1 + 1) (w721313 _)) h3)

section w057328
variable {G : ℕ → ℕ} {b i j x y : ℕ}

end w057328

end w454415

end w439130.V.w618655.v477383
