import Mathlib
set_option autoImplicit false

namespace w249175.w612562
open MvPolynomial
variable {k J V D : Type} [Field k] [Fintype J]

theorem v333374 {K : Type} [CommRing K] (n : ℕ) (β : J → ℕ) (h : ∑ j, β j = n) : ∃ w : Fin n → J, ∀ x : J → K, ∏ j, x j ^ β j = ∏ s, x (w s) := by
  obtain ⟨e⟩ : Nonempty (Fin n ≃ Σ j, Fin (β j)) := Fintype.card_eq.1 (by simp [h])
  refine ⟨fun s => (e s).1, fun x => ?_⟩
  rw [e.prod_comp fun t => x t.1, Fintype.prod_sigma]
  simp

theorem v923275 {K : Type} [CommRing K] {P : MvPolynomial (J ⊕ J) K} (h : P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) (2, 2)) :
    ∃ M : (Fin 2 → J) × (Fin 2 → J) → K, ∀ x y, eval (Sum.elim x y) P = ∑ w, M w * ((∏ s, x (w.1 s)) * ∏ s, y (w.2 s)) := by
  classical
  have a : ∀ α : P.support, ∃ w : (Fin 2 → J) × (Fin 2 → J), ∀ x y : J → K, ∏ v, Sum.elim x y v ^ α.1 v = (∏ s, x (w.1 s)) * ∏ s, y (w.2 s) := fun α => by
    have e := h (mem_support_iff.1 α.2)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun i c => c • (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : J ⊕ J → ℕ × ℕ) i) fun _ => zero_smul _ _, Fintype.sum_sum_type] at e
    obtain ⟨w, hw⟩ := v333374 (K := K) 2 (fun j => α.1 (.inl j)) (by simpa [Prod.fst_sum] using congrArg Prod.fst e)
    obtain ⟨w', hw'⟩ := v333374 (K := K) 2 (fun j => α.1 (.inr j)) (by simpa [Prod.snd_sum] using congrArg Prod.snd e)
    exact ⟨(w, w'), fun x y => by rw [Fintype.prod_sum_type, ← hw, ← hw']; rfl⟩
  choose w hw using a
  refine ⟨fun u => ∑ α, if w α = u then P.coeff α.1 else 0, fun x y => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, eval_eq', ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun α _ => by rw [hw]; simp

variable [AddCommGroup V] [AddCommGroup D] [TopologicalSpace V]
theorem v537254 (e : k →+* ℂ) (re : D →+ V) (w807418 : DenseRange re) {X : V → J → ℂ} (w130284 : Continuous X) (ne : ∀ v, X v ≠ 0) {ξ : D → J → k} {c : ℂ} (hX : ∀ a i, X (re a) i = c * e (ξ a i))
    (law : ∀ i i', ∃ M : (Fin 2 → J) × (Fin 2 → J) → ℂ, ∀ a b, ∑ w, M w * ((∏ s, X a (w.1 s)) * ∏ s, X b (w.2 s)) = X (a + b) i * X (a - b) i')
    (Λ : AddSubgroup V) (w443008 : ∀ v, ∀ l ∈ Λ, ∃ κ : ℂ, X (v + l) = κ • X v) :
    (∃ L : J × J → (Fin 2 → J) × (Fin 2 → J) → k, ∀ a b p, ∑ w, L p w * ((∏ s, ξ a (w.1 s)) * ∏ s, ξ b (w.2 s)) = ξ (a + b) p.1 * ξ (a - b) p.2) ∧
    ∃ (T : AddSubgroup (V ⧸ Λ)) (x : T → J → k) (τ : D →+ T), (∀ a, (τ a).1 = re a) ∧ (∀ (t : T) (v : V), t.1 = v → ∃ c : ℂ, X v = c • (e ∘ x t)) ∧
      ∀ (v : V) (c : ℂ) η, X v = c • (e ∘ η) → (v : V ⧸ Λ) ∈ T := by
  let _ := e.toAlgebra
  obtain ⟨r, hr⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  have r1 : ∀ q, r (e q) = q := fun q => LinearMap.congr_fun hr q
  have r2 : ∀ z q, r (z * e q) = r z * q := fun z q => by rw [mul_comm, mul_comm (r z)]; exact r.map_smul q z
  have c0 : c ≠ 0 := fun z => ne (re 0) (_root_.funext fun i => by rw [hX, z, zero_mul]; rfl)
  choose M hM using law
  have sc : ∀ {a b : V} {s t : ℂ} {η η' : J → k}, (∀ i, X a i = s * e (η i)) → (∀ i, X b i = t * e (η' i)) → ∀ w : (Fin 2 → J) × (Fin 2 → J),
      (∏ l, X a (w.1 l)) * ∏ l, X b (w.2 l) = (s * t) ^ 2 * e ((∏ l, η (w.1 l)) * ∏ l, η' (w.2 l)) := fun h h' w => by
    simp only [Fin.prod_univ_two, h, h', map_mul]; ring
  have e1 : ∀ a b i i', ∑ w, c ^ 2 * M i i' w * e ((∏ s, ξ a (w.1 s)) * ∏ s, ξ b (w.2 s)) = e (ξ (a + b) i * ξ (a - b) i') := fun a b i i' => by
    have h := hM i i' (re a) (re b)
    rw [← map_add, ← map_sub, hX, hX] at h
    refine mul_left_cancel₀ (pow_ne_zero 2 c0) (Eq.trans ?_ (h.trans (by rw [map_mul]; ring)))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [sc (hX a) (hX b)]; ring
  have e2 : ∀ a b i i', ∑ w, r (c ^ 2 * M i i' w) * ((∏ s, ξ a (w.1 s)) * ∏ s, ξ b (w.2 s)) = ξ (a + b) i * ξ (a - b) i' := fun a b i i' => by
    rw [← r1 (_ * _), ← e1, map_sum]
    exact Finset.sum_congr rfl fun w _ => (r2 _ _).symm
  have w694113 : ∀ i i' a b, ∑ w, e (r (c ^ 2 * M i i' w)) * ((∏ s, X a (w.1 s)) * ∏ s, X b (w.2 s)) = c ^ 2 * (X (a + b) i * X (a - b) i') := fun i i' a b => by
    rw [← hM]
    refine w807418.induction_on₂ (p := fun a b => ∑ w, e (r (c ^ 2 * M i i' w)) * ((∏ s, X a (w.1 s)) * ∏ s, X b (w.2 s)) =
      c ^ 2 * ∑ w, M i i' w * ((∏ s, X a (w.1 s)) * ∏ s, X b (w.2 s))) (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => ?_) a b
    have h := (congrArg e (e2 a b i i')).trans (e1 a b i i').symm
    rw [map_sum] at h
    simp only [sc (hX a) (hX b)]
    refine Eq.trans ?_ ((congrArg ((c * c) ^ 2 * ·) h).trans ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [map_mul e (r _)]; ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
  let S : AddSubgroup V := AddSubgroup.ofSub {v | ∃ (c : ℂ) (η : J → k), X v = c • (e ∘ η)} ⟨re 0, c, ξ 0, _root_.funext (hX 0)⟩ (by
    rintro a ⟨s, η, h⟩ b ⟨t, η', h'⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne (a + b))
    refine ⟨(c ^ 2 * X (a + b) i)⁻¹ * (s * t) ^ 2, fun i' => ∑ w, r (c ^ 2 * M i i' w) * ((∏ l, η (w.1 l)) * ∏ l, η' (w.2 l)), _root_.funext fun i' => ?_⟩
    rw [← sub_eq_add_neg, Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (pow_ne_zero 2 c0) hi), mul_assoc, ← w694113, Function.comp_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [sc (congrFun h) (congrFun h'), map_mul e (r _)]; ring)
  have ch : ∀ t : S.map (QuotientAddGroup.mk' Λ), ∃ η : J → k, ∀ v : V, t.1 = v → ∃ c : ℂ, X v = c • (e ∘ η) := by
    rintro ⟨_, v, ⟨s, η, h⟩, rfl⟩
    refine ⟨η, fun v' q => ?_⟩
    obtain ⟨κ, hκ⟩ := w443008 v _ (QuotientAddGroup.eq.1 q)
    rw [add_neg_cancel_left, h, smul_smul] at hκ
    exact ⟨_, hκ⟩
  choose x hx using ch
  exact ⟨⟨fun p w => r (c ^ 2 * M p.1 p.2 w), fun a b p => e2 a b p.1 p.2⟩, _, x,
    ((QuotientAddGroup.mk' Λ).comp re).codRestrict _ fun a => ⟨re a, ⟨c, ξ a, _root_.funext (hX a)⟩, rfl⟩, fun _ => rfl, hx, fun v c η h => ⟨v, ⟨c, η, h⟩, rfl⟩⟩

end w249175.w612562
