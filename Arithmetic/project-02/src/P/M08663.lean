import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem v368323 {α γ : Type} (C : α → Prop) (D : γ → Prop) (g : α → γ) (φ : α → ℤ) (h : {x | φ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x ∧ D (g x)), φ x = ∑ᶠ (c) (_ : D c), ∑ᶠ (x) (_ : C x ∧ g x = c), φ x := by
  rw [w171112 _ _ h.toFinset fun x _ hx => h.mem_toFinset.2 hx,
    w171112 D _ (h.toFinset.image g) fun c _ hc => by_contra fun hh => hc (by
      rw [w171112 _ _ ∅ fun x h1 h2 => absurd (Finset.mem_image.2 ⟨x, h.mem_toFinset.2 h2, h1.2⟩) hh]
      simp),
    ← Finset.sum_fiberwise_of_maps_to (t := (h.toFinset.image g).filter D) (g := g) fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_image_of_mem g hx.1, hx.2.2⟩]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [w171112 _ _ h.toFinset fun x _ hx => h.mem_toFinset.2 hx]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter] at hc ⊢
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2 ▸ hc.2⟩, h.2.2⟩⟩

private theorem v754757 {ι : Type} [Fintype ι] {α : ι → Type} (C : (Σ i, α i) → Prop) (φ : (Σ i, α i) → ℤ)
    (h : ∀ i, {x | φ ⟨i, x⟩ ≠ 0}.Finite) :
    ∑ᶠ (β) (_ : C β), φ β = ∑ i, ∑ᶠ (x) (_ : C ⟨i, x⟩), φ ⟨i, x⟩ := by
  rw [w171112 _ _ (Finset.univ.sigma fun i => (h i).toFinset) fun x _ hx => by simpa using hx,
    Finset.sum_filter, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by
    rw [w171112 _ _ (h i).toFinset fun x _ hx => (h i).mem_toFinset.2 hx, Finset.sum_filter]

private theorem w990306 {k ι : Type} [Field k] (s : Finset ι) (P : ι → Polynomial k) (h : ∀ i, P i ≠ 0) (l : k) :
    (∏ i ∈ s, P i).rootMultiplicity l = ∑ i ∈ s, (P i).rootMultiplicity l := by
  induction s using Finset.induction_on with
  | empty => simpa using rootMultiplicity_C (1 : k) l
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      rootMultiplicity_mul (mul_ne_zero (h i) (Finset.prod_ne_zero_iff.2 fun i _ => h i)), ih]

theorem w172826 : w287384 := by
  intro hC hP hG hK hN hF hR L Ω F _ _ _ _ _ _ b S V hb hV f a l hf ha
  have k := hK L Ω F b S V hb hV
  have w794211 := hP L Ω b hb
  have g : ∀ i, w549286 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  obtain ⟨p, q, p', q', P, Q, hp, hq, q0, n1, e, w570428⟩ := hN L Ω F b S V hb hV f a hf fun i => (ha i).le
  have a0 : a ≠ 0 := fun h => by simpa [h] using ha S.pos.some
  have w575353 := fun i => (hV.w978195 (ha i).le).1 (ha i)
  have w087246 : q ≠ 0 := fun h => q0 ((w794211.size _ _ hq).2.2 (by simp [(w794211.zero q).2 h]))
  have up := hF Ω F f a p q ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1 a0 w087246 n1
  have w807418 := fun i => hF L (S.K i) _ _ _ _ ((k.w290733 i f).1 (g i)).2 (w575353 i) (w570428 i).1 (w570428 i).2
  have e0 : q' * ∏ i, P i ≠ 0 := mul_ne_zero q0 (Finset.prod_ne_zero_iff.2 fun i _ => (w807418 i).1)
  have e1 := congrArg (fun u => (rootMultiplicity l u : ℤ)) e
  simp only [rootMultiplicity_mul e0, rootMultiplicity_mul (e ▸ e0), w990306 _ _ fun i => (w807418 i).1,
    w990306 _ _ fun i => (w570428 i).1, Nat.cast_add, Nat.cast_sum] at e1
  have fin : ∀ u : Polynomial Ω, u ≠ 0 → {c | b (c - algebraMap L Ω l) < 1 ∧ (u.rootMultiplicity c : ℤ) ≠ 0}.Finite :=
    fun u hu => (finite_setOf_isRoot hu).subset fun c h => by_contra fun hh =>
      h.2 (by simp [rootMultiplicity_eq_zero hh])
  rw [v368323 _ (fun c => b (c - algebraMap L Ω l) < 1) _ _ (hC.w907986 Ω F a a0),
    v754757 _ (fun β : S.w931005 => β.2.v121985 (V.red β.1 a)) fun i => hC.w907986 L (S.K i) _ (w575353 i)]
  simp only [up.2, w815563.w799124, w815563.ev, fun i => (w807418 i).2, Finset.sum_sub_distrib]
  have h1 := w136495 (fun c => b (c - algebraMap L Ω l) < 1)
    (φ := fun c => (p.rootMultiplicity c : ℤ) - q.rootMultiplicity c)
    (((fin p up.1).union (fin q w087246)).subset fun c h => by
      by_contra hh
      simp only [Set.mem_union, Set.mem_setOf_eq, h.1, true_and, not_or, not_not] at hh
      exact h.2 (by rw [hh.1, hh.2, sub_self])) (fin q w087246)
  simp only [sub_add_cancel] at h1
  rw [hR L Ω b hb p p' l hp (left_ne_zero_of_mul (e ▸ e0)), hR L Ω b hb q q' l hq q0] at h1
  omega

end w439130.w902588.w984841
