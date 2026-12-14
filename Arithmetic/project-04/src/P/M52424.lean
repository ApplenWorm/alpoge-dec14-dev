import Mathlib

set_option autoImplicit false
namespace w056723.w583571
open MvPolynomial
variable {O O' k σ : Type} [CommRing O] [CommRing O'] [Field k] (m : MonomialOrder.{0, 0} σ)

theorem w445574 {π : O →+* O'} {φ : O →+* k} (h : ∀ a, π a = 0 → φ a = 0) {p : MvPolynomial σ O} (c : φ (p.coeff (m.degree (map π p))) ≠ 0) :
    map φ p ≠ 0 ∧ m.degree (map φ p) = m.degree (map π p) := by
  rw [← coeff_map] at c
  exact ⟨ne_zero_iff.2 ⟨_, c⟩, m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun d q => m.le_degree (mem_support_iff.2 fun z =>
    mem_support_iff.1 q (by rw [coeff_map] at z ⊢; exact h _ z))) (m.le_degree (mem_support_iff.2 c)))⟩

theorem w267064 [IsNoetherianRing O] [Finite σ] (J : Ideal (MvPolynomial σ O)) (I : Ideal O) : ∃ G : Set (MvPolynomial σ O), G.Finite ∧
    ∀ φ : O →+* k, I ≤ RingHom.ker φ → ∀ p ∈ J, map φ p ≠ 0 → ∃ g ∈ G, g ∈ J ∧ map φ g ≠ 0 ∧ m.degree (map φ g) ≤ m.degree (map φ p) := by
  induction I using WellFoundedGT.induction with
  | ind I ih =>
  obtain ⟨π, hπ⟩ : ∃ π : O →+* O ⧸ I, ∀ a, π a = 0 ↔ a ∈ I := ⟨Ideal.Quotient.mk I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  obtain ⟨P, hP⟩ : ∃ P : (σ →₀ ℕ) → Prop, ∀ d, P d ↔ ∃ p ∈ J, map π p ≠ 0 ∧ m.degree (map π p) = d := ⟨_, fun _ => Iff.rfl⟩
  have : Finite {d | Minimal P d} := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain P)
  choose g g1 g2 w731638 using fun d : {d | Minimal P d} => (hP d).1 d.2.1
  choose G w979360 G2 using fun d : {d | Minimal P d} => ih (I ⊔ Ideal.span {(g d).coeff d}) (left_lt_sup.2 fun l =>
    mem_support_iff.1 (m.degree_mem_support (g2 d)) (by rw [w731638, coeff_map, hπ]; exact l (Ideal.mem_span_singleton_self _)))
  refine ⟨Set.range g ∪ ⋃ d, G d, (Set.finite_range g).union (Set.finite_iUnion w979360), fun φ l p q z => ?_⟩
  by_cases! c : ∃ d, φ ((g d).coeff d) = 0
  · obtain ⟨d, c⟩ := c
    obtain ⟨x, a, b⟩ := G2 d φ (sup_le l ((Ideal.span_singleton_le_iff_mem _).2 c)) p q z
    exact ⟨x, .inr (Set.mem_iUnion.2 ⟨d, a⟩), b⟩
  have h : ∀ a, π a = 0 → φ a = 0 := fun a e => l ((hπ a).1 e)
  have nz : ∀ {p : MvPolynomial σ O}, map φ p ≠ 0 → map π p ≠ 0 := fun n e => n (MvPolynomial.ext _ _ fun d => by
    rw [coeff_map]; exact h _ (by rw [← coeff_map, e]; rfl))
  suffices ∃ d : {d | Minimal P d}, d.1 ≤ m.degree (map φ p) by
    obtain ⟨d, e⟩ := this
    obtain ⟨a, b⟩ := w445574 m h (p := g d) (by rw [w731638]; exact c d)
    exact ⟨g d, .inl ⟨d, rfl⟩, g1 d, a, by rw [b, w731638]; exact e⟩
  induction e : m.toSyn (m.degree (map π p)) using WellFoundedLT.induction generalizing p with
  | ind s ih =>
  obtain ⟨d, d1, d2⟩ := exists_minimal_le_of_wellFoundedLT P _ ((hP _).2 ⟨p, q, nz z, rfl⟩)
  by_cases x : φ (p.coeff (m.degree (map π p))) = 0
  · obtain ⟨t, ht⟩ := exists_add_of_le d1
    rw [add_comm] at ht
    obtain ⟨p', hp⟩ : ∃ p', p' = C ((g ⟨d, d2⟩).coeff d) * p - monomial t (p.coeff (t + d)) * g ⟨d, d2⟩ := ⟨_, rfl⟩
    have c0 := C_ne_zero (σ := σ).2 (c ⟨d, d2⟩)
    have e1 : map φ p' = C (φ ((g ⟨d, d2⟩).coeff d)) * map φ p := by simp [hp, ← ht, x]
    have z' : map φ p' ≠ 0 := e1 ▸ mul_ne_zero c0 z
    have := ih _ (lt_of_le_of_ne ?_ fun y => ?_) p' (hp ▸ J.sub_mem (J.mul_mem_left _ q) (J.mul_mem_left _ (g1 _))) z' rfl
    · rwa [e1, m.degree_mul c0 z, m.degree_C, zero_add] at this
    · rw [hp, map_sub, map_mul, map_mul, map_C, map_monomial, ← e]
      refine m.degree_sub_le.trans (sup_le (m.degree_mul_le.trans (by rw [m.degree_C, zero_add])) (m.degree_mul_le.trans ?_))
      rw [w731638, ht, map_add m.toSyn, map_add m.toSyn]
      exact add_le_add_left (m.degree_monomial_le _) _
    · refine mem_support_iff.1 (m.degree_mem_support (nz z')) ?_
      rw [m.toSyn.injective (y.trans e.symm), ht, coeff_map, hp, coeff_sub, coeff_C_mul, coeff_monomial_mul, mul_comm, sub_self, map_zero]
  · exact ⟨⟨d, d2⟩, (w445574 m h x).2 ▸ d1⟩

end w056723.w583571
