import P.M87519
import P.M80723
import P.M57566
import P.M11410
import P.M67744
import P.M47928
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace w901613.w885523
open MvPolynomial hiding funext
open IntermediateField Matrix w955610
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
theorem w707637 : w028416 := fun k ι _ _ _ _ _ k₀ d e l F G hc hF w702372 hG ⟨g, G', w586492, h1, h2, h3⟩ => by
  refine hF.v467982 hc w586492 fun c ⟨a, b, lt, p⟩ i => hc.v509008 fun D hD => ?_
  have z : ∀ j, v811181 D (G' j) = 0 := fun j => MvPolynomial.ext _ _ fun α => (w395062 D _ α).trans (hD _ (h2 j α))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w702372.ne'
  have q : Function.IsPeriodicPt (v644959 F) n ((v644959 F)^[b] (g *ᵥ c)) := (Function.iterate_add_apply _ _ _ _).symm.trans p
  exact h1.w991505 D z c ((v930451.conj w586492 h3 c).1 ⟨n + b, b, lt, by
    rw [hG, ← Function.iterate_mul, ← Function.iterate_mul, mul_add, Function.iterate_add_apply, add_one_mul l b,
      Function.iterate_add_apply]
    exact (q.apply_iterate _).const_mul _⟩) i

section
variable {τ Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω} {v : τ → Ω}
theorem Lift.v467982 [Nontrivial ι] (l : Lift F x φ) (h : v838904 d F) (hc : w366016 k₀)
    (w573381 : ∀ r ∈ v343061 x, IsAlgebraic (adjoin k (Set.range v)) r) (H : ∀ D, w878349 k₀ D → ∃ E : w927134 Ω,
      (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ((∀ c, (w391106 (RingEquiv.ofBijective φ (l.v754893 h)) E - E)
        (algebraMap k Ω c) = 0) → ∀ i, (w391106 (RingEquiv.ofBijective φ (l.v754893 h)) E - E) (v i) = 0)) : w219229 k₀ d F := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine h.desc' hc fun D hD => ?_
  obtain ⟨E, e1, e2⟩ := H D hD
  have w694113 : ∀ c, (w391106 (RingEquiv.ofBijective φ (l.v754893 h)) E - E) (algebraMap k Ω c) = 0 := fun c => (w464336 _ _ _ _).2 (by
    rw [zero_add]
    show E (φ (algebraMap k Ω c)) = φ (E (algebraMap k Ω c))
    rw [φ.commutes, e1, φ.commutes])
  obtain ⟨u, u1, w780697⟩ := l.w333840 h D E e1 fun r hr => by
    have := (w464336 _ _ _ _).1 (v407508 _ w694113 (Set.forall_mem_range.2 (e2 w694113)) (w573381 r hr))
    rw [zero_add] at this
    exact this
  obtain ⟨η, h1, h2⟩ := h.v185148 _ (fun i => w814844 D (h.hom i)) u u1 w780697
  exact h.w574403 D η h1 h2
end

theorem w038325 : w854589 := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l w573381 hp => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine l.v467982 h hc w573381 fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun _ i => (w464336 _ _ _ _).2 ?_⟩
  rw [show E (v i) = 0 from e.2 (.inl i), add_zero, map_zero]
  exact e.2 (.inr i)

theorem w302044 : w938007 := fun k ι τ Ω _ _ _ _ _ _ _ _ _ k₀ d F x φ v hc h l w573381 hp hk ht ⟨s, s0, hs⟩ => by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_cases c : ∀ ξ : w927134 Ω, (∀ c, ξ (algebraMap k Ω c) = 0) → (∀ i, ∃ c : k, ξ (v i) = c • v i) → ∀ i, ξ (v i) = 0
  · refine .inl (l.v467982 h hc w573381 fun D hD => (hp.ext hD).imp fun E e => ⟨e.1, fun z => c _ z fun i => ?_⟩)
    obtain ⟨j, a, ha⟩ := hk i
    refine ⟨D a / a, (w464336 _ _ _ _).2 ?_⟩
    have a0 : D a / a * a = D a := div_mul_cancel_of_imp fun z => by rw [z, map_zero]
    rw [e.2 i, add_zero]
    show E (φ (v i)) = φ ((D a / a) • v i)
    have m : φ ((D a / a) • v i) = (D a / a) • φ (v i) := φ.toLinearMap.map_smul _ _
    rw [m, ha, smul_smul, a0, Algebra.smul_def, Algebra.smul_def, E.leibniz, e.2, e.1, smul_zero, zero_add,
      smul_eq_mul, mul_comm]
  push Not at c
  obtain ⟨ξ, x1, w838305, i₀, w862646⟩ := c
  obtain ⟨u, u1, w780697, w991243⟩ := w460442 ht s s0 hs ξ x1 w838305 i₀ w862646
  exact .inr ⟨u, u1, w780697, w991243 (RingEquiv.ofBijective φ (l.v754893 h)) (.refl k) φ.commutes hk, w991243⟩

end
end w901613.w885523
