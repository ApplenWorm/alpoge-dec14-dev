import P.M71681

noncomputable section

namespace w439130.w611278.w732448

open Function

namespace w469082

variable {K : Type} [Field K]

theorem w916673 (V : ValuationSubring K) (R : Subring K) (hR : R ≤ V.toSubring)
    {y : K} (hy : IsIntegral R y) : y ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  have h : IsIntegral V.toSubring y := by
    simpa using IsIntegral.map_of_comp_eq (Subring.inclusion hR) (RingHom.id K) (by ext; rfl) hy
  obtain ⟨z, hz⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  rw [← hz]
  exact z.2

theorem w617278 (k : Type) [Field k] [Algebra k K] {y : K}
    (hy : IsIntegral (Subring.closure (Set.range (algebraMap k K))) y) : IsAlgebraic k y := by
  obtain ⟨p, hp, he⟩ := hy
  have hsub : Subring.closure (Set.range (algebraMap k K)) ≤ (algebraMap k K).range :=
    Subring.closure_le.mpr fun x hx => hx
  have hl : p.map (Subring.closure (Set.range (algebraMap k K))).subtype ∈
      Polynomial.lifts (algebraMap k K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hsub (p.coeff n).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hp.map _)
  refine (IsIntegral.isAlgebraic ⟨q, hqm, ?_⟩)
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact he

theorem w855179 (k : Type) [Field k] (V : ValuationSubring (v251379 k))
    (hk : Set.range (algebraMap k (v251379 k)) ⊆ V.toSubring) {u y : v251379 k} (hu : u ∈ V)
    (hy : y ∈ v942309 u) : y ∈ V := by
  have hR : (Algebra.adjoin k {u}).toSubring ≤ V.toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro x (hx | hx)
    · exact hk hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact hu
  have hy' : IsIntegral (Algebra.adjoin k {u}) y := hy
  exact w916673 V _ hR
    (IsIntegral.map_of_comp_eq (RingHom.id _) (RingHom.id _) (by ext; rfl) hy')

end w469082

theorem w469082 : v745445 := by
  intro k _ y h1 h2
  apply w469082.w617278 k
  have hmem : y ∈ (⨅ V : {V : ValuationSubring (v251379 k) //
      Set.range (algebraMap k (v251379 k)) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    intro V
    rcases V.1.mem_or_inv_mem (v910903 k) with h | h
    · exact w469082.w855179 k V.1 V.2 h h1
    · exact w469082.w855179 k V.1 V.2 h h2
  rw [iInf_valuationSubring_superset] at hmem
  exact hmem

end w439130.w611278.w732448
