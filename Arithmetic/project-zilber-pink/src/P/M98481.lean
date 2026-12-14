import P.M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w581521.v783488
open w810138.w468798 w228282.w468798

private lemma w756535 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) :
    Continuous fun p : (d → ℂ) × ℂ => w634623 P p.1 p.2 := by
  have h : (fun p : (d → ℂ) × ℂ => w634623 P p.1 p.2) = fun p =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval p.1 (P.coeff i) * p.2 ^ i := by
    funext p
    unfold w634623
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp [Polynomial.coeff_map]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma w390132 {g : w207321} {m e : Type} [Fintype m] [Fintype e] (U : w369767 g m)
    {q : v996760 g e} (hq : q.1 ∈ U.Ω) (j : m ⊕ e) :
    ContinuousAt (fun q' : v996760 g e => Sum.elim (U.x q'.1) q'.2 j) q := by
  cases j with
  | inl i => exact (continuous_apply i).continuousAt.comp ((U.w464246 _ hq).continuousAt.comp continuousAt_fst)
  | inr k => exact (continuous_apply k).continuousAt.comp continuousAt_snd

private lemma w496446 {g : w207321} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
    (hA : w950737) (U : w369767 g m) (Q : w273579 d (m ⊕ e)) (w579066 : d → ℂ)
    (hw0 : MvPolynomial.eval w579066 Q.h ≠ 0) (q : v996760 g e) (hq : q.1 ∈ U.Ω) :
    ∃ N ∈ 𝓝 w579066, ∃ O : Set (v996760 g e), IsOpen O ∧ q ∈ O ∧ ∃ σ : (d → ℂ) → v996760 g e,
      AnalyticOnNhd ℂ σ N ∧ ∀ w ∈ N, (σ w).1 ∈ U.Ω ∧ ∀ q' ∈ O, w897359 U Q w q' → q' = σ w := by
  by_cases hs : w897359 U Q w579066 q
  · obtain ⟨σ, hσ, w732630, hloc⟩ := hA g m d e U Q w579066 q hs
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hloc
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hloc
    obtain ⟨O, hO, hOo, w966650⟩ := _root_.eventually_nhds_iff.1 hpb
    have w976298 : ∀ᶠ w in 𝓝 w579066, (σ w).1 ∈ U.Ω := by
      have hc : ContinuousAt (fun w => (σ w).1) w579066 := continuousAt_fst.comp hσ.continuousAt
      exact hc.preimage_mem_nhds (by rw [w732630]; exact U.isOpen.mem_nhds hq)
    exact ⟨{w | pa w ∧ AnalyticAt ℂ σ w ∧ (σ w).1 ∈ U.Ω}, hpa.and (hσ.eventually_analyticAt.and w976298),
      O, hOo, w966650, σ, fun w hw => hw.2.1,
      fun w hw => ⟨hw.2.2, fun q' hq' w050337 => hp hw.1 (hO q' hq') w050337⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j, w634623 (Q.P j) w579066 (Sum.elim (U.x q.1) q.2 j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hs ⟨hw0, hq, h⟩
    have w734129 : ContinuousAt (fun p : (d → ℂ) × v996760 g e => Sum.elim (U.x p.2.1) p.2.2 j) (w579066, q) :=
      ContinuousAt.comp (g := fun q' : v996760 g e => Sum.elim (U.x q'.1) q'.2 j) (f := Prod.snd)
        (w390132 U hq j) continuousAt_snd
    have hc : ContinuousAt
        (fun p : (d → ℂ) × v996760 g e => w634623 (Q.P j) p.1 (Sum.elim (U.x p.2.1) p.2.2 j)) (w579066, q) :=
      (w756535 (Q.P j)).continuousAt.comp (f := fun p : (d → ℂ) × v996760 g e =>
        (p.1, Sum.elim (U.x p.2.1) p.2.2 j))
        (continuousAt_fst.prodMk w734129)
    have w713276 := hc.eventually_ne hj
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at w713276
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := w713276
    obtain ⟨O, hO, hOo, w966650⟩ := _root_.eventually_nhds_iff.1 hpb
    exact ⟨{w | pa w}, hpa, O, hOo, w966650, fun _ => q, fun _ _ => analyticAt_const,
      fun w hw => ⟨hq, fun q' hq' w050337 => (hp hw (hO q' hq') (w050337.2.2 j)).elim⟩⟩

theorem w658603 : w016923 := by
  intro hA hB g m d e _ _ _ U Q w579066 hw0
  obtain ⟨K, hK, w099806, w000881⟩ := hB g m d e U Q w579066 hw0
  choose N hN O hO w966650 σ hσ w344819 using
    fun q : K => w496446 hA U Q w579066 hw0 q.1 (w099806 q.1 q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => O i) (fun i => hO i)
    (fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, w966650 ⟨q, hq⟩⟩)
  have w264725 : ∀ᶠ w in 𝓝 w579066, MvPolynomial.eval w Q.h ≠ 0 ∧
      (∀ q, w897359 U Q w q → ∃ γ ∈ U.Γ, w468274 γ q ∈ K) ∧ ∀ i ∈ t, w ∈ N i :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hw0).and
      (w000881.and ((Filter.eventually_all_finset t).2 fun i _ => hN i))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 w264725
  refine ⟨r, hr, (fun i : K => (σ i, O i)) '' (t : Set K), t.finite_toSet.image _,
    fun w hw => (hball w hw).1, ?_, ?_⟩
  · rintro b ⟨i, hi, rfl⟩
    have hsub : ball w579066 r ⊆ N i := fun w hw => (hball w hw).2.2 i hi
    exact ⟨(hσ i).mono hsub, hO i, fun w hw => w344819 i w (hsub hw)⟩
  · intro w hw q hq
    obtain ⟨γ, hγ, w029894⟩ := (hball w hw).2.1 q hq
    obtain ⟨i, hi, w171713⟩ := Set.mem_iUnion₂.1 (ht w029894)
    exact ⟨γ, hγ, (σ i, O i), ⟨i, hi, rfl⟩, w171713⟩

end w581521.v783488
