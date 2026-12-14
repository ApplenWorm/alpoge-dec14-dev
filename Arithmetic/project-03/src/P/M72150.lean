module
public import P.M25857
public import P.M23537
public import P.M73552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

private theorem w672150 {g d : ℕ} {X : w194980 g d} {l : HeightOneSpectrum (𝓞 X.F)}
    (r : w652785 X.K X.v911682 X.L l) {p : X.F[X]} {q : r.reduction.w946951[X]}
    (hpq : q.map (algebraMap _ X.v911682) = p.map (algebraMap X.F X.v911682)) (i : ℕ) :
    algebraMap X.F X.L (p.coeff i) ∈ r.reduction.W := by
  have h := congrArg (fun t => t.coeff i) hpq
  simp only [coeff_map] at h
  rw [IsScalarTower.algebraMap_apply X.F X.v911682 X.L, ← h]
  exact ValuationSubring.mem_comap.1 (q.coeff i).2

private theorem w334631 {g d : ℕ} {X : w194980 g d} {W : ValuationSubring X.L} {x : X.K}
    (hx : algebraMap X.K X.L x ∈ W) {p : X.F[X]} (hp : ∀ i, algebraMap X.F X.L (p.coeff i) ∈ W) :
    algebraMap X.K X.L (aeval x p) ∈ W := by
  rw [aeval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (hp i) (pow_mem hx _)

private theorem w275216 {L : Type} [Field L] (W : ValuationSubring L) {a b : L} (ha : a ∈ W)
    (hb : W.valuation b = 1) : a / b ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rw [map_div₀, hb, div_one]
  exact ha

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e}
  {f : w962455 s.σ.g → X.K} {b : w201712 s X.F} {P : w001041 X.F} {J : ℝ} (he : X.v162710 J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem w169129.v815630 {N : X.F[X][Y]} {u : X.K} (h : C.w169129 (C.pair l).1 N u)
    (hu : algebraMap X.K X.L u ∈ (X.place l hl).reduction.W) : ∀ z ∈ w344380 N, FinitePlace.mk l z ≤ 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [w564607]
  by_cases hN : N = 0
  · simp [hN]
  have hg := C.w228863 he hl
  have w795580 : N.natDegree < (C.v761929 (.inl (C.pair l).1)).v838020 := by
    rw [C.w658001, w119141.w044206, Sum.elim_inl, mul_one]
    exact (natDegree_lt_iff_degree_lt hN).2 h.degree_lt
  have hmem : aevalAeval (C.v761929 (.inl (C.pair l).1)).T (C.w225255 (C.pair l).1) N ∈
      (X.place l hl).reduction.W.comap (algebraMap X.K X.L) := by
    change algebraMap X.K X.L (aevalAeval (C.w940468 (C.pair l).1) (C.w225255 (C.pair l).1) N) ∈
      (X.place l hl).reduction.W
    rw [h.eq]
    exact hu
  exact hg.w150617 N w795580 hmem j i

theorem w542772.v815630 (h : C.w542772 (C.pair l).1 (C.pair l).2 P) (hb : C.w200862 f b)
    (hf : ∀ i, f i ∈ X.v922057 l hl i.1.1) (hU : FinitePlace.mk l b.U ≤ 1) :
    ∀ z ∈ P.v135461 b (C.pair l).1 s.w441915, FinitePlace.mk l z ≤ 1 := by
  obtain ⟨e', G, G', w681963, hG, -, -⟩ := C.w253013 l hl
  have hr := C.w442916 he hl (C.pair l).1 w681963 hG
  have hp := C.w421145 he hl
  obtain ⟨m, n, hm, hmn, hmm, hnn⟩ := hp.coprime
  have key : ∀ z : X.F, algebraMap X.F X.L z ∈ (X.place l hl).reduction.W → FinitePlace.mk l z ≤ 1 :=
    fun z hz => (w564607 l z).2 (((X.place l hl).liesOver z).1 hz)
  have w690911 : algebraMap X.K X.L (C.v969489 (C.pair l).1) ∈ (X.place l hl).reduction.W :=
    (ValuationSubring.valuation_le_one_iff _ _).1 hr.w074771.le
  have hX : algebraMap X.K X.L (C.w940468 (C.pair l).1) ∈ (X.place l hl).reduction.W := hr.isPrimitive.mem
  have w685342 : (n ^ s.w441915).map (algebraMap _ X.v911682) = P.n.map (algebraMap X.F X.v911682) := by
    rw [h.n_eq, Polynomial.map_pow, Polynomial.map_pow, hnn]
  have w398132 : (m ^ s.w441915).map (algebraMap _ X.v911682) =
      (P.w474787 ^ s.w441915).map (algebraMap X.F X.v911682) := by
    rw [h.w709072, Polynomial.map_pow, Polynomial.map_pow, hmm]
  have hn := w672150 (X.place l hl) w685342
  have hpn := w672150 (X.place l hl) w398132
  have w502249 (j : Fin 3) : algebraMap X.K X.L (C.w975593 (C.pair l).1 (C.pair l).2 j * C.v969489 (C.pair l).1) ∈
      (X.place l hl).reduction.W := by
    rw [map_mul]
    exact mul_mem (hp.w237097 j) w690911
  intro z hz
  simp only [w001041.v135461, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
  · exact hU
  · obtain ⟨⟨i, j⟩, rfl⟩ := hz
    rw [hb.w399135]
    exact key _ (hr.coeff_mem j i)
  · exact h.num.v815630 he hl (w502249 1) z hz
  · exact h.den.v815630 he hl (w502249 0) z hz
  · refine h.polar.v815630 he hl ?_ z hz
    rw [map_div₀]
    refine w275216 _ (w334631 hX hn) ?_
    rw [map_pow, map_pow, hr.w074771, one_pow]
  · refine h.wronskian.v815630 he hl ?_ z hz
    rw [map_div₀]
    refine w275216 _ ?_ ?_
    · rw [map_mul, map_mul]
      exact mul_mem (w334631 hX hn) (w334631 hX hpn)
    · rw [w278009 C _ _ h.num h.den]
      simp only [map_mul, map_pow]
      rw [hr.w074771, hp.w575264, hp.w747199]
      simp
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hn i)
  · obtain ⟨i, rfl⟩ := hz
    have hd : (m ^ s.w441915).map (algebraMap _ X.v911682) ∣
        1 - P.a.map (algebraMap X.F X.v911682) * (n ^ s.w441915).map (algebraMap _ X.v911682) := by
      rw [w398132, w685342]
      simpa [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd (algebraMap X.F X.v911682) h.w096180
    have w795580 : (P.a.map (algebraMap X.F X.v911682)).degree < ((m ^ s.w441915).map (algebraMap _ X.v911682)).degree := by
      rw [w398132, degree_map, degree_map]
      exact h.degree_lt
    obtain ⟨c, hc⟩ := w622166 (algebraMap _ X.v911682) (hm.pow _) hmn.pow w795580 hd i
    rw [coeff_map] at hc
    apply key
    rw [IsScalarTower.algebraMap_apply X.F X.v911682 X.L, ← hc]
    exact ValuationSubring.mem_comap.1 c.2
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hpn i)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hz
    rw [hb.w399135]
    have w418967 := C.w612811 (C.pair l).1 (b.w136368 (C.pair l).1 (s.basis i))
    refine key _ ((hr.w325691.w947599 X.transcendental (X.place l hl).isPrimitive
      hr.isPrimitive (y := C.v969489 (C.pair l).1 ^ (i.1.1 * s.σ.w095456)) ?_ (hf i).1 w418967.degree_lt ?_).1 (hf i) k j)
    · rw [map_pow, map_pow, hr.w074771, one_pow]
    · rw [w418967.eq, hb.w136368]

end w433795

end w439130.w250134
