import P.M35447
import P.M50120

noncomputable section

namespace w439130.w902588.w647378.w863352

open w439130.w902588 IntermediateField Module Cardinal

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [w030724 Ω F]

omit [Algebra ℂ Ω] in
theorem w499199 : ∃ x : F, Transcendental Ω x := by
  obtain ⟨x, hx, -⟩ := w030724.w059386 (k := Ω) (F := F)
  exact ⟨x, hx⟩

omit [Algebra ℂ Ω] in
theorem w606105 (i : Ω →+* Ω) (j : F ≃+* F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (i c)) : w856400 i j.toRingHom := by
  obtain ⟨x, hx⟩ := w499199 (Ω := Ω) (F := F)
  refine ⟨hj, ?_, ⟨j.symm x, by simpa using hx⟩⟩
  exact eq_top_iff.2 fun y _ => subset_adjoin _ _ ⟨j.symm y, by simp⟩

theorem w529953 {μ : Ω} (hμ : μ ∈ w265185 Ω F) (σ : Ω ≃ₐ[ℂ] Ω) (hσ : v113175 F (σ : Ω → Ω)) :
    σ μ = μ := by
  have := w030724.w026728 (k := Ω) (F := F)
  obtain ⟨j, hj⟩ := hσ
  exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingEquiv.refl F).toRingHom j.toRingHom
    (w606105 _ (RingEquiv.refl F) fun _ => rfl) (w606105 _ j hj)).symm

theorem v483019 (w099240 : w451606) (hS : w351413) :
    ∃ s : Finset Ω, w265185 Ω F ≤ adjoin ℂ (s : Set Ω) := by
  have := w030724.w026728 (k := Ω) (F := F)
  obtain ⟨s, hs⟩ := w099240 Ω F 0
  refine ⟨s, fun μ hμ => (hS ℂ Ω (w265185 Ω F) (adjoin ℂ (s : Set Ω))).2 inferInstance μ fun σ => ?_⟩
  obtain ⟨j, hj, -⟩ := hs σ.toRingEquiv fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
  exact w529953 hμ (σ.restrictScalars ℂ) ⟨j, hj⟩

omit [Algebra ℂ Ω] in
theorem w911203 (hL : w325526) : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx⟩ := w499199 (Ω := Ω) (F := F)
  obtain ⟨D, hD⟩ := hL.w348956 Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

omit [Algebra ℂ Ω] in
theorem w982468 (hL : w325526) (X : Frame Ω F) (hg : 2 ≤ w236986 Ω F) :
    FiniteDimensional Ω (X.R 2 0) ∧ finrank Ω (X.R 2 0) = 3 * w236986 Ω F - 3 := by
  have w795580 : ((2 : ℤ) • X.K + 0 : v211053 Ω F).v957260 = 2 * (2 * (w236986 Ω F : ℤ) - 2) := by
    rw [add_zero, v211053.w276862, hL.w350606 Ω F X]
  refine ⟨hL.w581873 Ω F _, ?_⟩
  have h := hL.w556807 Ω F ((2 : ℤ) • X.K + 0) (by rw [w795580]; omega)
  rw [w795580] at h
  change finrank Ω (w169090 Ω ((2 : ℤ) • X.K + 0)) = _
  omega

theorem w326537 (hD : w723644) {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) :
    ∃ d : Fin n → Derivation ℤ Ω Ω, (∀ i, w900565 (d i)) ∧
      ∀ i j, d i (μ j) = if j = i then 1 else 0 := by
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) hμ.to_subtype_range
  classical
  have key : ∀ i, ∃ d' : Derivation ℤ Ω Ω, w900565 d' ∧ ∀ j, d' (μ j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨d', ⟨h0, h1⟩, -⟩ := (hD ℂ Ω).1 t (↑) ht 0 fun b => if (b : Ω) = μ i then 1 else 0
    refine ⟨d', fun c => by simpa using h0 c, fun j => ?_⟩
    rw [show μ j = ((⟨μ j, hst ⟨j, rfl⟩⟩ : t) : Ω) from rfl, h1]
    simp [hμ.injective.eq_iff, eq_comm]
  choose d hd using key
  exact ⟨d, fun i => (hd i).1, fun i j => (hd i).2 j⟩

theorem v728609 (hL : w325526) (hP : v436139) (hD : w723644) (w975856 : w492574) (hg : 2 ≤ w236986 Ω F)
    {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) (hM : ∀ i, μ i ∈ w265185 Ω F) :
    n ≤ 3 * w236986 Ω F - 3 := by
  obtain ⟨X⟩ := w911203 (Ω := Ω) (F := F) hL
  obtain ⟨hfin, hrank⟩ := w982468 hL X hg
  obtain ⟨-, θ, -, hθ, -, -⟩ := hP Ω F X
  obtain ⟨d, w745081, w637352⟩ := w326537 hD μ hμ
  by_contra hn
  have hli : ¬ LinearIndependent Ω (fun i => θ (d i)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap, hrank, finrank_self] at this
    simp at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have w947021 : Flat F (∑ j, c j • d j) := (hθ _).1 (by simpa [map_sum, map_smul] using hc)
  have w008876 : w900565 (∑ j, c j • d j) := fun z => by
    simp [w745081 _ z]
  have := w975856 Ω F hg _ w008876 w947021 (μ i) (hM i)
  simp [w637352] at this
  exact hi this

theorem w781881 (hL : w325526) (hP : v436139) (hD : w723644) (w975856 : w492574) (hg : 2 ≤ w236986 Ω F) :
    Algebra.trdeg ℂ (w265185 Ω F) ≤ (3 * w236986 Ω F - 3 : ℕ) := by
  have : FaithfulSMul ℂ (w265185 Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (w265185 Ω F)
  rw [← hs.cardinalMk_eq_trdeg]
  by_contra h
  have h' : #(Fin (3 * w236986 Ω F - 3 + 1)) ≤ #s := by
    rw [mk_fin, Nat.cast_succ, ← succ_natCast]
    exact Order.succ_le_of_lt (not_le.1 h)
  obtain ⟨e⟩ := (le_def _ _).1 h'
  have hind := (hs.1.comp e e.injective).map' (f := (w265185 Ω F).val) Subtype.val_injective
  have := v728609 hL hP hD w975856 hg _ hind fun i => (e i : w265185 Ω F).2
  omega

end w863352

theorem w636930 : w537112 := by
  intro hL hP hD w099240 _ w975856 hS Ω F _ _ _ _ _ hg
  obtain ⟨s, hs⟩ := w863352.v483019 (Ω := Ω) (F := F) w099240 hS
  exact ⟨(hS ℂ Ω _ _).1 hs ⟨s, rfl⟩, w863352.w781881 hL hP hD w975856 hg⟩

end w439130.w902588.w647378
