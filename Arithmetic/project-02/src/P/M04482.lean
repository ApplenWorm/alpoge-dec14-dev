import P.M82819
noncomputable section
namespace w439130.w618655.w237453
open MvPolynomial IntermediateField w902588

theorem w612537 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![c + 1, 0]) h
  simp at this

theorem w734435 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem w544183 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (j : Fin 2) :
    ![u, v] j ∈ adjoin ℂ (Set.range ![u, v]) := subset_adjoin ℂ _ (Set.mem_range_self j)

def v121055 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL : adjoin ℂ (Set.range ![u, v]) ≠ ⊥)
    (hc : w030724 ℂ (adjoin ℂ (Set.range ![u, v]))) : w523303 where
  K := adjoin ℂ (Set.range ![u, v])
  w482450 := hc
  z j := ⟨![u, v] j, w544183 u v j⟩
  top := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : K) ∈ (adjoin ℂ (Set.range fun j : Fin 2 =>
        (⟨![u, v] j, w544183 u v j⟩ : adjoin ℂ (Set.range ![u, v])))).map (adjoin ℂ (Set.range ![u, v])).val := by
      rw [adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨s, hs, hsx⟩ := (mem_map _).1 hx
    rwa [← Subtype.ext hsx]

theorem v982269 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL hc) (q : MvPolynomial (Fin 2) ℂ) :
    aeval (v121055 u v hL hc).z q = 0 ↔ aeval ![u, v] q = 0 := by
  have h : (adjoin ℂ (Set.range ![u, v])).val (aeval (v121055 u v hL hc).z q) = aeval ![u, v] q :=
    comp_aeval_apply _ _ q
  rw [← h]
  exact (map_eq_zero_iff _ (adjoin ℂ (Set.range ![u, v])).val.injective).symm

theorem w046442 {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K] (w513159 : w300994) {u : K}
    (hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c) : FiniteDimensional ℂ⟮u⟯ K ∧ w668302 ℂ u = Module.finrank ℂ⟮u⟯ K := by
  obtain ⟨h1, h2⟩ := (w513159 ℂ K).rank u hu
  exact ⟨Module.finite_of_finrank_pos (h1 ▸ h2), h1⟩

theorem w582571 {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K] (w513159 : w300994) (u v : K) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧ Q.degreeOf 1 ≤ w668302 ℂ u := by
  by_cases hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c
  · obtain ⟨hf, he⟩ := w046442 w513159 hu
    obtain ⟨Q, h0, h1, h2⟩ := small u v (w740290 hu)
    exact ⟨Q, h0, h1, he ▸ h2⟩
  · push Not at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨X 0 - MvPolynomial.C c, w612537 c, by simp [hc], ?_⟩
    rw [w734435]; exact Nat.zero_le _

theorem w492460 (hC : w325526) (w513159 : w300994) (hP : w975403) {K : Type} [Field K] [Algebra ℂ K]
    [w030724 ℂ K] (u v : K) (hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c) :
    ∃ G : MvPolynomial (Fin 2) ℂ, Irreducible G ∧ (∀ q, aeval ![u, v] q = 0 ↔ G ∣ q) ∧
      G.degreeOf 1 ≤ w668302 ℂ u ∧ G.degreeOf 0 ≤ w668302 ℂ v := by
  set L := adjoin ℂ (Set.range ![u, v])
  have hL : L ≠ ⊥ := by
    intro h
    rcases hnc with hu | w573381
    · have : u ∈ L := subset_adjoin _ _ ⟨0, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact hu c hc.symm
    · have : v ∈ L := subset_adjoin _ _ ⟨1, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact w573381 c hc.symm
  obtain ⟨hLc, -⟩ := hC.w603287 ℂ K L hL
  let C := v121055 u v hL hLc
  obtain ⟨Q, w307765, hQ, w308868⟩ := w582571 w513159 u v
  obtain ⟨Q', w970897, hQ', w387546⟩ := w582571 w513159 v u
  obtain ⟨G, hG, w202065, w736210⟩ := hP.w403806 C Q w307765 ((v982269 u v hL hLc Q).2 hQ)
  have w441061 : ∀ q, aeval ![u, v] q = 0 ↔ G ∣ q := by
    intro q
    constructor
    · intro hq
      have hq' := (v982269 u v hL hLc q).2 hq
      have w573381 : ∀ a, eval a G = 0 → eval a q = 0 := fun a ha =>
        (hP.null C q).1 hq' a ((hP.on C G hG w736210 a).2 ha)
      have hpr : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
      have hm : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {G})) := by
        rw [mem_vanishingIdeal_iff]
        intro a ha
        rw [mem_zeroLocus_iff] at ha
        exact w573381 a (ha G (Ideal.subset_span rfl))
      rw [vanishingIdeal_zeroLocus_eq_radical, hpr.radical] at hm
      exact Ideal.mem_span_singleton.1 hm
    · rintro ⟨r, rfl⟩
      rw [map_mul, (v982269 u v hL hLc G).1 w736210, zero_mul]
  refine ⟨G, hG, w441061, ?_, ?_⟩
  · exact (w992408 ((w441061 Q).1 hQ) w307765 1).trans w308868
  · have hr : aeval ![u, v] (rename w169351 Q') = 0 := by rw [w350198]; exact hQ'
    have hr0 : rename w169351 Q' ≠ 0 := fun h =>
      w970897 (rename_injective _ (Equiv.injective w169351) (by rw [h, map_zero]))
    have hd := degreeOf_rename_of_injective (Equiv.injective w169351) (p := Q') 1
    rw [show w169351 1 = 0 from rfl] at hd
    refine (w992408 ((w441061 _).1 hr) hr0 0).trans        ?_
    rw [hd]; exact w387546

end w439130.w618655.w237453
