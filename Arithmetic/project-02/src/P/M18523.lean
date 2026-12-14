import P.M20105
noncomputable section
namespace w439130.w618655
open MvPolynomial V.w052580 w824234 Encodable w788001
open scoped Classical

theorem w031340 : w672558 := by
  intro T w177507 w386976 w473844 PB w748115 w510360 E r m x hP hL
  rcases PB r m x hL with hpos | w373821
  · obtain ⟨n, N, h⟩ := hpos
    exact ⟨n, N, Or.inl h⟩
  simp only [w106247, not_forall, not_le] at w373821
  obtain ⟨L, Ω, iL, w616722, iA, τ, hB, x', hS, hlt⟩ := w373821
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have w268958 : ∀ j, v036057 r x j = 0 ↔ x' j = 0 := fun j => by simpa using hS (X j)
  have hL' : w383403 r x' := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL
    refine ⟨⟨i, hi, fun h => h1 ?_⟩, ⟨j, hj, fun h => h2 ?_⟩⟩
    · have := (w268958 (2 * i)).2 h
      simpa [v036057, show 2 * i < 2 * r by omega] using this
    · have := (w268958 (2 * j + 1)).2 h
      simpa [v036057, show 2 * j + 1 < 2 * r by omega] using this
  obtain ⟨n, N, γ, f, hf, hneg⟩ := w748115 L Ω τ hB r x' hL' hlt
  obtain ⟨w', hw'⟩ := w177507.embed (ℕ ⊕ ℕ ⊕ Bool) Ω
    (Sum.elim x' (Sum.elim (fun i => algebraMap L Ω (γ i)) fun b => cond b τ f))
  obtain ⟨K0, _, φ, ψ, g, hφ, hψ⟩ := w095971 _ w' hw'
  have ha : φ ∘ (fun i => g (.inl i)) = x' := funext fun i => congrFun hφ (.inl i)
  have hg : φ ∘ (fun i => g (.inr (.inl i))) = fun i => algebraMap L Ω (γ i) :=
    funext fun i => congrFun hφ (.inr (.inl i))
  have ht : φ (g (.inr (.inr true))) = τ := congrFun hφ (.inr (.inr true))
  have w029106 : φ (g (.inr (.inr false))) = f := congrFun hφ (.inr (.inr false))
  have hB0 : w757064 r n N (fun i => g (.inl i)) (fun i => g (.inr (.inl i))) (g (.inr (.inr true)))
      (g (.inr (.inr false))) := by
    rw [← w804800 w473844 φ, ha, hg, ht, w029106]
    exact hneg
  have w466808 : v169189 r (ψ ∘ fun i => g (.inl i)) n N (ψ ∘ fun i => g (.inr (.inl i))) (ψ (g (.inr (.inr true)))) := by
    refine ⟨ψ (g (.inr (.inr false))), fun h => hf ?_, (w804800 w473844 ψ _ _ _ _ _ _ _).2 hB0⟩
    rw [← w029106, (map_eq_zero ψ).1 h, map_zero]
  have hz : ∀ j, (ψ ∘ fun i => g (.inl i)) j = 0 ↔ x' j = 0 := fun j => by
    rw [← ha]
    simp only [Function.comp_apply, map_eq_zero]
  have hS'' : w694117 (v036057 r x) (ψ ∘ fun i => g (.inl i)) := fun q => by
    rw [hS q, ← ha, w541277, w541277, map_eq_zero φ, map_eq_zero ψ]
  obtain ⟨w612598, -, w203611⟩ := w510360.proj
  have hP'' : Proj E r (ψ ∘ fun i => g (.inl i)) := by
    have h1 : v922859 (w612598 (E, r)) (v036057 r x) := (w203611 (E, r) _).1 ((w380693 E r x).2 hP)
    exact (w203611 (E, r) _).2 (w177507.shadow _ _ _ hS'' h1)
  have w382636 : w383403 r (ψ ∘ fun i => g (.inl i)) := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL'
    exact ⟨⟨i, hi, fun h => h1 ((hz _).1 h)⟩, ⟨j, hj, fun h => h2 ((hz _).1 h)⟩⟩
  obtain ⟨EN, -, w530810⟩ := w510360.neg
  obtain ⟨W, -, hW⟩ := w386976
  obtain ⟨p, hpW, ⟨t0, w846707⟩, w869464⟩ := hW (EN (E, r, n, N)) (ψ ∘ fun i => g (.inr (.inl i)))
  have w660186 : v922859 (EN (E, r, n, N)) (v189870 (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) :=
    (w530810 (E, r, n, N) _).1 ⟨_, hP'', w382636, w466808⟩
  have w713276 : p.val (v189870 (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) ≠ 0 := by
    intro h0
    have e1 : p.val (v189870 (g (.inr (.inr true))) fun i => g (.inr (.inl i))) = 0 := by
      apply (map_eq_zero ψ).1
      rw [w820787, w516067]
      exact h0
    have e2 : (Polynomial.aeval τ).toRingHom (p.val (v189870 Polynomial.X fun i => Polynomial.C (γ i))) = 0 := by
      have e : (Polynomial.aeval τ).toRingHom (p.val (v189870 Polynomial.X fun i => Polynomial.C (γ i))) =
          φ (p.val (v189870 (g (.inr (.inr true))) fun i => g (.inr (.inl i)))) := by
        rw [w820787, w820787, w516067, w516067, ht, hg]
        congr 2
        · simp
        · funext i
          simp
      rw [e, e1, map_zero]
    have w694113 : p.val (v189870 Polynomial.X fun i => Polynomial.C (γ i)) = 0 := by
      by_contra hP0
      exact hB.trans ⟨_, hP0, e2⟩
    have w033666 : p.val (v189870 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i)))) = 0 := by
      have e : Polynomial.mapRingHom φ (p.val (v189870 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          Polynomial.mapRingHom (algebraMap L Ω) (p.val (v189870 Polynomial.X fun i => Polynomial.C (γ i))) := by
        rw [w820787, w820787, w516067, w516067]
        congr 2
        · simp
        · funext i
          simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg Polynomial.C (congrFun hg i)
      rw [w694113, map_zero, Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff φ.injective] at e
      exact e
    apply w846707
    have w574061 : ((Polynomial.evalRingHom t0).comp (Polynomial.mapRingHom ψ))
        (p.val (v189870 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          p.val (v189870 t0 (ψ ∘ fun i => g (.inr (.inl i)))) := by
      rw [w820787, w516067]
      congr 2
      · simp
      · funext i
        simp
    rw [← w574061, w033666, map_zero]
  rcases w869464 with hA | hB'
  · exact absurd (hA _ w660186) w713276
  refine ⟨n, max N (W (encode (EN (E, r, n, N)))), Or.inr ⟨ψ ∘ fun i => g (.inr (.inl i)), p,
    le_max_of_le_right hpW, ⟨t0, w846707⟩, fun s hs => ?_⟩⟩
  have w800729 : v922859 (EN (E, r, n, N)) (v189870 s (ψ ∘ fun i => g (.inr (.inl i)))) := by
    by_contra hc
    exact hs (hB' s hc)
  obtain ⟨w862646, h1, h2, h3⟩ := (w530810 (E, r, n, N) _).2 w800729
  exact ⟨w862646, h1, h2, w603617 w473844 (le_max_left _ _) h3⟩

end w439130.w618655
