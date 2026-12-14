import P.M13043

set_option autoImplicit false

noncomputable section
namespace w810138.w527224.w497977
open w810138.w250134 MvPolynomial Filter Topology Metric

variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]

theorem w930475 {σ κ : Type} {T : σ → L} (j : L →+* ℂ) (Y : κ → L) (hY : ∀ k, Y k ∈ w377109 T) (φ : w377109 T →+* ℂ)
    (hφ : ∀ b, IsAlgebraic ℚ b → val φ b = j b) :
    (fun k => val φ (Y k)) ∈ zeroLocus ℂ (F.w071643 F.w340002 fun k => j (Y k)) := by
  have hji : Function.Injective (j.comp (w377109 T).subtype) := j.injective.comp Subtype.val_injective
  have halg : ∀ c : F.w340002, IsAlgebraic ℚ (c : ℂ) := fun c => mem_algebraicClosure_iff.1 c.2
  obtain ⟨ε, hε⟩ := w216211 _ hji F.w340002.subtype fun c => by
    obtain ⟨p, hp, e⟩ := (halg c).isIntegral
    obtain ⟨a, ha, e'⟩ := w296037 (T := T) j (x := c) ⟨p.map C, hp.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat ((j.comp (w482091 T)).comp C) (algebraMap ℚ ℂ), e]⟩
    exact ⟨⟨a, ha⟩, e'⟩
  have h1 : (j.comp (w377109 T).subtype).comp ε = F.w340002.subtype := RingHom.ext hε
  have h2 : φ.comp ε = F.w340002.subtype := RingHom.ext fun c => by
    have e : j (ε c) = c := hε c
    have : IsAlgebraic ℚ (ε c : L) := (isAlgebraic_algHom_iff j.toRatAlgHom j.injective).1 (by
      show IsAlgebraic ℚ (j (ε c)); rw [e]; exact halg c)
    exact ((w273828 φ (ε c).2).symm.trans (hφ _ this)).trans e
  rw [F.w071643, zeroLocus_span]
  rintro Q ⟨hQ, e⟩
  obtain ⟨Q₀, rfl⟩ : ∃ Q₀ : MvPolynomial κ F.w340002, map F.w340002.subtype Q₀ = Q :=
    ⟨∑ m ∈ Q.support, monomial m ⟨Q.coeff m, hQ m⟩, by
      rw [map_sum]
      conv_rhs => rw [Q.as_sum]
      exact Finset.sum_congr rfl fun m _ => map_monomial _ _ _⟩
  have h0 : eval₂ ε (fun k => (⟨Y k, hY k⟩ : w377109 T)) Q₀ = 0 := hji (by
    rw [eval₂_comp_left, h1, map_zero, ← e, eval_map]; rfl)
  have := congrArg φ h0
  rw [eval₂_comp_left, h2, map_zero] at this
  show eval _ _ = 0
  rw [eval_map, ← this]
  exact congrArg (fun y => eval₂ _ y Q₀) (funext fun k => w273828 φ (hY k))

theorem w872861 (w183395 : w666576) (hP1 : F.w047994) {N : ℕ} {𝒦 : Type} {T : Fin N → L} (x : 𝒦 → L) (hx : ∀ k, x k ∈ w377109 T)
    (j : L →+* ℂ) (h : MvPolynomial (Fin N) ℂ) (A : Set ((Fin N → ℂ) × (𝒦 → ℂ))) (w713276 : A.Nonempty)
    (hh : ∀ a ∈ A, eval a.1 h ≠ 0)
    (hloc : ∀ w579066, eval w579066 h ≠ 0 → ∃ r > 0, ∃ 𝓕 : Set ((Fin N → ℂ) → 𝒦 → ℂ), 𝓕.Finite ∧
      (∀ G ∈ 𝓕, (∀ k, DifferentiableOn ℂ (fun w => G w k) (ball w579066 r)) ∧ ∀ w ∈ ball w579066 r, (w, G w) ∈ A) ∧
      ∀ a ∈ A, a.1 ∈ ball w579066 r → ∃ G ∈ 𝓕, a.2 = G a.1)
    (w217862 : ∀ a ∈ A, ∃ φ : w377109 T →+* ℂ, (∀ b, IsAlgebraic ℚ b → val φ b = j b) ∧
      a = (fun i => val φ (T i), fun k => val φ (x k)))
    (φ' : w377109 T →+* ℂ) (hφ' : ∀ b, IsAlgebraic ℚ b → val φ' b = j b) (h0 : eval (fun i => val φ' (T i)) h ≠ 0) :
    (fun i => val φ' (T i), fun k => val φ' (x k)) ∈ A := by
  classical
  by_contra hcon
  obtain ⟨r₀, hr₀, 𝓕, hfin, hg, hcov⟩ := hloc _ h0
  haveI := hfin.fintype
  have hk : ∀ G : 𝓕, ∃ k, G.1 (fun i => val φ' (T i)) k ≠ val φ' (x k) := fun G => by
    by_contra hc
    push Not at hc
    exact hcon (funext hc ▸ (hg G G.2).2 _ (mem_ball_self hr₀))
  choose k hk using hk
  let π : (Fin N → ℂ) × (𝒦 → ℂ) → Fin N ⊕ 𝓕 → ℂ := fun a => Sum.elim a.1 fun G => a.2 (k G)
  let Y : Fin N ⊕ 𝓕 → L := Sum.elim T fun G => x (k G)
  have hY : ∀ o, Y o ∈ w377109 T := by rintro (i | G); exacts [w113124 T i, hx _]
  obtain ⟨P, hP⟩ : ∃ P, P = F.w071643 F.w340002 fun o => j (Y o) := ⟨_, rfl⟩
  haveI hprime : P.IsPrime := hP ▸ (hP1 _ F.w340002 _).1 (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have w579418 : ∀ φ : w377109 T →+* ℂ, (∀ b, IsAlgebraic ℚ b → val φ b = j b) →
      π (fun i => val φ (T i), fun k => val φ (x k)) ∈ zeroLocus ℂ P := fun φ hφ => by
    have := w930475 j Y hY φ hφ
    rw [← hP] at this
    convert this using 1
    ext (i | G) <;> rfl
  have w994600 : ∀ (y : Fin N ⊕ 𝓕 → ℂ) (R : MvPolynomial (Fin N) ℂ),
      eval y (rename Sum.inl R) = eval (fun i => y (.inl i)) R := fun y R => eval_rename _ _ _
  let ρ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin N ⊕ 𝓕) ℂ ⧸ P := (Ideal.Quotient.mkₐ ℂ P).comp (rename Sum.inl)
  have hint : ρ.toRingHom.IsIntegral := by
    intro d
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective d
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk P (C c) = ρ.toRingHom (C c) := (ρ.commutes c).symm
      rw [this]; exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact hp.add _ hq
    | mul_X p o hp =>
      rw [map_mul]
      refine hp.mul _ ?_
      obtain ⟨q, hq, e⟩ := w021587.1 (hY o)
      refine ⟨q.map (map (algebraMap ℚ ℂ)), hq.map _, ?_⟩
      let r : MvPolynomial (Fin N) ℚ →+* MvPolynomial (Fin N ⊕ 𝓕) ℚ := (rename Sum.inl).toRingHom
      have hm : map (algebraMap ℚ ℂ) (q.eval₂ r (X o)) ∈ P := by
        rw [hP]
        refine Ideal.subset_span ⟨fun m => by rw [coeff_map]; exact SubfieldClass.ratCast_mem _ _, ?_⟩
        have e1 := Polynomial.hom_eval₂ q r ((eval fun o => j (Y o)).comp (map (algebraMap ℚ ℂ))) (X o)
        have e2 : ((eval fun o => j (Y o)).comp (map (algebraMap ℚ ℂ))).comp r = j.comp (w482091 T) :=
          v849161 fun i => by simp [r, Y]
        rw [e2] at e1
        refine e1.trans ?_
        rw [RingHom.comp_apply, map_X, eval_X, ← Polynomial.hom_eval₂, e, map_zero]
      have w694113 := Polynomial.hom_eval₂ q r ((Ideal.Quotient.mk P).comp (map (algebraMap ℚ ℂ))) (X o)
      have w033666 : ((Ideal.Quotient.mk P).comp (map (algebraMap ℚ ℂ))).comp r =
          ρ.toRingHom.comp (map (algebraMap ℚ ℂ)) := v849161 fun i => by simp [r, ρ]
      rw [w033666, RingHom.comp_apply, RingHom.comp_apply, map_X, Ideal.Quotient.eq_zero_iff_mem.2 hm] at w694113
      rw [Polynomial.eval₂_map]
      exact w694113.symm
  have hle : P ≤ vanishingIdeal ℂ (π '' A) := by
    rintro Q hQ _ ⟨a, ha, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := w217862 a ha
    exact w579418 φ hφ Q hQ
  have w307406 : vanishingIdeal ℂ (π '' A) = P := by
    refine le_antisymm (fun Q hQ => ?_) hle
    have hi := w744467 hint (Ideal.Quotient.factor hle) ((injective_iff_map_eq_zero _).2 fun R hR => by
      have hR' : rename Sum.inl R ∈ vanishingIdeal ℂ (π '' A) := Ideal.Quotient.eq_zero_iff_mem.1 hR
      obtain ⟨a, ha⟩ := w713276
      obtain ⟨r, hr, 𝓖, -, g1, g2⟩ := hloc _ (hh a ha)
      obtain ⟨G, hG, -⟩ := g2 a ha (mem_ball_self hr)
      refine MvPolynomial.funext fun w => ?_
      rw [map_zero]
      refine v818778.w169586 (v818778.w247572 R) (a := a.1)
        (mem_of_superset (ball_mem_nhds _ hr) fun u hu => ?_) w
      exact (w994600 (π (u, G u)) R).symm.trans (hR' _ ⟨_, (g1 G hG).2 u hu, rfl⟩))
    exact Ideal.Quotient.eq_zero_iff_mem.1 (hi (by
      rw [map_zero, Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 hQ))
  obtain ⟨a, ha, w986238⟩ := w183395 _ P (rename Sum.inl h) N (π '' A) hprime w307406
    (fun q => by
      by_contra hc
      push Not at hc
      have hi : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := by
        rw [algebraicIndependent_iff]
        intro R hR
        by_contra w221876
        refine hc R w221876 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        rw [← comp_aeval] at hR
        exact hR
      have hm : ∀ f, ρ f ∈ Algebra.adjoin ℂ (Set.range fun i => ρ (X i)) := fun f => by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨f, (DFunLike.congr_fun (aeval_unique ρ) f).symm⟩
      haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun i => ρ (X i))) (MvPolynomial (Fin N ⊕ 𝓕) ℂ ⧸ P) :=
        ⟨fun d => IsIntegral.isAlgebraic
          (RingHom.IsIntegral.tower_top (ρ.codRestrict _ hm).toRingHom (algebraMap _ _) hint d)⟩
      have h1 := (hi.cardinalMk_le_trdeg.trans
        (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range fun i => ρ (X i)))).trans Cardinal.mk_range_le
      simp only [Cardinal.mk_fin, Nat.cast_le] at h1
      omega)
    (fun y hy hy0 => by
      rw [w994600] at hy0
      obtain ⟨r, hr, 𝓖, w586492, g1, g2⟩ := hloc _ hy0
      by_contra hc
      have hcont : Continuous fun (z : Fin N ⊕ 𝓕 → ℂ) i => z (.inl i) := by fun_prop
      have e1 : ∀ᶠ z in 𝓝 y, ∀ G ∈ 𝓖, z ≠ π (fun i => z (.inl i), G fun i => z (.inl i)) := by
        refine (eventually_all_finite w586492).2 fun G hG => ?_
        have c1 : ContinuousAt (fun z : Fin N ⊕ 𝓕 → ℂ => z - π (fun i => z (.inl i), G fun i => z (.inl i))) y := by
          refine continuousAt_id.sub (continuousAt_pi.2 ?_)
          rintro (i | H)
          · exact (continuous_apply (Sum.inl i)).continuousAt
          · exact ContinuousAt.comp (g := fun w => G w (k H))
              (((g1 G hG).1 _).continuousOn.continuousAt (ball_mem_nhds _ hr)) hcont.continuousAt
        exact (c1.eventually_ne (y := 0) fun e => hc ⟨_, (g1 G hG).2 _ (mem_ball_self hr), (sub_eq_zero.1 e).symm⟩).mono
          fun z hz e => hz (sub_eq_zero.2 e)
      obtain ⟨_, ⟨a, ha, rfl⟩, e2, w694113⟩ := ((mem_closure_iff_frequently.1 hy).and_eventually
        (e1.and (hcont.continuousAt.eventually (ball_mem_nhds _ hr)))).exists
      obtain ⟨G, hG, e⟩ := g2 a ha w694113
      exact e2 G hG (congrArg π (Prod.ext rfl e)))
    (by
      rintro _ ⟨a, ha, rfl⟩ -
      obtain ⟨r, hr, 𝓖, -, g1, g2⟩ := hloc _ (hh a ha)
      obtain ⟨G, hG, e⟩ := g2 a ha (mem_ball_self hr)
      have hb : ∀ u ∈ ball (0 : Fin N → ℂ) r, a.1 + u ∈ ball a.1 r := fun u hu => by simpa using hu
      have hd : DifferentiableOn ℂ (fun u => π (a.1 + u, G (a.1 + u))) (ball 0 r) := by
        refine differentiableOn_pi.2 ?_
        rintro (i | H)
        · show DifferentiableOn ℂ (fun u : Fin N → ℂ => a.1 i + u i) _
          fun_prop
        · exact DifferentiableOn.comp (g := fun w => G w (k H)) ((g1 G hG).1 _) (by fun_prop) hb
      refine ⟨_, r, hr, by rw [add_zero, ← e], hd, (injective_iff_map_eq_zero _).2 fun v w573381 => funext fun i => ?_,
        fun u hu => ⟨_, (g1 G hG).2 _ (hb u hu), rfl⟩⟩
      have d1 := hasFDerivAt_pi'.1 (hd.differentiableAt (ball_mem_nhds _ hr)).hasFDerivAt (.inl i)
      have d2 : HasFDerivAt (fun u : Fin N → ℂ => a.1 i + u i)
          (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ) 0 := (hasFDerivAt_apply i 0).const_add _
      have := ContinuousLinearMap.ext_iff.1 (d2.unique d1) v
      rw [ContinuousLinearMap.comp_apply, w573381, map_zero] at this
      exact this)
    _ (w579418 φ' hφ') (by rw [w994600]; exact h0)
  have e1 : a.1 = fun i => val φ' (T i) := funext fun i => congrFun w986238 (.inl i)
  obtain ⟨G, hG, e⟩ := hcov a ha (e1 ▸ mem_ball_self hr₀)
  refine hk ⟨G, hG⟩ ?_
  rw [← e1]
  exact (congrFun e _).symm.trans (congrFun w986238 (.inr ⟨G, hG⟩))

end w810138.w527224.w497977
