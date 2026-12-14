module
public import P.M57350

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField

private theorem w208339 {K L : Type} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] (Q : HeightOneSpectrum (𝓞 L))
    (y : L) (hy : ∀ σ : L ≃ₐ[K] L, (∀ b : 𝓞 L, Q.valuation L (σ b - b) < 1) → σ y = y) :
    ∃ k : K, Q.valuation L (algebraMap K L k) = Q.valuation L y := by
  classical
  let G := L ≃ₐ[K] L
  let H : Subgroup G := Q.asIdeal.inertia G
  let E : IntermediateField K L := FixedPoints.intermediateField H
  have w716559 : y ∈ E := by
    intro σ
    apply hy σ.1
    intro b
    have hb : σ.1 • b - b ∈ Q.asIdeal := σ.2 b
    have := (Q.valuation_lt_one_iff_mem (K := L) (σ.1 • b - b)).mpr hb
    convert this using 2
    rfl
  have hQ : Q.asIdeal ≠ ⊥ := Q.ne_bot
  let w753096 : HeightOneSpectrum (𝓞 E) :=
    ⟨Q.asIdeal.under (𝓞 E), inferInstance, Ideal.under_ne_bot (𝓞 E) hQ⟩
  let w374916 : HeightOneSpectrum (𝓞 K) :=
    ⟨Q.asIdeal.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) hQ⟩
  have w900837 : IsGaloisGroup H (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L
  have htop : Q.asIdeal.inertia H = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro h x
    exact h.2 x
  have w601450 := Ideal.card_inertia_eq_ramificationIdxIn (G := G) w374916.asIdeal Q.asIdeal
  have w889731 := Ideal.card_inertia_eq_ramificationIdxIn (G := H) w753096.asIdeal Q.asIdeal
  rw [htop, Subgroup.card_top] at w889731
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx w374916.asIdeal Q.asIdeal G] at w601450
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx w753096.asIdeal Q.asIdeal H] at w889731
  have w185869 := Ideal.ramificationIdx'_eq_ramificationIdx w374916.asIdeal Q.asIdeal w374916.ne_bot
  have heE := Ideal.ramificationIdx'_eq_ramificationIdx w753096.asIdeal Q.asIdeal w753096.ne_bot
  obtain ⟨k, hk⟩ := w374916.valuation_surjective K (w753096.valuation E ⟨y, w716559⟩)
  refine ⟨k, ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver L w374916 Q k, hk, w185869, ← w601450,
    show Nat.card ↥(Ideal.inertia G Q.asIdeal) = w753096.asIdeal.ramificationIdx' Q.asIdeal from
      w889731.trans heE.symm, HeightOneSpectrum.valuation_liesOver L w753096 Q]
  rfl

private theorem w004501 {K L : Type} [Field K] [Field L] [NumberField L]
    [Algebra K L] (Q : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L)
    (hσ : ∀ b : 𝓞 L, Q.valuation L (σ b - b) < 1) (z : L) (hz : Q.valuation L z ≤ 1) :
    Q.valuation L (σ z - z) < 1 := by
  classical
  have w313712 : ∀ s : 𝓞 L, s ∉ Q.asIdeal → Q.valuation L (s : L) = 1 ∧
      Q.valuation L (σ (s : L)) = 1 := by
    intro s hs
    have h1 : Q.valuation L (s : L) = 1 := (HeightOneSpectrum.valuation_eq_one_iff_notMem Q).2 hs
    refine ⟨h1, ?_⟩
    have h2 := hσ s
    replace h2 : Q.valuation L (σ (s : L) - s) < Q.valuation L (s : L) := by rw [h1]; exact h2
    have : σ (s : L) = s + (σ (s : L) - s) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ h2, h1]
  obtain ⟨a, s, hs, rfl⟩ : ∃ a s : 𝓞 L, s ∉ Q.asIdeal ∧ z = (a : L) / s := by
    obtain ⟨n, d, h | h⟩ := Q.exists_primeCompl_mul_eq_or_mul_eq z
    · have hd : (d : 𝓞 L) ∉ Q.asIdeal := d.2
      have w579870 : ((d : 𝓞 L) : L) ≠ 0 := by
        intro h0
        exact hd (by rw [show (d : 𝓞 L) = 0 from by exact_mod_cast h0]; exact Q.asIdeal.zero_mem)
      refine ⟨n, d, hd, ?_⟩
      rw [eq_div_iff w579870]
      exact h
    · have hd : (d : 𝓞 L) ∉ Q.asIdeal := d.2
      have w672845 : Q.valuation L (algebraMap (𝓞 L) L d) = 1 :=
        (HeightOneSpectrum.valuation_eq_one_iff_notMem Q).2 hd
      have hn : n ∉ Q.asIdeal := by
        intro hn
        have hlt : Q.valuation L (algebraMap (𝓞 L) L n) < 1 :=
          (HeightOneSpectrum.valuation_lt_one_iff_mem Q n).2 hn
        have := congrArg (Q.valuation L) h
        rw [map_mul, w672845] at this
        have : Q.valuation L z * Q.valuation L (algebraMap (𝓞 L) L n) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hz) hlt
        simp_all
      have w143865 : ((n : 𝓞 L) : L) ≠ 0 := by
        intro h0
        exact hn (by rw [show (n : 𝓞 L) = 0 from by exact_mod_cast h0]; exact Q.asIdeal.zero_mem)
      refine ⟨d, n, hn, ?_⟩
      rw [eq_div_iff w143865]
      exact h
  obtain ⟨hs1, w344415⟩ := w313712 s hs
  have hs0 : ((s : 𝓞 L) : L) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hs1; exact zero_ne_one hs1
  have w408837 : σ ((s : 𝓞 L) : L) ≠ 0 := by
    intro h0; rw [h0, map_zero] at w344415; exact zero_ne_one w344415
  have ha : Q.valuation L (a : L) ≤ 1 := by
    simpa using HeightOneSpectrum.valuation_le_one (K := L) Q a
  have w036682 : σ ((a : L) / s) - (a : L) / s =
      ((σ (a : L) - a) * s - a * (σ (s : L) - s)) / (s * σ (s : L)) := by
    rw [map_div₀]
    field_simp
    ring
  rw [w036682, map_div₀, map_mul, hs1, w344415, mul_one, div_one]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hs1, mul_one]; exact hσ a
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) (hσ s)

private theorem w405818 {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (hna : IsNonarchimedean v) {x : L} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, w527694, hpx⟩ := hx
  have hint : ∀ c : ℤ, v (c : L) ≤ 1 := fun c =>
    IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a => AbsoluteValue.map_neg v a)
      hna (n := c)
  conv_lhs at hpx => rw [w527694.as_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hpx
  simp only [algebraMap_int_eq, eq_intCast] at hpx
  have w143865 : p.natDegree ≠ 0 := by
    intro h0
    rw [h0] at hpx
    simp at hpx
  have hsum : x ^ p.natDegree =
      -∑ i ∈ Finset.range p.natDegree, (p.coeff i : L) * x ^ i := by
    linear_combination hpx
  have w713276 : (Finset.range p.natDegree).Nonempty := Finset.nonempty_range_iff.mpr w143865
  have hle : v (∑ i ∈ Finset.range p.natDegree, (p.coeff i : L) * x ^ i) ≤
      v x ^ (p.natDegree - 1) := by
    refine (hna.apply_sum_le_sup w713276).trans (Finset.sup'_le _ _ fun i hi => ?_)
    rw [map_mul, map_pow]
    have hi' : i ≤ p.natDegree - 1 := by simp at hi; omega
    calc v (p.coeff i : L) * v x ^ i ≤ 1 * v x ^ (p.natDegree - 1) :=
          mul_le_mul (hint _) (pow_le_pow_right₀ hlt.le hi') (by positivity) zero_le_one
      _ = v x ^ (p.natDegree - 1) := one_mul _
  have h1 : v x ^ p.natDegree ≤ v x ^ (p.natDegree - 1) := by
    rw [← map_pow, hsum, AbsoluteValue.map_neg]
    exact hle
  have h2 : v x ^ (p.natDegree - 1) < v x ^ p.natDegree := pow_lt_pow_right₀ hlt (by omega)
  linarith

private theorem w481214 {L : Type} [Field L] [NumberField L]
    (v : AbsoluteValue L ℝ) (hna : IsNonarchimedean v) (b₀ : 𝓞 L) (hb₀ : b₀ ≠ 0)
    (w432422 : v (b₀ : L) < 1) :
    ∃ Q : HeightOneSpectrum (𝓞 L), (∀ z : L, v z ≤ 1 ↔ Q.valuation L z ≤ 1) ∧
      (∀ z : L, v z < 1 ↔ Q.valuation L z < 1) ∧
      ∀ a b : L, Q.valuation L a = Q.valuation L b → v a = v b := by
  have hint : ∀ b : 𝓞 L, v (algebraMap (𝓞 L) L b) ≤ 1 := fun b =>
    w405818 v hna b.isIntegral_coe
  let I : Ideal (𝓞 L) :=
    { carrier := {b | v (algebraMap (𝓞 L) L b) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact lt_of_le_of_lt (hna _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        calc v (algebraMap (𝓞 L) L c) * v (algebraMap (𝓞 L) L b)
            ≤ 1 * v (algebraMap (𝓞 L) L b) := by gcongr; exact hint c
          _ < 1 := by simpa using hb }
  have hIp : I.IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · rw [Ideal.ne_top_iff_one]
      change ¬ v (algebraMap (𝓞 L) L 1) < 1
      simp
    · have hab' : v (algebraMap (𝓞 L) L a) * v (algebraMap (𝓞 L) L b) < 1 := by
        have : v (algebraMap (𝓞 L) L (a * b)) < 1 := hab
        simpa [map_mul] using this
      change v (algebraMap (𝓞 L) L a) < 1 ∨ v (algebraMap (𝓞 L) L b) < 1
      by_contra h
      push Not at h
      nlinarith [h.1, h.2]
  have w142204 : I ≠ ⊥ := by
    intro h
    have hmem : b₀ ∈ I := w432422
    rw [h, Ideal.mem_bot] at hmem
    exact hb₀ hmem
  let Q : HeightOneSpectrum (𝓞 L) := ⟨I, hIp, w142204⟩
  have w881442 : ∀ x : L, (v x < 1 ∧ Q.valuation L x < 1) ∨ (v x = 1 ∧ Q.valuation L x = 1) ∨
      (1 < v x ∧ 1 < Q.valuation L x) := by
    intro x
    obtain ⟨n, d, h | h⟩ := Q.exists_primeCompl_mul_eq_or_mul_eq x
    all_goals
      have hd : (d : 𝓞 L) ∉ Q.asIdeal := d.2
      have w624778 : v (algebraMap (𝓞 L) L d) = 1 := le_antisymm (hint _) (not_lt.mp hd)
      have w308868 : Q.valuation L (algebraMap (𝓞 L) L d) = 1 :=
        (Q.valuation_eq_one_iff_notMem).2 hd
    · have hvx : v x = v (algebraMap _ L n) := by rw [← h, map_mul, w624778, mul_one]
      have hQx : Q.valuation L x = Q.valuation L (algebraMap _ L n) := by
        rw [← h, map_mul, w308868, mul_one]
      by_cases hn : n ∈ Q.asIdeal
      · left
        exact ⟨hvx ▸ hn, hQx ▸ (Q.valuation_lt_one_iff_mem n).2 hn⟩
      · right; left
        exact ⟨hvx ▸ le_antisymm (hint n) (not_lt.mp hn),
          hQx ▸ (Q.valuation_eq_one_iff_notMem).2 hn⟩
    · have hvx : v x * v (algebraMap _ L n) = 1 := by rw [← map_mul, h, w624778]
      have hQx : Q.valuation L x * Q.valuation L (algebraMap _ L n) = 1 := by
        rw [← map_mul, h, w308868]
      by_cases hn : n ∈ Q.asIdeal
      · right; right
        have h1 : v (algebraMap _ L n) < 1 := hn
        have h2 : Q.valuation L (algebraMap _ L n) < 1 := (Q.valuation_lt_one_iff_mem n).2 hn
        have h0 : 0 ≤ v (algebraMap _ L n) := AbsoluteValue.nonneg _ _
        constructor
        · by_contra hle
          push Not at hle
          nlinarith
        · by_contra hle
          push Not at hle
          have := mul_le_mul' hle (le_refl (Q.valuation L (algebraMap _ L n)))
          rw [hQx, one_mul] at this
          exact absurd (lt_of_le_of_lt this h2) (lt_irrefl 1)
      · right; left
        have h1 : v (algebraMap _ L n) = 1 := le_antisymm (hint n) (not_lt.mp hn)
        have h2 := (Q.valuation_eq_one_iff_notMem (K := L)).2 hn
        rw [h1, mul_one] at hvx
        rw [h2, mul_one] at hQx
        exact ⟨hvx, hQx⟩
  refine ⟨Q, fun z => ?_, fun z => ?_, fun a b hab => ?_⟩
  · rcases w881442 z with h | h | h
    · exact ⟨fun _ => h.2.le, fun _ => h.1.le⟩
    · exact ⟨fun _ => h.2.le, fun _ => h.1.le⟩
    · exact ⟨fun h' => absurd h' (not_le.mpr h.1), fun h' => absurd h' (not_le.mpr h.2)⟩
  · rcases w881442 z with h | h | h
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · exact ⟨fun h' => absurd h.1 h'.ne, fun h' => absurd h.2 h'.ne⟩
    · exact ⟨fun h' => absurd h' (not_lt.mpr h.1.le), fun h' => absurd h' (not_lt.mpr h.2.le)⟩
  · by_cases hb : b = 0
    · subst hb
      rw [map_zero, Valuation.zero_iff] at hab
      simp [hab]
    · have h1 : Q.valuation L (a / b) = 1 := by
        rw [map_div₀, hab, div_self]
        exact (Valuation.ne_zero_iff _).2 hb
      rcases w881442 (a / b) with h | h | h
      · exact absurd h.2 (by rw [h1]; exact lt_irrefl 1)
      · have h' := h.1
        rw [map_div₀, div_eq_one_iff_eq (AbsoluteValue.pos v hb).ne'] at h'
        exact h'
      · exact absurd h.2 (by rw [h1]; exact lt_irrefl 1)

public theorem w395800 {F : Type} [Field F] [NumberField F]
    (K N : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hN : FiniteDimensional F N) (hN' : Normal F N) (hKN : K ≤ N)
    (w573381 : w163464 w v D) (y : AlgebraicClosure F) (hy : y ∈ N)
    (hfix : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, τ ∈ K.fixingSubgroup →
      (∀ z ∈ N, v z ≤ 1 → v (τ z - z) < 1) → τ y = y) :
    ∃ k ∈ K, v y = v k := by
  classical
  have : NumberField N := NumberField.of_module_finite F N
  have : IsGalois F N := ⟨⟩
  set K' : IntermediateField F N := IntermediateField.restrict hKN with hK'
  have : IsGalois K' N := IsGalois.tower_top_of_isGalois F K' N
  have : NumberField K' := NumberField.of_module_finite F K'
  let w753680 : AbsoluteValue N ℝ := v.comp (f := algebraMap N (AlgebraicClosure F))
    (algebraMap N (AlgebraicClosure F)).injective
  have w974297 : ∀ z : N, w753680 z = v (z : AlgebraicClosure F) := fun z => rfl
  have hna : IsNonarchimedean w753680 := fun a b => by
    simpa [w974297] using w573381.1 (a : AlgebraicClosure F) b
  obtain ⟨π, hπ⟩ := w.intValuation_exists_uniformizer
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  let b₀ : 𝓞 N := algebraMap (𝓞 F) (𝓞 N) π
  have hb₀ : b₀ ≠ 0 := by
    simpa [b₀] using w452736
  have w432422 : w753680 (b₀ : N) < 1 := by
    have hcoe : ((b₀ : N) : AlgebraicClosure F) = algebraMap F (AlgebraicClosure F) (π : F) :=
      rfl
    rw [w974297, hcoe, w573381.2.2.1 _ (by exact_mod_cast w452736)]
    have w472461 : w698702 w (π : F) = 1 := by
      simp [w698702, HeightOneSpectrum.valuation_of_algebraMap, hπ]
    rw [w472461, zpow_neg_one]
    have h1 : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
      mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact inv_lt_one_of_one_lt₀ h1
  obtain ⟨Q, h1, h2, h3⟩ := w481214 w753680 hna b₀ hb₀ w432422
  have hlift : ∀ σ : N ≃ₐ[K'] N, (∀ b : 𝓞 N, Q.valuation N (σ b - b) < 1) →
      σ ⟨y, hy⟩ = ⟨y, hy⟩ := by
    intro σ hσ
    let τ := (σ.restrictScalars F).liftNormal (AlgebraicClosure F)
    have hτ : ∀ z : N, τ (z : AlgebraicClosure F) = (σ z : AlgebraicClosure F) := fun z =>
      AlgEquiv.liftNormal_commutes (σ.restrictScalars F) (AlgebraicClosure F) z
    have w855932 : τ ∈ K.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hmem : (⟨x, hKN hx⟩ : N) ∈ K' := (IntermediateField.mem_restrict hKN _).2 hx
      have := σ.commutes (⟨⟨x, hKN hx⟩, hmem⟩ : K')
      have h := hτ ⟨x, hKN hx⟩
      rw [show (algebraMap K' N ⟨⟨x, hKN hx⟩, hmem⟩) = ⟨x, hKN hx⟩ from rfl] at this
      rw [this] at h
      exact h
    have w517240 : ∀ z ∈ N, v z ≤ 1 → v (τ z - z) < 1 := by
      intro z hz w483633
      have w922698 : Q.valuation N (⟨z, hz⟩ : N) ≤ 1 := (h1 _).1 w483633
      have := (h2 _).2 (w004501 Q σ hσ _ w922698)
      rw [w974297] at this
      have h := hτ ⟨z, hz⟩
      simp only at h
      rw [h]
      simpa using this
    have w774790 := hfix τ w855932 w517240
    apply Subtype.ext
    have h := hτ ⟨y, hy⟩
    simp only at h
    rw [← h]
    exact w774790
  obtain ⟨k', hk'⟩ := w208339 Q ⟨y, hy⟩ hlift
  refine ⟨((k' : N) : AlgebraicClosure F), ?_, ?_⟩
  · exact (IntermediateField.mem_restrict hKN _).1 k'.2
  · have := h3 _ _ hk'.symm
    rw [w974297, w974297] at this
    exact this

end w387988
