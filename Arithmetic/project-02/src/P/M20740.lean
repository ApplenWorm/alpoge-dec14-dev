import P.M83199

noncomputable section

open MvPolynomial Matrix

namespace w439130.w705092.w151119.w438592.w868406.w529652

open w439130.w705092.w151119

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma w106331 {ϖ : O} (hϖ : Irreducible ϖ) (h : PowerSeries O) :
    algebraMap O (PowerSeries O) ϖ ∣ h ↔ PowerSeries.map (IsLocalRing.residue O) h = 0 := by
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  constructor
  · rintro ⟨q, rfl⟩
    have h0 : IsLocalRing.residue O ϖ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, hmax]
      exact Ideal.mem_span_singleton_self ϖ
    rw [map_mul, PowerSeries.algebraMap_apply, PowerSeries.map_C]
    simp [h0]
  · intro h0
    have hc : ∀ n, ϖ ∣ PowerSeries.coeff n h := by
      intro n
      have : IsLocalRing.residue O (PowerSeries.coeff n h) = 0 := by
        simpa using congrArg (PowerSeries.coeff n) h0
      rwa [IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_span_singleton] at this
    choose b hb using hc
    refine ⟨PowerSeries.mk b, ?_⟩
    ext n
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact hb n

private lemma w378542 {ϖ : O} (hϖ : Irreducible ϖ) : Prime (algebraMap O (PowerSeries O) ϖ) := by
  have w441061 := w106331 hϖ
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C] at this
    exact hϖ.ne_zero (by simpa using this)
  · intro hu
    have h0 := (w441061 _).mp dvd_rfl
    have hu' := hu.map (PowerSeries.map (IsLocalRing.residue O))
    rw [h0] at hu'
    exact not_isUnit_zero hu'
  · intro a b hab
    rw [w441061, map_mul] at hab
    rcases mul_eq_zero.mp hab with h | h
    · exact Or.inl ((w441061 a).mpr h)
    · exact Or.inr ((w441061 b).mpr h)

private lemma w438566 {A : Type} [CommRing A] (π : A) (f : Fin 3 → A)
    (h : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ f l) : ∃ e, (∀ l, π ^ e ∣ f l) ∧ ∃ l, ¬ π ^ (e + 1) ∣ f l := by
  classical
  refine ⟨Nat.find h, fun l => ?_, Nat.find_spec h⟩
  by_cases h0 : Nat.find h = 0
  · rw [h0, pow_zero]
    exact one_dvd _
  · have w159613 := Nat.find_min h (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
    push Not at w159613
    rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    exact w159613 l

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma w936188 {A : Type} [CommRing A] [Algebra O A] (D : Derivation O A A)
    (Y : Fin 3 → A) (P : MvPolynomial (Fin 3) O) :
    D (aeval Y P) = ∑ k, aeval Y (pderiv k P) * D (Y k) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul]
    simp only [Fin.sum_univ_three, pderiv_X, map_mul, map_add]
    fin_cases n <;> simp <;> ring

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma v576900 (Y : Fin 3 → PowerSeries O) (P : MvPolynomial (Fin 3) O) :
    eval Y (map (algebraMap O (PowerSeries O)) P) = aeval Y P := by
  rw [eval_map, aeval_def]

theorem w226205 {K : Type} [Field K]
    (ι : PowerSeries O →+* K) (hι : Function.Injective ι) {δ : ℕ} {G : w042895 O}
    (hG : G.IsHomogeneous δ) (w867788 : w300133 (map (IsLocalRing.residue O) G))
    {Y : Fin 3 → PowerSeries O} (hY : ∀ p : PowerSeries O, Prime p → ∃ j, ¬ p ∣ Y j)
    (w937673 : eval Y (map (algebraMap O (PowerSeries O)) G) = 0)
    (w564680 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0) {t : K} (i : Fin 3)
    (ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l))
    {a : O} (ha : a ≠ 0) (w630299 : t * ι (algebraMap O (PowerSeries O) a) ∈ ι.range) :
    t ∈ ι.range := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπ : Prime (algebraMap O (PowerSeries O) ϖ) := w378542 hϖ
  set π : PowerSeries O := algebraMap O (PowerSeries O) ϖ with w340954
  set D := PowerSeries.derivative (R := O) with w134855
  simp only [pderiv_map, v576900] at w937673 w564680 ht
  obtain ⟨j, hj⟩ := hY π hπ
  obtain ⟨w702372, w308160⟩ := w564680
  have hfin : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ aeval Y (pderiv l G) := by
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit w308160
    exact ⟨n, w702372, hn⟩
  obtain ⟨e, he, l1, w239942⟩ := w438566 π (fun l => aeval Y (pderiv l G)) hfin
  set w : Fin 3 → PowerSeries O := fun k => Y j * D (Y k) - D (Y j) * Y k with hw
  have w484773 : ∀ k, π ^ e ∣ w k := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w456038, w578897⟩ := hcon
    have hex : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ w l :=
      ⟨e, w456038, fun h => w578897 ((pow_dvd_pow π (Nat.le_succ e)).trans h)⟩
    obtain ⟨μ, hμ, w450000, w532320⟩ := w438566 π w hex
    have w421773 : μ < e := by
      by_contra hle
      push Not at hle
      exact w578897 ((pow_dvd_pow π hle).trans (hμ w456038))
    choose w579066 hw0 using hμ
    have w037248 : ¬ π ∣ w579066 w450000 := by
      intro h
      apply w532320
      rw [hw0 w450000, pow_succ]
      exact mul_dvd_mul_left _ h
    have hH : ∀ l, π ∣ ∑ k, aeval Y (pderiv k (pderiv l G)) * w579066 k := by
      intro l
      obtain ⟨h, hh⟩ := he l
      have hD : D (aeval Y (pderiv l G)) = ∑ k, aeval Y (pderiv k (pderiv l G)) * D (Y k) :=
        w936188 D Y _
      have hE : ∑ k, Y k * aeval Y (pderiv k (pderiv l G)) = (δ - 1) • aeval Y (pderiv l G) := by
        have := congrArg (aeval Y) (hG.pderiv (i := l)).sum_X_mul_pderiv
        simpa [map_sum, map_mul, aeval_X, map_nsmul] using this
      have w706330 : D (aeval Y (pderiv l G)) = π ^ e * D h := by
        rw [hh, Derivation.leibniz, w340954, ← map_pow, Derivation.map_algebraMap, smul_zero, add_zero,
          smul_eq_mul]
      have h1 : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
          π ^ e * (Y j * D h - D (Y j) * ((δ - 1) • h)) := by
        have hsum : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
            Y j * D (aeval Y (pderiv l G)) - D (Y j) * ∑ k, Y k * aeval Y (pderiv k (pderiv l G)) := by
          rw [hD]
          simp only [hw, Fin.sum_univ_three]
          ring
        rw [hsum, hE, w706330, hh]
        simp only [nsmul_eq_mul]
        ring
      have h2 : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
          π ^ μ * ∑ k, aeval Y (pderiv k (pderiv l G)) * w579066 k := by
        simp only [hw0, Fin.sum_univ_three]
        ring
      have h3 : π ^ μ * π ∣ π ^ μ * ∑ k, aeval Y (pderiv k (pderiv l G)) * w579066 k := by
        rw [← pow_succ, ← h2, h1]
        exact dvd_mul_of_dvd_left (pow_dvd_pow π w421773) _
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).mp h3
    let k := IsLocalRing.ResidueField O
    let L := FractionRing (PowerSeries k)
    let _ : Algebra k L := ((algebraMap (PowerSeries k) L).comp (PowerSeries.C (R := k))).toAlgebra
    let ψ : PowerSeries O →+* L :=
      (algebraMap (PowerSeries k) L).comp (PowerSeries.map (IsLocalRing.residue O))
    have hψ : ∀ h, ψ h = 0 ↔ π ∣ h := by
      intro h
      rw [w106331 hϖ]
      simp only [ψ, RingHom.comp_apply]
      exact IsFractionRing.to_map_eq_zero_iff
    have w633072 : (algebraMap k L).comp (IsLocalRing.residue O) = ψ.comp (algebraMap O (PowerSeries O)) := by
      ext a
      simp [ψ, RingHom.algebraMap_toAlgebra, PowerSeries.map_C]
    have hcomp : ∀ P : MvPolynomial (Fin 3) O,
        aeval (ψ ∘ Y) (map (IsLocalRing.residue O) P) = ψ (aeval Y P) := by
      intro P
      rw [aeval_def, eval₂_map, w633072, aeval_def, eval₂_comp_left]
    have he1 : 1 ≤ e := by omega
    have hy := w867788 L (ψ ∘ Y) (ψ ∘ w579066) j ?_ ?_ ?_ ?_ ?_
    · exact w037248 ((hψ _).mp (congrFun hy w450000))
    · exact fun h => hj ((hψ _).mp h)
    · have w192477 : w j = 0 := by simp only [hw]; ring
      rw [hw0 j] at w192477
      have : w579066 j = 0 := (mul_eq_zero.mp w192477).resolve_left (pow_ne_zero _ hπ.ne_zero)
      simp [this]
    · rw [hcomp, w937673, map_zero]
    · funext l
      simp only [w466165, pderiv_map, hcomp, Pi.zero_apply]
      exact (hψ _).mpr ((dvd_pow_self π (by omega)).trans (he l))
    · intro l _
      simp only [Function.comp_apply, pderiv_map, hcomp, ← map_mul, ← map_sum]
      exact (hψ _).mpr (hH l)
  obtain ⟨h1, w420040⟩ := he l1
  have w429981 : ¬ π ∣ h1 := by
    intro h
    apply w239942
    rw [w420040, pow_succ]
    exact mul_dvd_mul_left _ h
  have w168253 : Y j * (Y ⨯₃ fun k => D (Y k)) l1 = (Y ⨯₃ w) l1 := by
    simp only [hw, cross_apply]
    fin_cases l1 <;> simp <;> ring
  have w307726 : π ^ e ∣ Y j * (Y ⨯₃ fun k => D (Y k)) l1 := by
    rw [w168253]
    simp only [cross_apply]
    fin_cases l1 <;> simp <;>
      exact dvd_sub (dvd_mul_of_dvd_right (w484773 _) _) (dvd_mul_of_dvd_right (w484773 _) _)
  obtain ⟨q, hq⟩ := w307726
  have w713276 : ∀ n, ι (π ^ n) ≠ 0 := fun n =>
    (map_ne_zero_iff ι hι).mpr (pow_ne_zero _ hπ.ne_zero)
  have key : t * ι (h1 * Y j) = ι (Y i ^ (δ - 3) * q) := by
    have h := ht l1
    rw [w420040] at h
    apply mul_left_cancel₀ (w713276 e)
    calc ι (π ^ e) * (t * ι (h1 * Y j)) = (t * ι (π ^ e * h1)) * ι (Y j) := by
          simp only [map_mul]; ring
      _ = ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => D (Y k)) l1) * ι (Y j) := by rw [h]
      _ = ι (Y i ^ (δ - 3) * (Y j * (Y ⨯₃ fun k => D (Y k)) l1)) := by simp only [map_mul]; ring
      _ = ι (π ^ e) * ι (Y i ^ (δ - 3) * q) := by rw [hq]; simp only [map_mul]; ring
  obtain ⟨b, hb⟩ := w630299
  obtain ⟨r, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hd : ¬ π ∣ h1 * Y j := fun h => (hπ.dvd_or_dvd h).elim w429981 hj
  have w700477 : b * (h1 * Y j) = algebraMap O (PowerSeries O) a * (Y i ^ (δ - 3) * q) := by
    apply hι
    rw [map_mul, hb, map_mul ι (algebraMap O (PowerSeries O) a), ← key]
    ring
  have w916011 : π ^ r ∣ b := by
    apply hπ.pow_dvd_of_dvd_mul_right r hd
    rw [w700477, hu, map_mul, map_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨b', hb'⟩ := w916011
  have w860464 : ι (π ^ r) * ι b' = ι (π ^ r) * (t * ι (algebraMap O (PowerSeries O) u)) := by
    rw [← map_mul, ← hb', hb, hu, map_mul, map_pow, map_mul, map_pow]
    ring
  have h2' := mul_left_cancel₀ (w713276 r) w860464
  refine ⟨b' * algebraMap O (PowerSeries O) (↑u⁻¹ : O), ?_⟩
  rw [map_mul, h2', mul_assoc, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    map_one, map_one, mul_one]

end w439130.w705092.w151119.w438592.w868406.w529652
