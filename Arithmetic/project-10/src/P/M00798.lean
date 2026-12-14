module
public import P.M91306

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma w120797 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (w019674 (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have w289730 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : w019674 (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [w019674, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have w619423 : (864 : ℝ) ≤ w019674 (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private lemma w111505 (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ w131508 A B) (N : ℕ)
    (hN : ∀ s : Finset (w131508 A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    w263570 W ≤ N := by
  unfold w263570
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private lemma w456757 {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (w573381 : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have w532320 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr w532320), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := w573381 p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma w454904 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma w529243 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma w907816 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ w445573 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold w445573 w537826
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma w320375 (L : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ L.lattice, ‖z‖ < ε → z = 0 := by
    have hopen : IsOpen ({0} : Set L.lattice) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hsub⟩ := hopen 0 rfl
    refine ⟨ε, hε, fun z hz w578117 => ?_⟩
    have hmem : (⟨z, hz⟩ : L.lattice) ∈ Metric.ball (0 : L.lattice) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      simpa using w578117
    have h0 := hsub hmem
    simpa using congrArg Subtype.val h0
  let H : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hH : ∀ x : ℝ, x ∈ H ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  have hd : Disjoint (H : Set ℝ) (Set.Ioo 0 ε) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx0, w142874⟩
    have hx' : (x : ℂ) ∈ L.lattice := (hH x).1 hx
    have h0 := hball _ hx' (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact w142874)
    exact hx0.ne' (by exact_mod_cast h0)
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hd
  refine ⟨b, fun x => ?_⟩
  rw [← hH, hb, AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩

open scoped Classical in
private lemma w594237 (w998263 : w224247) (hCoeff : w679609)
    (w683739 : w665571) (w313618 : w200503) (w080107 : w903032)
    (w742125 : w246043) (w863199 : w438369) (w064394 : w247297) (r k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
      w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
      ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          K * (w445573 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
            w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P := by
  obtain ⟨C₁, hC₁⟩ := w313618 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := w080107 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, w512983⟩ := w064394 k
  obtain ⟨N₀, hN₀⟩ := w863199
  obtain ⟨_, _, hSM⟩ := w742125
  have w357194 : 0 ≤ max C₁ 0 := le_max_right _ _
  have w571228 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro K hK W L M f G θ w124573 hG hθ P hP
  obtain ⟨hΔ, w159613, -, hM, hf⟩ := w124573
  have hE := w998263 W hΔ w159613
  have w951016 := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := w683739 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ w159613
  have hT : w263570 (W.baseChange ℚ) ≤ N₀ := w111505 _ e N₀ (hN₀ A B hdisc)
  have w976298 := (hC₂ W hΔ w159613).1
  have hR := w512983 W hΔ w159613 P hP
  have w463900 := w120797 W hΔ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ w445573 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have w128625 : (0 : ℝ) < w445573 W := by linarith
  have hR' : c₃ ≤ v292456 (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (w019674 (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ w463900
    nlinarith
  have w794069 : c₂ ≤ (w445573 W : ℝ) ^ (1 / 2 + δ) * w822358 (W.map (Int.castRingHom ℝ)) := by
    have hsplit : (w445573 W : ℝ) ^ (1 / 2 + δ) * (w445573 W : ℝ) ^ (-(1 / 2 + δ / 2)) =
        (w445573 W : ℝ) ^ (δ / 2) := by
      rw [← rpow_add w128625]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ (w445573 W : ℝ) ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc c₂ ≤ c₂ * (w445573 W : ℝ) ^ (δ / 2) := le_mul_of_one_le_right hc₂.le h1
      _ = (w445573 W : ℝ) ^ (1 / 2 + δ) *
            (c₂ * (w445573 W : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [← hsplit]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w976298 (rpow_nonneg w128625.le _)
  have hPR : c₂ * c₃ ≤ (w445573 W : ℝ) ^ (1 / 2 + δ) *
      w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P :=
    mul_le_mul w794069 hR' hc₃.le (hc₂.le.trans w794069)
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have w624089 : (M : ℝ) ^ (θ + δ / 2) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h1 : ‖iteratedDeriv r G 1‖ ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) :=
    w951016.trans (mul_le_mul (le_max_left _ _) w624089 (rpow_nonneg (by linarith) _) w357194)
  have h2 : (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hK0 : 0 ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) :=
    div_nonneg (mul_nonneg w357194 (sq_nonneg _)) w571228.le
  calc ‖iteratedDeriv r G 1‖ * (w263570 (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg w357194 hMp)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃) * (M : ℝ) ^ (θ + δ) := by
        rw [div_mul_cancel₀ _ w571228.ne']
        ring
    _ ≤ K * ((w445573 W : ℝ) ^ (1 / 2 + δ) * w822358 (W.map (Int.castRingHom ℝ)) *
          v292456 (W.baseChange ℚ) P) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK hPR w571228.le (hK0.trans hK)) hMp
    _ = _ := by ring

private lemma w951399 (w998263 : w224247) (hCoeff : w679609)
    (w394798 : w160331) (w683739 : w665571) (w661867 : w369737)
    (w634210 : w123443) (w201916 : w422894) (w313618 : w200503)
    (w147258 : w903032) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
      w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ → ∀ Ω : ℝ,
      (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) →
        (n : ℝ) ≤ K * (w445573 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨C₁, hC₁⟩ := w661867
  obtain ⟨C₂, hC₂⟩ := w201916
  obtain ⟨C₃, w512983⟩ := w313618 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, w538917⟩ := w147258 (δ / 4) (by positivity)
  refine ⟨3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄, ?_⟩
  intro K hK W L M f G θ hW hG hθ Ω w976298 r hr w417284 n w143865 hn
  obtain ⟨hΔ, w159613, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : w352087 W a := w998263 W hΔ w159613
  have hR : w041862 a := hCoeff W a hE
  obtain ⟨c, hc1, w772902, w860387⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, w159769, w104236, w448414⟩ := hC₂ M hM
  have hNM : w445573 W ∣ M := w683739 W M f a hΔ hE hf
  have w972350 : ¬ (l : ℤ) ∣ W.Δ := fun h => w104236 (dvd_trans (w907816 w159769 hΔ h) hNM)
  obtain ⟨γ, hγ, w458507⟩ := w634210 W M l f a G hM hE hf hG w159769 w104236 w972350
  obtain ⟨w217079, w669565⟩ := w529243 w159769.two_le ((w394798 W l w159769).1 w972350)
  set t : ℤ := (l : ℤ) + 1 - w083312 W l with ht
  have hmem := w860387 γ hγ I
  rw [← w458507] at hmem
  have w688553 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (w976298 _).mp w688553
  have w286259 : Ω ≠ 0 := by
    rintro rfl
    apply w417284
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply w417284
    rw [hr]
    simp
  have w942730 : (c : ℝ) * t * r = k := mul_right_cancel₀ w286259 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg w217079.le]
  have w944736 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have w699658 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [w944736]
      exact w942730
    exact_mod_cast this
  have hdvd := w456757 w143865 hm0 hr0 w699658 hn
  have w532320 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [w699658]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr w532320) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have w875819 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have w461513 : 0 < |Ω| := abs_pos.mpr w286259
  have w907076 : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have w815056 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← w942730, ← w944736, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have w787410 : |Ω| ≠ 0 := w461513.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [w875819, w815056]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w646646 : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have w007701 : 0 ≤ max C₁ 0 := le_max_right _ _
  have w928331 : 0 ≤ max C₂ 0 := le_max_right _ _
  have w380493 : 0 ≤ max C₃ 0 := le_max_right _ _
  have hmb : (m : ℝ) ≤
      3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have w000344 : (t : ℝ) ≤ 3 * l := by exact_mod_cast w669565
    have w529958 : (c : ℝ) ≤ max C₁ 0 * log (2 * M) :=
      w772902.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have w801008 : (l : ℝ) ≤ max C₂ 0 * log (2 * M) :=
      w448414.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have w005232 : (c : ℝ) * l ≤ (max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M)) :=
      mul_le_mul w529958 w801008 (Nat.cast_nonneg _) (mul_nonneg w007701 hX.le)
    have w463900 := w454904 hM1 hδ
    rw [w944736]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left w000344 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M))) := by linarith
      _ = 3 * max C₁ 0 * max C₂ 0 * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left w463900 (by positivity)
  have w075897 : ‖G 1‖ ≤ max C₃ 0 * (M : ℝ) ^ (θ + δ / 4) := by
    have := w512983 M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg w646646.le _))
  have hN1 : (1 : ℝ) ≤ w445573 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have w595136 : (0 : ℝ) < w445573 W := by linarith
  have w971946 : |Ω|⁻¹ ≤ (w445573 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have w119982 : (Ω : ℂ) ∈ L.lattice := (w976298 Ω).mpr ⟨1, by simp⟩
    have h1 := (w538917 W hΔ w159613).2 L hL (Ω : ℂ) w119982 (Complex.ofReal_ne_zero.mpr w286259)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : 0 < c₄ * (w445573 W : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (w445573 W : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h1
      _ = (w445573 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg w595136.le]
        field_simp
  have w462571 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add w646646]
    congr 1
    ring
  have hK0 : 0 ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ := by
    positivity
  have w291740 : (w445573 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (w445573 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := w907076
    _ ≤ (3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (max C₃ 0 * (M : ℝ) ^ (θ + δ / 4)) *
            ((w445573 W : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb w075897 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          w971946 (inv_nonneg.mpr w461513.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) w075897)
    _ = 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ *
          (w445573 W : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [w462571]
        ring
    _ ≤ K * (w445573 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK w291740 (rpow_nonneg w595136.le _) (hK0.trans hK)) hMp
          (rpow_nonneg w646646.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg w595136.le _))

theorem w374529 : w623160 := by
  intro w998263 hCoeff w394798 w683739 w661867 w634210 w201916 w313618 w147258 w742125 w863199 w064394 r k δ hδ
  obtain ⟨K₁, hK₁⟩ :=
    w594237 w998263 hCoeff w683739 w313618 w147258 w742125 w863199 w064394 r k δ hδ
  obtain ⟨K₂, hK₂⟩ :=
    w951399 w998263 hCoeff w394798 w683739 w661867 w634210 w201916 w313618 w147258 δ hδ
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, ?_⟩
  intro W L M f G θ B w124573 hG hθ hB
  have hle₁ : K₁ ≤ max 1 (max K₁ K₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : K₂ ≤ max 1 (max K₁ K₂) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun P hP => ?_, fun w417284 => ?_⟩
  · rw [hB]
    exact hK₁ _ hle₁ W L M f G θ w124573 hG hθ P hP
  · obtain ⟨Ω, w976298⟩ := w320375 L
    refine ⟨Ω, w976298, fun s hs n hn w573381 => ?_⟩
    rw [hB]
    exact hK₂ _ hle₂ W L M f G θ w124573 hG hθ Ω w976298 s hs w417284 n hn w573381

end w387988
