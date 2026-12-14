module
public import P.M54080

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem w120797 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem w111505 (W : WeierstrassCurve ℚ) {A B : ℤ}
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

private lemma w454904 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have w522544 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hn1
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hinv : 16 / δ ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * ((n : ℝ) + 1) ^ 2 * (2 ^ (δ / 2) * M ^ (δ / 2)) := by rw [hsq, hinv]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * (2 * M ^ (δ / 2)) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by ring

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
private lemma w594237 {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ} {s t : ℕ} (w998263 : w224247)
    (hCoeff : w679609) (w683739 : w665571) (w313618 : w466499 C)
    (w147258 : w852817 P) (w742125 : w976194 s) (w863199 : w084473 t)
    (w064394 : w929481 R) (r k n : ℕ) {δ : ℝ} (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ)
    (hK : (w801238 C P R t r k n : ℝ) ≤ K) (W : WeierstrassCurve ℤ) (L : PeriodPair)
    (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) (w124573 : w868674 W L f)
    (hG : w682200 (W.baseChange ℚ).LFunction G) (hθ : v732368 f G θ)
    (Q : Fin k → (W.baseChange ℚ).toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    ‖iteratedDeriv r G 1‖ * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
      K * (w445573 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
        w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) Q := by
  obtain ⟨hΔ, w159613, -, hM, hf⟩ := w124573
  have hE := w998263 W hΔ w159613
  have hidx : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = δ / 2 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have w951016 := w313618 r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  rw [hidx] at w951016
  have hdvd := w683739 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := w742125 W hΔ w159613
  have hT : w263570 (W.baseChange ℚ) ≤ t := w111505 _ e t (w863199 A B hdisc)
  have w976298 := (w147258 (2 * n + 1) W hΔ w159613).1
  rw [hidx] at w976298
  have hR := w064394 k W hΔ w159613 Q hQ
  have w463900 := w120797 W hΔ
  have w522544 : 0 < δ := by
    rw [hδ]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ w445573 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have w128625 : (0 : ℝ) < w445573 W := by linarith
  set Ω := w822358 (W.map (Int.castRingHom ℝ))
  set ρ := v292456 (W.baseChange ℚ) Q
  set N := (w445573 W : ℝ)
  have w332497 : 1 ≤ (R k : ℝ) * ρ := le_trans (one_le_pow₀ w463900) hR
  have w878639 : 1 ≤ (P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω) := by
    have hsplit : N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) = N ^ (δ / 2) := by
      rw [← rpow_add w128625]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ N ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc (1 : ℝ) ≤ N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) := by rw [hsplit]; exact h1
      _ ≤ N ^ (1 / 2 + δ) * ((P (2 * n + 1) : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_left w976298 (rpow_nonneg w128625.le _)
      _ = _ := by ring
  have hX : 0 < N ^ (1 / 2 + δ) * Ω := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (P (2 * n + 1))) hc
    linarith
  have hρ : 0 < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (R k)) hc
    linarith
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h1 : ‖iteratedDeriv r G 1‖ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) :=
    w951016.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hM1 (by linarith))
      (Nat.cast_nonneg _))
  have h2 : (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hY : 0 ≤ N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ := by
    have h : N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ =
        N ^ (1 / 2 + δ) * Ω * ρ * (M : ℝ) ^ (θ + δ) := by ring
    rw [h]
    exact mul_nonneg (mul_nonneg hX.le hρ.le) hMp
  calc ‖iteratedDeriv r G 1‖ * (w263570 (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMp)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω)) * ((R k : ℝ) * ρ)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le w878639 w332497)
    _ = (w801238 C P R t r k n : ℝ) *
          (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := by
        unfold w801238
        push_cast
        ring
    _ ≤ K * (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := mul_le_mul_of_nonneg_right hK hY
    _ = _ := by ring

private lemma w951399 {m l : ℕ} {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ} (w998263 : w224247)
    (hCoeff : w679609) (w394798 : w160331) (w683739 : w665571)
    (w661867 : w647721 m) (w634210 : w123443) (w201916 : w920270 l)
    (w313618 : w466499 C) (w147258 : w852817 P) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ) (hK : (w047993 m l C P n : ℝ) ≤ K)
    (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
    (θ : ℝ) (hW : w868674 W L f) (hG : w682200 (W.baseChange ℚ).LFunction G)
    (hθ : v732368 f G θ) (Ω : ℝ) (w976298 : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ j : ℤ, x = j * Ω)
    (r : ℚ) (hr : G 1 = r * Ω) (w417284 : G 1 ≠ 0) (q : ℕ) (w190203 : q ≠ 0)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → (padicValNat p q : ℤ) ≤ padicValRat p r) :
    (q : ℝ) ≤ K * (w445573 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨hΔ, w159613, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction
  have hE : w352087 W a := w998263 W hΔ w159613
  have hR : w041862 a := hCoeff W a hE
  obtain ⟨c, hc1, w772902, w860387⟩ := w661867 W L M f a hΔ hL hM hE hf
  obtain ⟨p₀, w159769, w104236, w448414⟩ := w201916 M hM
  have hNM : w445573 W ∣ M := w683739 W M f a hΔ hE hf
  have w972350 : ¬ (p₀ : ℤ) ∣ W.Δ := fun h =>
    w104236 (dvd_trans (w907816 w159769 hΔ h) hNM)
  obtain ⟨γ, hγ, w458507⟩ := w634210 W M p₀ f a G hM hE hf hG w159769 w104236 w972350
  obtain ⟨w217079, w669565⟩ := w529243 w159769.two_le ((w394798 W p₀ w159769).1 w972350)
  set t : ℤ := (p₀ : ℤ) + 1 - w083312 W p₀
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
  set u : ℕ := c * t.toNat with hu
  have hut : (u : ℤ) = c * t := by
    rw [hu]
    push_cast
    rw [Int.toNat_of_nonneg w217079.le]
  have w020529 : (u : ℝ) = c * t := by exact_mod_cast hut
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have w699658 : (u : ℚ) * r = k := by
    have : ((u : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [w020529]
      exact w942730
    exact_mod_cast this
  have hdvd := w456757 w190203 hu0 hr0 w699658 hq
  have w532320 : k ≠ 0 := by
    rintro rfl
    have : (u : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hu0) hr0
    exact this (by rw [w699658]; simp)
  have w912812 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr w532320) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have w875819 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have w461513 : 0 < |Ω| := abs_pos.mpr w286259
  have w327929 : (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := by
    have hku : |(k : ℝ)| = u * |(r : ℝ)| := by
      rw [← w942730, ← w020529, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have w787410 : |Ω| ≠ 0 := w461513.ne'
    have heq : (u : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [w875819, hku]
      field_simp
    rw [heq]
    exact w912812
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w646646 : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have w522544 : 0 < δ := by
    rw [hδ]
    positivity
  have hidx : 1 / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have w108786 : (u : ℝ) ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have w000344 : (t : ℝ) ≤ 3 * p₀ := by exact_mod_cast w669565
    have w005232 : (c : ℝ) * p₀ ≤ (m * log (2 * M)) * (l * log (2 * M)) :=
      mul_le_mul w772902 w448414 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX.le)
    have w463900 := w454904 hM1 n hδ
    rw [w020529]
    calc (c : ℝ) * t ≤ c * (3 * p₀) := mul_le_mul_of_nonneg_left w000344 (Nat.cast_nonneg _)
      _ = 3 * (c * p₀) := by ring
      _ ≤ 3 * ((m * log (2 * M)) * (l * log (2 * M))) := by linarith
      _ = 3 * m * l * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left w463900 (by positivity)
  have w075897 : ‖G 1‖ ≤ (C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4) := by
    have := w313618 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero, hidx] at this
    exact this
  have hN1 : (1 : ℝ) ≤ w445573 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have w595136 : (0 : ℝ) < w445573 W := by linarith
  have w971946 : |Ω|⁻¹ ≤ (P (4 * n + 3) : ℝ) * (w445573 W : ℝ) ^ (1 / 2 + δ / 4) := by
    have w119982 : (Ω : ℂ) ∈ L.lattice := (w976298 Ω).mpr ⟨1, by simp⟩
    have h1 := (w147258 (4 * n + 3) W hΔ w159613).2 L hL (Ω : ℂ) w119982 (Complex.ofReal_ne_zero.mpr w286259)
    rw [hidx, Complex.norm_real, Real.norm_eq_abs] at h1
    have w313712 : 1 ≤ (w445573 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|) := by
      have h2 : (w445573 W : ℝ) ^ (1 / 2 + δ / 4) *
          (w445573 W : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
        rw [← rpow_add w595136]
        simp
      calc (1 : ℝ) = (w445573 W : ℝ) ^ (1 / 2 + δ / 4) *
            (w445573 W : ℝ) ^ (-(1 / 2 + δ / 4)) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (rpow_nonneg w595136.le _)
    calc |Ω|⁻¹ = |Ω|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |Ω|⁻¹ * ((w445573 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|)) :=
          mul_le_mul_of_nonneg_left w313712 (inv_nonneg.mpr w461513.le)
      _ = (P (4 * n + 3) : ℝ) * (w445573 W : ℝ) ^ (1 / 2 + δ / 4) := by
          field_simp
  have w462571 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add w646646]
    congr 1
    ring
  have hK0 : 0 ≤ (w047993 m l C P n : ℝ) := Nat.cast_nonneg _
  have w291740 : (w445573 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (w445573 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := w327929
    _ ≤ (3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4)) *
            ((P (4 * n + 3) : ℝ) * (w445573 W : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul w108786 w075897 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) w108786))
          w971946 (inv_nonneg.mpr w461513.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) w108786) (le_trans (norm_nonneg _) w075897)
    _ = (w047993 m l C P n : ℝ) * (w445573 W : ℝ) ^ (1 / 2 + δ / 4) *
          (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [w462571]
        unfold w047993
        push_cast
        ring
    _ ≤ K * (w445573 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK w291740 (rpow_nonneg w595136.le _) (hK0.trans hK)) hMp
          (rpow_nonneg w646646.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg w595136.le _))

theorem w752589 : w916261 := by
  intro m l C P R s t w998263 hCoeff w394798 w683739 w661867 w634210 w201916 w313618 w147258 w742125 w863199 w064394
    r k n W L M f G θ B w124573 hG hθ hB
  have hA : (w801238 C P R t r k n : ℝ) ≤ (w869483 m l C P R t r k n : ℝ) := by
    have h : w801238 C P R t r k n ≤ w869483 m l C P R t r k n := by
      unfold w869483
      omega
    exact_mod_cast h
  have w821411 : (w047993 m l C P n : ℝ) ≤ (w869483 m l C P R t r k n : ℝ) := by
    have h : w047993 m l C P n ≤ w869483 m l C P R t r k n := by
      unfold w869483
      omega
    exact_mod_cast h
  refine ⟨fun Q hQ => ?_, fun w417284 => ?_⟩
  · rw [hB]
    exact w594237 w998263 hCoeff w683739 w313618 w147258 w742125 w863199 w064394 r k n rfl _ hA
      W L M f G θ w124573 hG hθ Q hQ
  · obtain ⟨Ω, w976298⟩ := w320375 L
    refine ⟨Ω, w976298, fun q hq j hj w573381 => ?_⟩
    rw [hB]
    exact w951399 w998263 hCoeff w394798 w683739 w661867 w634210 w201916 w313618 w147258 n rfl _ w821411
      W L M f G θ w124573 hG hθ Ω w976298 q hq w417284 j hj w573381

end w387988
