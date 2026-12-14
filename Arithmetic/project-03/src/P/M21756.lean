module
public import P.M13119

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

open MeasureTheory Set

private lemma w310529 {P : ℝ} (hP : 0 < P) (k : ℤ) {c : ℂ}
    (hc : c * P = 2 * Real.pi * I * k) :
    ∫ x in Icc (0 : ℝ) P, exp (c * x) = if k = 0 then (P : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hP.le]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  split_ifs with hk
  · subst hk
    have hc0 : c = 0 := by simpa [hP'] using hc
    simp [hc0]
  · have hc0 : c ≠ 0 := by
      rintro rfl
      have : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
        have := Real.pi_pos.ne'
        simp [hk, I_ne_zero, this]
      exact this (by simpa using hc.symm)
    rw [integral_exp_mul_complex hc0, hc]
    have h1 : exp (2 * Real.pi * I * k) = 1 := by
      rw [show (2 : ℂ) * Real.pi * I * k = k * (2 * Real.pi * I) by ring]
      exact exp_int_mul_two_pi_mul_I k
    simp [h1]

private def w691622 (M : ℕ) (k : ℤ) (n : w574215 g → ℤ) (v : ℝ × (w574215 g → ℝ)) : ℂ :=
  exp (k * I * v.1) * ∏ p, exp (2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p)

private def w462071 (M : ℕ) (n : w574215 g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * ∑ p, (n p : ℂ) * (w733444 g p * I) / (M : ℂ) ^ 2)

private lemma w474711 (M : ℕ) (k : ℤ) (n : w574215 g → ℤ) :
    Continuous (w691622 M k n) := by
  unfold w691622
  fun_prop

private lemma w427512 (M : ℕ) (k : ℤ) (n : w574215 g → ℤ) (v : ℝ × (w574215 g → ℝ)) :
    ‖w691622 M k n v‖ = 1 := by
  simp only [w691622, norm_mul, norm_prod]
  have h1 : ‖exp (k * I * v.1)‖ = 1 := by
    rw [show (k : ℂ) * I * v.1 = ((k * v.1 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [show 2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p = ((2 * Real.pi * n p / M ^ 2 * v.2 p : ℝ) : ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

private lemma w525268 (M : ℕ) (k : ℤ) (n : w574215 g → ℤ) : w691622 M k n 0 = 1 := by
  simp [w691622]

private lemma w443950 : Continuous (w544374 (g := g)) := by
  refine continuous_pi fun t => ?_
  cases t with
  | none => simp only [w544374, Option.elim]; fun_prop
  | some p => simp only [w544374, Option.elim]; fun_prop

private lemma w694516 (M d d₀ : ℕ) (m m₀ : w574215 g → ℤ)
    (v : ℝ × (w574215 g → ℝ)) :
    w410844 M d m (w544374 v) * exp (-(d₀ * v.1 * I)) *
        exp (-(2 * Real.pi * I * ∑ p, (m₀ p : ℂ) * (v.2 p + w733444 g p * I) / (M : ℂ) ^ 2)) =
      w462071 M (m - m₀) * w691622 M ((d : ℤ) - d₀) (m - m₀) v := by
  simp only [w410844, w544374, w462071, w691622, Option.elim, ← exp_nat_mul, ← exp_sum,
    ← exp_add]
  congr 1
  have hs : ∑ p, (m p : ℂ) * (v.2 p + w733444 g p * I) / (M : ℂ) ^ 2 -
      ∑ p, (m₀ p : ℂ) * (v.2 p + w733444 g p * I) / (M : ℂ) ^ 2 =
      ∑ p, ((m - m₀) p : ℂ) * (w733444 g p * I) / (M : ℂ) ^ 2 +
        ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have ht : ∑ p, 2 * Real.pi * I * ((m - m₀) p : ℂ) / (M : ℂ) ^ 2 * v.2 p =
      2 * Real.pi * I * ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ht]
  push_cast
  linear_combination (2 * Real.pi * I) * hs

private lemma w788481 {M : ℕ} (hM : 0 < M) (d d₀ : ℕ) (m m₀ : w574215 g → ℤ) :
    ∫ v in Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : w574215 g → ℝ) (fun _ => (M : ℝ) ^ 2),
        w691622 M ((d : ℤ) - d₀) (m - m₀) v =
      if d = d₀ ∧ m = m₀ then ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (w574215 g)) : ℝ) : ℂ)
      else 0 := by
  simp only [w691622]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun θ : ℝ => exp ((((d : ℤ) - d₀ : ℤ) : ℂ) * I * θ))
    (fun X : w574215 g → ℝ => ∏ p, exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * X p)),
    ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun p (x : ℝ) => exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x))]
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 := w310529 (P := 2 * Real.pi) (by positivity) ((d : ℤ) - d₀)
    (c := (((d : ℤ) - d₀ : ℤ) : ℂ) * I) (by push_cast; ring)
  have h2 : ∀ p, ∫ x in Icc (0 : ℝ) ((M : ℝ) ^ 2), exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x) =
      if (m - m₀) p = 0 then (((M : ℝ) ^ 2 : ℝ) : ℂ) else 0 := fun p =>
    w310529 hP _ (by push_cast; field_simp)
  simp only [Pi.zero_apply]
  rw [h1]
  simp_rw [h2]
  rw [Fintype.prod_ite_zero]
  by_cases hd : d = d₀
  · by_cases hm : m = m₀
    · subst hd hm
      simp [Finset.prod_const, pow_mul]
    · have : ¬ ∀ i, (m - m₀) i = 0 := fun h => hm (funext fun i => sub_eq_zero.mp (h i))
      simp only [this, hm, and_false, ↓reduceIte, mul_zero]
  · have : ¬ ((d : ℤ) - d₀ = 0) := by omega
    simp [this, hd]

private lemma w908134 (M : ℕ) : w462071 (g := g) M 0 = 1 := by
  simp [w462071]

theorem w445112 {M : ℕ} (hM : 0 < M) {F : w034115 g} {I : Type} {d : I → ℕ}
    {m : I → w574215 g → ℤ} {a : I → ℂ} (hm : ∀ i, w249429 (m i))
    (hfin : ∀ D B : ℕ, {i | d i ≤ D ∧ w474517 (m i) ≤ B}.Finite)
    (hF : ∀ x : w144373 g, HasSum (fun i => a i * w410844 M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * w410844 M (d i) (m i) x.1‖) (d₀ : ℕ) (m₀ : w574215 g → ℤ) :
    w852991 M d₀ m₀ F = ∑' i, if d i = d₀ ∧ m i = m₀ then a i else 0 := by
  classical
  set B : Set (ℝ × (w574215 g → ℝ)) :=
    Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : w574215 g → ℝ) (fun _ => (M : ℝ) ^ 2) with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  set w : I → ℂ := fun i => a i * w462071 M (m i - m₀) with hw
  set φ : I → ℝ × (w574215 g → ℝ) → ℂ := fun i => w691622 M ((d i : ℤ) - d₀) (m i - m₀) with hφ
  have hint : ∀ v, w321496 M d₀ m₀ F v = ∑' i, w i * φ i v := by
    intro v
    have w573381 := (hF ⟨w544374 v, w518813 v⟩).1.tsum_eq
    simp only [w321496]
    rw [show w999892.v973109 F (w544374 v) = F.1 ⟨w544374 v, w518813 v⟩ from
      w999892.w748008 F ⟨_, w518813 v⟩, ← w573381, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun i => ?_
    simp only [hw, hφ]
    rw [mul_assoc (a i) (w462071 M (m i - m₀)), ← w694516]
    ring
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℂ, ∀ i, w i = a i * w410844 M (d i) (m i) (w544374 0) * K0 := by
    refine ⟨exp (-(d₀ * ((0 : ℝ × (w574215 g → ℝ)).1 : ℂ) * Complex.I)) *
      exp (-(2 * Real.pi * Complex.I * ∑ p, (m₀ p : ℂ) *
        (((0 : ℝ × (w574215 g → ℝ)).2 p : ℂ) + w733444 g p * Complex.I) / (M : ℂ) ^ 2)), fun i => ?_⟩
    have := w694516 M (d i) d₀ (m i) m₀ 0
    rw [w525268, mul_one] at this
    simp only [hw]
    rw [← this]
    ring
  have hws : Summable fun i => ‖w i‖ := by
    refine ((hF ⟨w544374 0, w518813 0⟩).2.mul_right ‖K0‖).congr fun i => ?_
    rw [hK0 i, norm_mul (a i * _)]
  set s := Function.support w with hs
  have w890153 : s.Countable := hws.of_norm.countable_support
  have : Countable s := w890153.to_subtype
  have hsub : ∀ v, ∑' j : s, w j * φ j v = ∑' i, w i * φ i v := fun v =>
    tsum_subtype_eq_of_support_subset (f := fun i => w i * φ i v) (Function.support_mul_subset_left _ _)
  have hInt : ∀ j : s, Integrable (fun v => w j * φ j v) (volume.restrict B) := fun j =>
    (continuous_const.mul (w474711 _ _ _)).continuousOn.integrableOn_compact hBc
  have w105017 : Summable fun j : s => ∫ v in B, ‖w j * φ j v‖ := by
    refine ((hws.subtype s).mul_left (volume.real B)).congr fun j => ?_
    simp [hφ, w427512, integral_const]
  have hN : ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (w574215 g)) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (w574215 g)) := by positivity
    exact_mod_cast this.ne'
  have hS : (fun i => if d i = d₀ ∧ m i = m₀ then a i else 0).support ⊆ s := by
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    simp [hs, hw, hi.1.2, w908134, hi.2]
  rw [show w852991 M d₀ m₀ F = ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (w574215 g)) : ℝ) : ℂ)⁻¹ *
      ∫ v in B, w321496 M d₀ m₀ F v from rfl]
  simp_rw [hint, ← hsub]
  rw [← integral_tsum_of_summable_integral_norm hInt w105017, ← tsum_mul_left,
    ← tsum_subtype_eq_of_support_subset hS]
  refine tsum_congr fun j => ?_
  have hj := w788481 hM (d j) d₀ (m j) m₀
  rw [← hB] at hj
  rw [integral_const_mul, hφ]
  simp only
  rw [hj]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    simp only [hw, h2, sub_self, w908134]
    field_simp
  · simp

theorem w395818.w266385 {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : w034115 g}
    (hF : w395818 L M F) (d : ℕ) (m : w574215 g → ℤ) : w852991 M d m F ∈ L := by
  classical
  obtain ⟨J, d', m', a, w073567, hm, hfin, hF'⟩ := hF
  rw [w445112 hM hm hfin hF' d m]
  have w596599 := hfin d (w474517 m).toNat
  rw [tsum_eq_sum (s := w596599.toFinset) fun i hi => ?_]
  · exact Subfield.sum_mem _ fun i _ => by
      split_ifs
      exacts [w073567 i, L.zero_mem]
  · simp only [Set.Finite.mem_toFinset] at hi
    simp only [ite_eq_right_iff, and_imp]
    rintro h1 rfl
    exact absurd ⟨h1.le, Int.self_le_toNat _⟩ hi

theorem w395818.w601093 {L : Subfield ℂ} {M : ℕ} (hM : 0 < M)
    {F : w034115 g} (hF : w395818 L M F) (d : ℕ) {m : w574215 g → ℤ} (hm : ¬ w249429 m) :
    w852991 M d m F = 0 := by
  obtain ⟨J, d', m', a, -, hm', hfin, hF'⟩ := hF
  rw [w445112 hM hm' hfin hF' d m]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  simp only [ite_eq_right_iff, and_imp]
  rintro - rfl
  exact absurd (hm' i) hm

theorem w395818.w495841 {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : w034115 g}
    (hF : w395818 L M F) (x : w144373 g) :
    HasSum (fun q : ℕ × (w574215 g → ℤ) => w852991 M q.1 q.2 F * w410844 M q.1 q.2 x.1) (F.1 x) ∧
      Summable fun q : ℕ × (w574215 g → ℤ) => ‖w852991 M q.1 q.2 F * w410844 M q.1 q.2 x.1‖ := by
  classical
  obtain ⟨J, d, m, a, -, hm, hfin, hF'⟩ := hF
  set φ : J → ℕ × (w574215 g → ℤ) := fun i => (d i, m i) with hφ
  set f : J → ℂ := fun i => a i * w410844 M (d i) (m i) x.1 with hf
  have hsum : Summable fun i => ‖f i‖ := (hF' x).2
  have w423081 : ∀ q : ℕ × (w574215 g → ℤ),
      ∑' b : φ ⁻¹' {q}, f b = w852991 M q.1 q.2 F * w410844 M q.1 q.2 x.1 := by
    intro q
    have hq : ∀ b : φ ⁻¹' {q}, d b = q.1 ∧ m b = q.2 := fun b => Prod.ext_iff.mp b.2
    calc ∑' b : φ ⁻¹' {q}, f b = ∑' b : φ ⁻¹' {q}, a b * w410844 M q.1 q.2 x.1 :=
          tsum_congr fun b => by
            show a b * w410844 M (d b) (m b) x.1 = _
            rw [(hq b).1, (hq b).2]
      _ = ∑' i, (φ ⁻¹' {q}).indicator (fun i => a i * w410844 M q.1 q.2 x.1) i :=
          tsum_subtype (φ ⁻¹' {q}) (fun i => a i * w410844 M q.1 q.2 x.1)
      _ = ∑' i, (if d i = q.1 ∧ m i = q.2 then a i else 0) * w410844 M q.1 q.2 x.1 := by
          refine tsum_congr fun i => ?_
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, hφ, Prod.ext_iff]
          split_ifs <;> simp
      _ = _ := by rw [w445112 hM hm hfin hF' q.1 q.2, tsum_mul_right]
  have h1 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, f b) (F.1 x) := (hF' x).1.tsum_fiberwise φ
  have h2 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, ‖f b‖) (∑' i, ‖f i‖) := hsum.hasSum.tsum_fiberwise φ
  refine ⟨by simpa only [w423081] using h1, ?_⟩
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) h2.summable
  rw [← w423081 q]
  exact norm_tsum_le_tsum_norm (hsum.subtype _)

theorem w395818.w315538 {M : ℕ} (hM : 0 < M) {F : w034115 g} (hF : w395818 ⊤ M F)
    (h : ∀ d m, w852991 M d m F = 0) : F = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  have hx := (hF.w495841 hM x).1
  simp only [h, zero_mul] at hx
  rw [hx.unique hasSum_zero]
  rfl

end w439130.w611278
