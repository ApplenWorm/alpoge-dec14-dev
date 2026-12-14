import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w809471

lemma w573633 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma w698957 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := w573633 w m
  have hn := w573633 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma w187608 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (v220501 t).map f = v220501 (f t) := by
  simp [v220501, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma v638606 (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma w707343 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (w573381 : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have w710418 : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have w095233 : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have w669565 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra w713276
  have w714513 : O.valuation (t : L) < 1 := lt_of_le_of_ne w669565 w713276
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) w714513
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) w573381
  rw [w095233, h2] at h3
  exact lt_irrefl _ h3

lemma w039015 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma v578396 {a ap K C0 B L w603763 : ℝ} (hap : ap = max a 0) (w536522 : 0 ≤ w603763)
    (hps : w603763 ≤ K + 3 * L) (w619423 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (w800715 : 3 * L - C0 ≤ a * w603763 + B) : False := by
  have w185276 : 0 ≤ ap := hap ▸ le_max_right _ _
  have w694113 : a * w603763 ≤ ap * (K + 3 * L) :=
    calc a * w603763 ≤ ap * w603763 := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) w536522
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps w185276
  nlinarith


lemma w535738 (q : ℚ) : algebraMap ℚ ℚ⸨X⸩ q = HahnSeries.single 0 q := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_apply]

lemma w695992 (q : ℚ) :
    LaurentSeries.derivative ℚ (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, w535738]
  simp only [HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single, HahnSeries.coeff_one]
  rcases lt_trichotomy n 0 with h | h | h
  · have h2 : n + 1 ≠ 1 := by omega
    by_cases h0 : n + 1 = 0
    · simp [h0, h.ne]
    · simp [h0, h2, h.ne]
  · subst h; simp
  · have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 ≠ 1 := by omega
    simp [h1, h2, h.ne']

lemma w634476 {z : ℚ⸨X⸩} (h0 : z.coeff 0 ≠ 0) (hn : ∀ n < 0, z.coeff n = 0) :
    z ≠ 0 ∧ z.order = 0 := by
  have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  refine ⟨hz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  by_contra hlt
  exact hz (HahnSeries.coeff_order_eq_zero.1 (hn _ (lt_of_not_ge hlt)))

lemma w784091 {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q).order = 0 ∧ (algebraMap ℚ ℚ⸨X⸩ q).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q).coeff n = if n = 0 then q else 0 := by
    intro n; rw [w535738, HahnSeries.coeff_single]; convert rfl
  have h := w634476 (z := algebraMap ℚ ℚ⸨X⸩ q) (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma w773984 {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1 ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).order = 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff n =
      (if n = 0 then q else 0) + if n = 1 then 1 else 0 := by
    intro n
    rw [w535738, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    convert rfl
  have h := w634476 (z := algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1)
    (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne, show n ≠ 1 by omega])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma w207090 {u v : ℚ⸨X⸩} (hu : u ≠ 0) (w573381 : v ≠ 0) (hu0 : u.order = 0)
    (w961853 : v.order = 0) :
    u * v ≠ 0 ∧ (u * v).order = 0 ∧ (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  have h : u.leadingCoeff * v.leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hu) (HahnSeries.leadingCoeff_ne_zero.2 w573381)
  have hc := HahnSeries.coeff_mul_order_add_order u v
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hu0, w961853, add_zero] at hc
  exact ⟨mul_ne_zero hu w573381, by rw [HahnSeries.order_mul_of_ne_zero h, hu0, w961853, add_zero], hc⟩

lemma w214546 {u v : ℚ⸨X⸩} (hu : u ≠ 0) (w573381 : v ≠ 0) (hu0 : u.order = 0)
    (w961853 : v.order = 0) :
    u / v ≠ 0 ∧ (u / v).order = 0 ∧ (u / v).coeff 0 = u.coeff 0 / v.coeff 0 := by
  have hw : u / v ≠ 0 := div_ne_zero hu w573381
  have e : u / v * v = u := div_mul_cancel₀ u w573381
  have ho : (u / v).order = 0 := by
    have h : (u / v).leadingCoeff * v.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hw) (HahnSeries.leadingCoeff_ne_zero.2 w573381)
    have := HahnSeries.order_mul_of_ne_zero h
    rw [e, hu0, w961853, add_zero] at this
    exact this.symm
  have hc := (w207090 hw w573381 ho w961853).2.2
  rw [e] at hc
  have hv1 : v.coeff 0 ≠ 0 := fun h => w573381 (HahnSeries.coeff_order_eq_zero.1 (by rw [w961853]; exact h))
  refine ⟨hw, ho, ?_⟩
  rw [hc, mul_div_cancel_right₀ _ hv1]

lemma w977720 {G : ℚ[X]} (h : G.Separable) (r : ℚ) : w405588 r G := by
  obtain ⟨u, v, huv⟩ := h
  unfold w405588
  rw [Ideal.mem_span_pair]
  exact ⟨C r * u, C r * v, by rw [mul_assoc, mul_assoc, ← mul_add, huv, mul_one]⟩

lemma w627083 (e : w625153) (loc : w865998) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ}
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (hg : w782387 ℚ K g) (hs : ∃ s, (j s).order = 1) (G p : ℚ[X]) (x y : K)
    (a : ℚ) (w537968 : j x = algebraMap ℚ _ a + HahnSeries.single 1 1) (hy : y ≠ 0)
    (hyx : y ^ 2 = aeval x G) (hG : v407544 2 G) (hp : p.natDegree ≤ 1) :
    w183589 1 (w801563 j) (j (aeval x p / y)) := by
  apply loc ℚ K g j hg hs
  intro O hO
  obtain ⟨w109557, hD0⟩ := e.leibniz ℚ
  let _ : Algebra K ℚ⸨X⸩ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℚ⸨X⸩ := ⟨fun r k m => by
    change j (r • k) * m = r • (j k * m)
    rw [w541206.w075639, Algebra.smul_def, map_mul, j.commutes, mul_assoc]⟩
  have hj : ∀ z, algebraMap K ℚ⸨X⸩ z = j z := fun z => rfl
  let D : Derivation ℚ K ℚ⸨X⸩ := w109557.compAlgebraMap K
  have hD : ∀ f, D f = LaurentSeries.derivative ℚ (j f) := fun f => hD0 (j f)
  have hsep := (e.reverse ℚ ℚ 2 G hG).1
  obtain ⟨a1, w350689, w747348, hb1, u, hu, v, w573381, -, -, h⟩ := e.w621108 ℚ K ℚ⸨X⸩ D O 2 G p 1 x y hO
    (by rw [hG.2.2.1]) (by omega) (w977720 hG.2.1 1) (w977720 hsep 1) hy hyx
  have h' : j (aeval x p / y) = j a1 * LaurentSeries.derivative ℚ (j u) +
      j w747348 * LaurentSeries.derivative ℚ (j v) := by
    rw [hD, hD, hD, w537968, w695992, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at h
    simpa [hj] using h
  rw [h']
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨a1, w350689, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨w747348, hb1, v, w573381, rfl⟩)

def w266308 {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    Derivation ℤ L L where
  toFun := d
  map_add' := d.map_add
  map_smul' n a := map_zsmul d n a
  map_one_eq_zero' := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    show d 1 = 0
    linear_combination -h
  leibniz' a b := by simp [hd, smul_eq_mul]

lemma w215112 {R : ℕ} (w726387 : ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (v220501 t) →
        w611105 O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → w611105 O D x y (R / y * D x)))
    {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (O : ValuationSubring L)
    (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0) (hyx : y ^ 2 = aeval x (v220501 t)) :
    (∃ u ∈ Subfield.closure {x, y}, O.valuation (R * x / y * d x) ≤ O.valuation (d u / u)) ∧
      (O.valuation t = 1 → ∃ u ∈ Subfield.closure {x, y},
        O.valuation (R / y * d x) ≤ O.valuation (d u / u)) :=
  w726387 t L (w266308 d hd) O x y ht hy hyx

lemma w828616 {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] (j : K →ₐ[ℚ] L) (x : K)
    (P : ℤ[X]) : j (aeval x P) = aeval (j x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  refine (Polynomial.hom_eval₂ P (algebraMap ℤ K) j.toRingHom x).trans ?_
  congr 1
  exact RingHom.ext_int _ _

lemma w191399 (e : w625153) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : w782387 ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) :
    Subfield.closure {j x, j y} ≤ Subfield.closure (w801563 j : Set ℚ⸨X⸩) := by
  have key : ∀ f : K, j f ∈ Subfield.closure (w801563 j : Set ℚ⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (e.w658876 ℚ K g j hg hs).2.2 f
    have h1 : j c ∈ w801563 j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ w801563 j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have e1 : j f = j (c * f) / j c := by
      rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero j).2 hc0)]
    rw [e1]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  rw [Subfield.closure_le]
  rintro z (rfl | rfl)
  · exact key x
  · exact key y

lemma v950772 (e : w625153) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : w782387 ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) (η : ℚ⸨X⸩)
    (v : AbsoluteValue ℚ ℝ)
    (h : ∀ O : ValuationSubring ℚ⸨X⸩, (∀ a, algebraMap ℚ ℚ⸨X⸩ a ∈ O ↔ v a ≤ 1) →
      ∃ u ∈ Subfield.closure {j x, j y},
        O.valuation η ≤ O.valuation (LaurentSeries.derivative ℚ u / u)) :
    w947869 1 (w801563 j) η v := by
  intro O hO
  obtain ⟨u, hu, hle⟩ := h O hO
  exact ⟨u, w191399 e j hg hs x y hu, by rwa [pow_one]⟩

lemma v356439 {O : ValuationSubring ℚ⸨X⸩} {v : AbsoluteValue ℚ ℝ}
    (hO : ∀ q, algebraMap ℚ ℚ⸨X⸩ q ∈ O ↔ v q ≤ 1) {q : ℚ} (hq : q ≠ 0) (h : v q < 1) :
    O.valuation (algebraMap ℚ ℚ⸨X⸩ q) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : O.valuation (algebraMap ℚ ℚ⸨X⸩ q⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hc
  have h2 := (hO q⁻¹).1 ((O.valuation_le_one_iff _).1 h1)
  rw [map_inv₀] at h2
  have w573381 : 0 < v q := v.pos hq
  have := (inv_le_one₀ w573381).1 h2
  linarith

end w809471

theorem w798865 : w671102 := by
  intro e loc w309038 law two cof n hn a ha b B hF
  obtain ⟨R, w221876, w726387⟩ := e.w032481
  obtain ⟨c, t₀, hc0, w749115⟩ := e.w226420
  obtain ⟨w109557, hD0⟩ := e.leibniz ℚ
  have hg2 : 2 ≤ 2 * n + 1 - n.gcd 4 := by
    have := Nat.gcd_le_left 4 hn
    omega
  set g := 2 * n + 1 - n.gcd 4 with hg
  set ap := max a 0 with hap
  have w781299 : ap < 1 := max_lt ha one_pos
  have w185276 : 0 ≤ ap := le_max_right _ _
  set K0 : ℝ := Real.log (small g) + Real.log 6 + Real.log n with hK0
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 + Real.log n with w819175
  have w698251 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K0 + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨s, hsj⟩ : ∃ s : ℕ, s = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ s := ⟨_, rfl⟩
  have w268762 : s < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have w098222 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have w846707 : t₀ ≤ t := by omega
  have w270896 : Real.log t = s * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have w619423 : C0 + ap * K0 + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [w270896]
    have : (j₁ : ℝ) ≤ s := by rw [hsj]; push_cast; linarith
    nlinarith
  have w245098 : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow s (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨-, habs, w062291, w244452⟩ := e.w970774 t a' w098222 rfl
  have w351318 : (13 : ℚ) ≤ t := by exact_mod_cast w098222
  have w916769 : a' ≠ 0 := by
    rw [ha']
    exact div_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))
  have w336114 : a' - 1 ≠ 0 := fun h => by rw [h, abs_zero] at w062291; norm_num at w062291
  obtain ⟨K, _, _, x, y, j, w128421, hyx, ⟨w537968, hyo, hyc, w917417⟩, w795580, hgen, w418967⟩ :=
    cof n t a' hn w098222 rfl
  have hs1 : ∃ s, (j s).order = 1 := ⟨x - algebraMap ℚ K a', by
    rw [map_sub, w537968, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyc
    exact w917417 hyc.symm
  have w772966 : j y ≠ 0 := (map_ne_zero j).2 hy0
  set G : ℚ[X] := (v220501 (t : ℤ)).map (Int.castRingHom ℚ) with hG
  have w112793 : G = v220501 (t : ℚ) := by rw [hG, w809471.w187608]; simp
  have w864562 : v407544 2 G := by
    rw [w112793]
    refine (e.w297097 ℚ (t : ℚ) (by norm_num)).1 ?_
    have h1 : (0 : ℚ) < t := by linarith
    have h2 : (0 : ℚ) < t + 1 := by linarith
    have h3 : (0 : ℚ) < 3 * t - 1 := by linarith
    have h4 : (0 : ℚ) < t - 3 := by linarith
    exact (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne'
  have w222539 : y ^ 2 = aeval x G := by
    rw [hyx, hG, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  obtain ⟨hA, w926297⟩ := e.w776098 ℚ K g j (by omega) hgen hs1
  have w797223 : (13 : ℤ) ≤ t := by exact_mod_cast w098222
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have w646646 : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have w332802 : 0 < small g := Nat.factorial_pos _
  have w187728 : (n : ℤ) * ((small g : ℤ) * M) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (mul_ne_zero (by exact_mod_cast w332802.ne') w646646.ne')
  obtain ⟨S, hS, hS0, w886785⟩ := e.w360184 ℚ _ w187728
  have hS' : ∀ w ∉ S, w060234 g (w801563 j) w.1 := by
    intro w hw
    obtain ⟨hwn, w220781⟩ := w809471.w698957 w n _ (hS w hw)
    obtain ⟨w387345, w777156⟩ := w809471.w698957 w (small g) M w220781
    have w157548 : 78 ∣ small g := by
      unfold small
      refine Nat.dvd_factorial (by norm_num) ?_
      calc 78 ≤ 10 ^ 4 := by norm_num
        _ ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small g : ℤ) := by exact_mod_cast w157548
    have w480449 := w387345
    rw [hq] at w387345
    have w804777 := (w809471.w698957 w 78 q w387345).1
    have w713144 := w809471.w698957 w 6 13 (by norm_num at w804777 ⊢; exact w804777)
    have w038255 : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := w713144.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have w596092 : w (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3)))
        = 1 := by
      have w727708 : (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3))) =
          ((6 : ℤ) : ℚ) * ((n : ℤ) : ℚ) * ((((t : ℕ) : ℤ) : ℚ) * ((M : ℤ) : ℚ)) := by
        rw [hM]; push_cast; ring
      rw [w727708, map_mul, map_mul, map_mul, w713144.1, hwn, w038255, w777156]; norm_num
    rw [Int.cast_natCast] at w480449
    exact w926297 w w480449 (w418967 w w596092)
  have w092569 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) (w801563 j) S hA hS' 1 one_pos
  set sc : ℚ := (t : ℚ) / (c * n) with w890153
  have w697155 : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have w160907 : (0 : ℚ) < n := by exact_mod_cast hn
  have w863007 : sc ≠ 0 := (div_pos (by linarith) (mul_pos w697155 w160907)).ne'
  set p0 : ℚ[X] := C sc * (X - 1) with hp0
  set θ := j (aeval x (C (R : ℚ)) / y) with hθ
  set θ' := j (aeval x (C (R : ℚ) * X) / y) with w425588
  set w512593 := j (aeval x p0 / y) with w458178
  have w191147 : θ = algebraMap ℚ ℚ⸨X⸩ R / j y := by
    rw [hθ, map_div₀, aeval_C, AlgHom.commutes]
  have w387360 : θ' = algebraMap ℚ ℚ⸨X⸩ R * j x / j y := by
    rw [w425588, map_div₀, map_mul, aeval_C, aeval_X, map_mul, AlgHom.commutes]
  have w345358 : w512593 = algebraMap ℚ ℚ⸨X⸩ sc *
      (algebraMap ℚ ℚ⸨X⸩ (a' - 1) + HahnSeries.single 1 1) / j y := by
    rw [w458178, hp0, map_div₀, map_mul, aeval_C, map_sub, aeval_X, map_one, map_mul,
      AlgHom.commutes, map_sub, map_one, w537968, (algebraMap ℚ ℚ⸨X⸩).map_sub a' 1,
      (algebraMap ℚ ℚ⸨X⸩).map_one]
    ring
  obtain ⟨hR1, w043364, w870891⟩ := w809471.w784091 (q := (R : ℚ)) (by exact_mod_cast w221876)
  obtain ⟨hx1, hx2, hx3⟩ := w809471.w773984 w916769
  obtain ⟨w922698, hz2, hz3⟩ := w809471.w773984 w336114
  obtain ⟨w497691, w088121, w523035⟩ := w809471.w784091 w863007
  have w946125 : θ.coeff 0 = R / w128421 := by
    rw [w191147, (w809471.w214546 hR1 w772966 w043364 hyo).2.2, w870891, hyc]
  have w652376 : θ'.coeff 0 = R * a' / w128421 := by
    obtain ⟨m1, w066881, w894543⟩ := w809471.w207090 hR1 hx1 w043364 hx2
    rw [w387360, w537968, (w809471.w214546 m1 w772966 w066881 hyo).2.2, w894543, w870891, hx3, hyc]
  have w855561 : w512593.coeff 0 = sc * (a' - 1) / w128421 := by
    obtain ⟨m1, w066881, w894543⟩ := w809471.w207090 w497691 w922698 w088121 hz2
    rw [w345358, (w809471.w214546 m1 w772966 w066881 hyo).2.2, w894543, w523035, hz3, hyc]
  have w545513 : w512593.coeff 0 ≠ 0 := by
    rw [w855561]; exact div_ne_zero (mul_ne_zero w863007 w336114) w917417
  have w618899 : ∀ p : ℚ[X], p.natDegree ≤ 1 → w183589 1 (w801563 j) (j (aeval x p / y)) :=
    fun p hp => w809471.w627083 e loc j hgen hs1 G p x y a' w537968 hy0 w222539 w864562 hp
  have w475523 : ∀ σ : ℚ →+* ℂ, w681354 1 (w801563 j) w512593 σ := by
    intro σ
    refine w309038 ℚ K g G p0 x y a' w128421 j σ hgen ⟨w537968, hyo, hyc, w917417⟩ w222539 ?_
    have hps : p0.map σ = C ((n : ℂ)⁻¹) * (C ((t : ℂ) / c) * (X - 1)) := by
      rw [hp0, w890153, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, map_div₀, map_mul, map_natCast, map_natCast, map_natCast,
        ← mul_assoc, ← C_mul]
      congr 2
      ring
    have w391614 : G.map σ = v220501 (t : ℂ) := by
      rw [w112793, w809471.w187608, map_natCast]
    rw [w795580, hps, w391614, law.1 _ _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))]
    have h1 : ‖(n : ℂ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      rw [enorm_inv (by exact_mod_cast hn.ne'), enorm_eq_nnnorm, Complex.nnnorm_natCast,
        ENNReal.coe_natCast]
    have h2 : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    calc _ = 4 * v296260 (C ((t : ℂ) / c) * (X - 1)) (v220501 (t : ℂ)) *
          ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ 2 := by rw [h1]; push_cast; ring
      _ ≤ 1 := by rw [h2, one_pow, mul_one]; exact w749115 t w846707
  let w396367 : ℚ⸨X⸩ →+ ℚ⸨X⸩ := (LaurentSeries.derivative ℚ).toAddMonoidHom
  have w223204 : ∀ u v : ℚ⸨X⸩, w396367 (u * v) = u * w396367 v + v * w396367 u := by
    intro u v
    have := w109557.leibniz u v
    rw [hD0, hD0, hD0, smul_eq_mul, smul_eq_mul] at this
    exact this
  have w798677 : w396367 (j x) = 1 := by rw [w537968]; exact w809471.w695992 a'
  have hint : ∀ v : FinitePlace ℚ, (v a' < 1 → w947869 1 (w801563 j) θ v.1) ∧
      w947869 1 (w801563 j) θ' v.1 := by
    intro v
    refine ⟨fun w573381 => w809471.v950772 e j hgen hs1 x y θ v.1 fun O hO => ?_,
      w809471.v950772 e j hgen hs1 x y θ' v.1 fun O hO => ?_⟩
    · have hl := (w809471.w215112 w726387 w396367 w223204 O (t : ℤ) (j x) (j y) w245098 w772966
        (by rw [← map_pow, hyx, w809471.w828616])).2
        (w809471.w707343 O t w098222 a' rfl (w809471.v356439 hO w916769 w573381))
      rw [w798677, mul_one] at hl
      rw [w191147, map_natCast]
      exact hl
    · have hl := (w809471.w215112 w726387 w396367 w223204 O (t : ℤ) (j x) (j y) w245098 w772966
        (by rw [← map_pow, hyx, w809471.w828616])).1
      rw [w798677, mul_one] at hl
      rw [w387360, map_natCast]
      exact hl
  have hb := two ℚ (w801563 j) (fun _ => w512593) θ θ' w128421 a' R _ w917417 w221876
    (fun v => ⟨w618899 p0 (by rw [hp0]; compute_degree!), w545513, fun σ _ => w475523 σ⟩)
    (w618899 _ (by compute_degree!)) (w618899 _ (by compute_degree!)) w946125 w652376 hint w092569
  have w370142 : w512593.coeff 0 * w128421 = sc * (a' - 1) := by rw [w855561, div_mul_cancel₀ _ w917417]
  simp only [w370142, Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr,
    Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique,
    w809471.v638606, Rat.infinitePlace_apply] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have w733085 : (13 : ℝ) ≤ t := by exact_mod_cast w098222
  have w462619 : (0 : ℝ) < t := by linarith only [w733085]
  have w796523 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c + Real.log n) ≤
      Real.log ((|sc * (a' - 1)| : ℚ) : ℝ) := by
    have w376869 : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 w062291
    have hx : (t : ℝ) / (8 * c * n) ≤ ((|sc * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|sc * (a' - 1)| : ℚ) = sc * |a' - 1| by
        rw [abs_mul, abs_of_pos (by rw [w890153]; positivity : (0 : ℚ) < sc)]]
      push_cast at w376869 ⊢
      rw [w890153]
      push_cast
      calc (t : ℝ) / (8 * c * n) = t / (c * n) * (1 / 8) := by field_simp
        _ ≤ t / (c * n) * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div w462619.ne' (by positivity), Real.log_mul (by positivity) hnR.ne',
      Real.log_mul (by norm_num) hc.ne'] at this
  have w048101 : (0 : ℝ) < small g := by exact_mod_cast w332802
  obtain ⟨w523992, w519254⟩ := w809471.w039015 w733085
  have hnn : (((n : ℤ) * ((small g : ℤ) * M) : ℤ) : ℝ) =
      (n : ℝ) * ((small g : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3))) := by
    rw [hM]; push_cast; ring
  have hps : w563039 (S : Set (FinitePlace ℚ)) ≤ K0 + 3 * Real.log t := by
    have h := w886785
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnn,
      abs_of_pos (mul_pos hnR (mul_pos w048101 w523992)), Real.log_mul hnR.ne' (mul_pos w048101 w523992).ne',
      Real.log_mul w048101.ne' w523992.ne'] at h
    rw [hK0]; linarith only [h, w519254]
  rw [w796523, sub_zero] at hb
  exact w809471.v578396 hap hS0 hps w619423
    (by linarith only [hb, w244452, hlg, w819175])

end w439130.w705092.w113691
