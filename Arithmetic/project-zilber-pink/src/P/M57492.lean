import P.M32133

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open Polynomial

variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem w538570 (Y : ℕ) : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
theorem w488775.add {x y : ℝ} {a : ℕ} (h : w488775 x a) (h' : w488775 y a) : w488775 (x + y) (a + 1) :=
  ⟨add_nonneg h.1 h'.1, by rw [pow_succ]; linarith [h.2, h'.2]⟩
theorem w488775.mono {x : ℝ} {a b : ℕ} (h : w488775 x a) (l : a ≤ b) : w488775 x b := ⟨h.1, h.le l⟩
theorem w488775.v376620 {m Y : ℕ} (h : m ≤ 2 ^ Y) : w488775 m Y := ⟨by positivity, by exact_mod_cast h⟩

theorem w239502 {N : ℤ} (hN : N ≠ 0) {a : L} (h : N * a ∈ w377109 T) : a ∈ w377109 T := by
  have := mul_mem (w058158 T (N : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hN)] at this
theorem w818435 {N : ℕ} (hN : 0 < N) {a : L} (h : N * a ∈ w377109 T) : a ∈ w377109 T :=
  w239502 (N := N) (by omega) (by simpa using h)

theorem v570682 {A : Subring L} (φ : A →+* ℂ) {N : ℕ} (hN : 0 < N) {a : L} (ha : a ∈ A) :
    ‖val φ a‖ ≤ ‖val φ (N * a)‖ := by
  rw [v939105 φ (natCast_mem _ N) ha, v009364, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hN)

theorem v563462 {b : τ → L} {N D E : ℕ} {B W : ℝ} (hN : 0 < N) (hW : 1 ≤ W) (hb : ∀ i, w357067 T (N * b i) E W) {a : L}
    (h1 : ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (b i) ≤ γ) → O.valuation a ≤ γ ^ D)
    (h2 : w265480 (w377109 T) b a D B) : w357067 T ((N ^ D : ℕ) * a) (E * D) (N ^ D * (B * W ^ D)) := by
  have ha : ((N ^ D : ℕ) : L) * a ∈ w455416 T := w034976.2 fun O hO => by
    have vp : 0 < O.valuation N := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hN.ne'))
    have := h1 O _ ((one_le_inv₀ vp).2 (w868482 _ N)) fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ vp, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (w034976.1 (hb i).1 O hO)
    rw [← O.valuation_le_one_iff, Nat.cast_pow, map_mul, map_pow]
    exact (mul_le_mul' le_rfl this).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ vp.ne', one_pow])
  refine ⟨ha, fun φ ρ r1 r2 => ?_⟩
  have := h2 φ (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ r1)) fun i =>
    (v570682 φ hN (w818435 hN (hb i).w564880)).trans ((hb i).2 φ ρ r1 r2)
  rw [v939105 φ (natCast_mem _ _) (w818435 (pow_pos hN D) (w727165 ha)), v009364, norm_mul, Complex.norm_natCast,
    Nat.cast_pow, mul_assoc, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem w076788 {ν : ℤ} (hν : ν ≠ 0) {V : L} {c : ℕ → L} {d D : ℕ} {B : ℝ} (hB : 1 ≤ B) (hc : ∀ k, w357067 T (c k) D B)
    (h : ∑ k ∈ Finset.range d, c k * V ^ k + ν * V ^ d = 0) : w357067 T (ν.natAbs * V) D (ν.natAbs * (d * B)) := by
  have n0 : (ν : L) ≠ 0 := Int.cast_ne_zero.2 hν
  have h1 : ν * V ∈ w455416 T := w034976.2 fun O hO => by
    rcases O.mem_or_inv_mem V with l | l
    · exact mul_mem (intCast_mem _ _) l
    by_cases w105420 : V = 0
    · simp [w105420]
    obtain rfl | ⟨m, rfl⟩ := d.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, d = m + 1)
    · simp [hν] at h
    have e : ν * V = -∑ k ∈ Finset.range (m + 1), c k * V⁻¹ ^ (m - k) := by
      apply mul_right_cancel₀ (pow_ne_zero m w105420)
      rw [mul_assoc, ← pow_succ', ← neg_eq_of_add_eq_zero_right h, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [Nat.add_sub_cancel_left, inv_pow]; field_simp; ring
    rw [e]; exact neg_mem (sum_mem fun k _ => mul_mem (w034976.1 (hc k).1 O hO) (pow_mem l _))
  have hV := w239502 hν (w727165 h1)
  refine ⟨?_, fun φ ρ r1 r2 => ?_⟩
  · rw [Nat.cast_natAbs]
    rcases abs_choice ν with e | e <;> rw [e]
    exacts [h1, by simpa using neg_mem h1]
  have n1 : (ν : ℂ) ≠ 0 := Int.cast_ne_zero.2 hν
  have := congrArg (val φ) h
  rw [v767216, v854966 φ (sum_mem fun k _ => mul_mem (hc k).w564880 (pow_mem hV k)) (mul_mem (intCast_mem _ _) (pow_mem hV d)),
    v082918 φ _ fun k _ => mul_mem (hc k).w564880 (pow_mem hV k), v939105 φ (intCast_mem _ _) (pow_mem hV d)] at this
  simp only [v939105 φ (hc _).w564880 (pow_mem hV _), v855644 φ hV, v245946] at this
  have hb := w997405 (x := val φ V) (c := fun k => (ν : ℂ)⁻¹ * val φ (c k)) (n := d) hB (one_le_pow₀ r1 (n := D)) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left this]; field_simp; ring) fun k hk => by
      have : (1 : ℝ) ≤ ‖(ν : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hν
      rw [norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ this)).trans (((hc k).2 φ ρ r1 r2).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ r1) (by omega)) (by linarith)))
  rw [v939105 φ (natCast_mem _ _) hV, v009364, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem w859817 {F : Type} [Field F] (c : τ → ℕ) (P : MvPolynomial τ ℤ) (b : τ → F) (V : F) :
    (MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (c i : ℤ)) * X) P :
      (MvPolynomial τ ℤ)[X]).eval₂ (w059768 b) V = MvPolynomial.aeval (fun i => b i + c i * V) P := by
  refine (MvPolynomial.map_aeval _ (eval₂RingHom (w059768 b) V) P).trans ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

theorem v791119 (p1 : w047994) [Fintype τ] {b : τ → L} {c : τ → ℕ} {N X d : ℕ} {ν : ℤ} {Q : (MvPolynomial τ ℤ)[X]} {V z : L}
    (hX : 2 ≤ X) (hN : 0 < N) (hN' : N ≤ 2 ^ X) (hb : ∀ i, w357067 T (N * b i) X (2 ^ X)) (hc : ∀ i, c i ≤ X) (hν : ν ≠ 0)
    (d0 : 0 < d) (dX : d ≤ X) (hd : Q.natDegree = d) (hl : Q.coeff d = MvPolynomial.C ν)
    (hQ : ∀ k, w418758 (Q.coeff k) X (2 ^ X)) (hz : w357067 T z X (2 ^ X)) (e : Q.eval₂ (w059768 b) V = z) :
    ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (8 * (X * X)) ∧ ∀ i, w357067 T (N' * (b i + c i * V)) (8 * (X * X)) (2 ^ (8 * (X * X))) := by
  have w351761 : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX
  have bN := w488775.v376620 hN'
  have w469344 : w488775 ν.natAbs X := ⟨by positivity, by
    have := (hl ▸ hQ d) 0 1 le_rfl (by simp)
    simpa [Nat.cast_natAbs] using this⟩
  have s1 : ∀ k, w357067 T ((N ^ X : ℕ) * w059768 b (Q.coeff k)) (X * X) (2 ^ (3 * (X * X))) := fun k =>
    (v563462 hN (w538570 X) hb (fun O γ g1 g2 => w746376 g1 g2 (p1 _ _ _ _ (hQ k)).1) fun φ ρ r1 r2 => by
      rw [w576856, w921950 φ fun i => w818435 hN (hb i).w564880]; exact hQ k _ ρ r1 r2).mono le_rfl
      (((bN.pow le_rfl).mul ((w488775.w504903 X).mul ((w488775.w504903 X).pow le_rfl))).le (by omega))
  have s2 : w357067 T ((N ^ X : ℕ) * z) (X * X) (2 ^ (3 * (X * X))) := ((w357067.natCast _).mul hz).mono (by omega) (by
    rw [Nat.cast_pow]; exact ((bN.pow le_rfl).mul (w488775.w504903 X)).le (by omega))
  have w624511 := w076788 (T := T) (ν := ν * (N ^ X : ℕ)) (mul_ne_zero hν (by positivity)) (V := V) (d := d) (D := X * X)
    (c := fun k => (N ^ X : ℕ) * w059768 b (Q.coeff k) - if k = 0 then (N ^ X : ℕ) * z else 0) (w538570 (3 * (X * X) + 1))
    (fun k => ((s1 k).v121055 (B' := 2 ^ (3 * (X * X))) (by split_ifs; exacts [s2, w357067.v665726 (by positivity)])).mono le_rfl
      ((w488775.w504903 _).add (w488775.w504903 _)).2) (by
      rw [eval₂_eq_sum_range, hd, Finset.sum_range_succ, hl] at e
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, d0, if_true,
        mul_assoc, ← Finset.mul_sum]
      rw [← e]; simp; ring)
  set n := (ν * (N ^ X : ℕ)).natAbs
  have w791763 : w488775 n (X + X * X) := by
    rw [show n = ν.natAbs * N ^ X by simp [n, Int.natAbs_mul, Int.natAbs_pow], Nat.cast_mul, Nat.cast_pow]
    exact w469344.mul (bN.pow le_rfl)
  refine ⟨n * N, Nat.mul_pos (Int.natAbs_pos.2 (mul_ne_zero hν (by positivity))) hN, by
    exact_mod_cast (w791763.mul bN).le (b := 8 * (X * X)) (by omega), fun i => ?_⟩
  have := ((((w357067.natCast n).mul (hb i)).mono (D' := 0 + 0 + X * X) (by omega) le_rfl).add
    (((w357067.natCast N).mul (w357067.natCast (c i))).mul w624511)).mono (D' := 8 * (X * X)) (by omega)
    ((((w791763.mul (w488775.w504903 X)).mono (b := 7 * (X * X)) (by omega)).add (((bN.mul (w488775.v284890 (hc i))).mul
      (w791763.mul ((w488775.v284890 dX).mul (w488775.w504903 _)))).mono (by omega))).le (b := 8 * (X * X)) (by omega))
  convert this using 1
  push_cast; ring

theorem w545415 {ξ : τ → L} {A : IntermediateField ℚ L} (h : A ≤ v436134 ξ) :
    Module.finrank A (IntermediateField.adjoin A (Set.range ξ)) = A.relfinrank (v436134 ξ) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, IntermediateField.extendScalars_adjoin]

theorem w768924 {ξ b : τ → L} {c : τ → ℕ} {A : IntermediateField ℚ L} (h : A ≤ v436134 ξ) {V : L} (hV : V ∈ v436134 ξ)
    (hb : ∀ i, b i ∈ A) (e : ∀ i, ξ i = b i + c i * V) {p : L[X]} (p0 : p ≠ 0) (hp : ∀ k, p.coeff k ∈ A)
    (hr : p.eval V = 0) : A.relfinrank (v436134 ξ) ≤ p.natDegree := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap A L) p).1 ((lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hp k⟩, rfl⟩)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [eval_map_algebraMap] at hr
  have e' : IntermediateField.extendScalars h = IntermediateField.adjoin A {V} := by
    refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.2 hV)
    rw [IntermediateField.extendScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [e]
    exact add_mem (IntermediateField.algebraMap_mem _ (⟨_, hb i⟩ : A))
      (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ V))
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, e', natDegree_map,
    IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral ⟨q, q0, hr⟩)]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hr) q0

theorem w063855 {A : IntermediateField ℚ L} (h : ∀ i, T i ∈ A) : v436134 T ≤ A :=
  IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h)

theorem w320139 {A B : IntermediateField ℚ L} [Algebra.IsAlgebraic A L]
    (h : A ≤ (algebraicClosure B L).restrictScalars ℚ) : Algebra.IsAlgebraic B L :=
  ⟨fun a => IsIntegral.isAlgebraic ((w912447 (algebraMap B L)).2 fun O hO =>
    (w912447 (algebraMap A L)).1 (Algebra.IsIntegral.isIntegral (R := A) a) O fun x =>
      (w912447 (algebraMap B L)).1 (mem_algebraicClosure_iff'.1 (h x.2)) O hO)⟩

theorem w340776 [Finite σ] {T' : σ → L} (hT : IsTranscendenceBasis ℚ T) (h : ∀ i, T i ∈ w377109 T') :
    IsTranscendenceBasis ℚ T' := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (v436134 T') L := w320139 (A := v436134 T) (w063855 fun i => mem_algebraicClosure_iff'.2
    ((w912447 (algebraMap (v436134 T') L)).2 fun O hO => w160371.1 (h i) O (fun i => hO ⟨_, w176578 T' i⟩)
      fun q => hO ⟨_, SubfieldClass.ratCast_mem _ q⟩))
  have := (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ T' hT.cardinalMk_eq_trdeg.le

theorem w583832 (p1 : w047994) (sh : w113473) (h3 : w478572) (w911673 : w009958) (w396678 : w725296) : w197067 := by
  intro m C
  let w427552 : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let w953869 : ℕ → ℕ := fun X => 8 * (w427552 X * w427552 X)
  obtain ⟨c, hc⟩ : w497977 fun X => 4 * (w953869 X * X) + 4 * (X * w427552 X) + 4 * w427552 X := by
    have w351761 := w497977.v011996.mul w497977.v011996
    have w427540 : w497977 w427552 := (((((w351761.add (w497977.const 2)).mul w351761).add ((w497977.v011996.add (w497977.const 1)).mul w497977.v011996)).add w351761).add
      w497977.v011996).add (w497977.const 3)
    exact (((w497977.const 4).mul (((w497977.const 8).mul (w427540.mul w427540)).mul w497977.v011996)).add ((w497977.const 4).mul (w497977.v011996.mul w427540))).add
      ((w497977.const 4).mul w427540)
  obtain ⟨C', w396678⟩ := w396678 m (c * (C + 1))
  refine ⟨C' * c, ?_⟩
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, w517237, w390683, w763171, M⟩ := w396678 F S P hP
  have hc : 4 * (w953869 X * X) + 4 * (X * w427552 X) + 4 * w427552 X ≤ X ^ c := hc X (by omega)
  have w689860 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left w763171 c
  have hA : w427552 X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : w953869 X = 8 * (w427552 X * w427552 X) := rfl
  generalize w427552 X = A at *
  have := M.basis.isAlgebraic_field
  choose w413139 w601798 w659517 using M.poly
  have w714578 : ∀ i, ξ i ∈ w377109 T := fun i => w818435 M.pos (M.hs i).w564880
  have : FiniteDimensional (v436134 T) (IntermediateField.adjoin (v436134 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : v957260 T (N * ξ i₀) ≤ X := (w827130 (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (v436134 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, w855738, w603763⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have w603763 : ∀ k, w418758 (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (w603763 X _ (w538570 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((w488775.v224196 X).pow dg).2
  have w400965 : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) w855738
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.w362701, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), v767216])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval w413139 f) = w059768 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [w659517]; rfl
  have bN := w488775.v376620 M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, w137746⟩ : ∃ Q, w418758 Q (X ^ c) (2 ^ X ^ c) ∧ w059768 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have w114542 : ∀ n : ℤ, n.natAbs = N → w418758 (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (w418758.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval w413139 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((w114542 _ (by simp)).mul (w418758.v078602 _ fun k hk =>
        ((w603763 (k + 1)).comp (w538570 X) w601798).mul ((((w114542 _ (by simp)).mul (w418758.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((w488775.w504903 X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((w488775.w504903 X).mul ((w488775.v284890 (Finset.card_range X).le).mul (((w488775.w504903 _).mul ((w488775.w504903 X).pow le_rfl)).mul
        (w488775.w504903 _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (w059768 T) (N * ξ i₀) = 0 := by rw [← eval_map, w855738, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have w106151 := w603763 0
  generalize p.coeff 0 = G at w400965 w137746 w106151
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => w400965 (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ w106151 : w418758 (MvPolynomial.C g) _ _).mono le_rfl ((w488775.w504903 _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) w137746
      rw [hg, v939105 ev (w714578 _) (w713358 _ w714578 Q), w921950 ev w714578] at this
      simpa [M.w362701] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, w095620, he, w087246, w105579, w358612⟩ := sh _ G w400965
  have w327731 := (p1 _ _ _ _ w106151).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have w352859 : ∀ j, w418758 (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), w418758 (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((w418758.C _).mul (w418758.X k)).mono (by omega) (by simpa using (w488775.v284890 ((he i).2.trans (Nat.succ_le_succ w327731))).2)
    exact Fin.cases (w106151.mono (by omega) ((w488775.w504903 _).le (by omega))) fun j =>
      ((this _ _).v121055 (this _ _)).mono le_rfl (((w488775.w504903 _).add (w488775.w504903 _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => w059768 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have w951878 := w859817 e G b (T 0 / e 0)
  simp only [← eT] at w951878
  change _ = T' 0 at w951878
  obtain ⟨N', n0, n1, w570428⟩ := v791119 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using w357067.v665726 (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (w357067.v910903 (T := T') j.succ).mono (by omega) (w538570 A))
    (fun i => (he i).2.trans (by omega)) w095620 (Nat.pos_of_ne_zero d0) (by omega) w087246 w105579 (fun k => (w358612 _ _ w106151 k).mono
      (by omega) (by
        have := (((w488775.v284890 (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (w488775.w504903 ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((w357067.v910903 0).mono (by omega) (w538570 A)) w951878
  simp only [← eT, ← hB] at n1 w570428
  have w878625 : ∀ i, T i ∈ w377109 T' := fun i => w818435 n0 (w570428 i).w564880
  have eA : w377109 T' = w377109 T := le_antisymm
    (fun a ha => w160371.2 fun O h1 h2 => w160371.1 ha O (fun j => w713358 O h1 _) h2)
    fun a ha => w160371.2 fun O h1 h2 => w160371.1 ha O (fun j => w160371.1 (w878625 j) O h1 h2) h2
  have bs := w340776 M.basis w878625
  obtain ⟨w521630, w000881⟩ : ∃ w521630 : w377109 T' →+* F, ∀ a, val w521630 a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have w456038 : v436134 T' ≤ v436134 T := w063855 fun j => w713358 _ (w176578 T) _
  have w475049 : v436134 T ≤ v436134 ξ := w063855 fun j => w659517 j ▸ w713358 _ (w176578 ξ) _
  have w892533 : ∀ i, b i ∈ v436134 T' := Fin.cases (zero_mem _) fun j => div_mem (w176578 T' _) (natCast_mem _ _)
  have bN' := w488775.v376620 n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, w521630, N' ^ X * N, w517237, by omega, w689860, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (w000881 _).trans (M.w362701 i), fun j => ⟨_, ((w352859 j).comp (w538570 X) w601798).mono (by omega)
      (((w488775.w504903 A).mul ((w488775.w504903 X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, w137746⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (v563462 n0 (w538570 _) w570428 ((w911673 _ L T M.basis _ X _ (w538570 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((w488775.w504903 X).mul ((w488775.w504903 _).pow le_rfl))).le (by omega))
  · have r1 := w768924 w456038 (div_mem (w176578 T 0) (natCast_mem _ (e 0))) w892533 eT (p := map (w059768 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, w105579, coeff_C_of_ne_zero d0] at this
        simp [w095620] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (w713358 _ w892533 _) (by split_ifs; exacts [w176578 T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans w951878).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [w545415 w475049] at r2
    rw [w545415 (w456038.trans w475049), ← IntermediateField.relfinrank_mul_relfinrank w456038 w475049, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (w087246.trans_le w327731)))).trans (by omega)
  · have w617143 : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at w617143
    have := M.indep _ ((sf.comp (w538570 A) w352859).mono (by omega) (((w488775.w504903 _).mul ((w488775.w504903 A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [w000881]
      simp only [T', w576856, w921950 ev (w113124 T)])
    refine w297603 bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)

end w810138.w250134
