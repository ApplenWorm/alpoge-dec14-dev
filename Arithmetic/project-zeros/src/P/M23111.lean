module

public import P.M22798
public import P.M97387
public import P.M52114
public import P.M10674
public import P.M98452
public import P.M12532
public import P.M08896
public import P.M06866
public import P.M66618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w799719 {u : ℝ} (hu : 3 ≤ u) :
    u ^ 4 * (2 * (⌈u⌉₊ : ℝ) * u / u ^ 4) ^ ⌈u⌉₊ ≤ (Real.exp (-u) * u ^ 6) ^ 2 := by
  set k := ⌈u⌉₊ with hk
  have hu0 : 0 < u := by linarith
  have hku : u ≤ k := Nat.le_ceil u
  have w578897 : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have w441559 : Real.exp 2 ≤ 7.39 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have w061741 := Real.exp_pos 2
  set v := 2 * (k : ℝ) * u / u ^ 4 * Real.exp 2 with w573381
  have w961853 : 0 ≤ v := by positivity
  have hvu : v * u ^ 2 = 2 * k * Real.exp 2 / u := by
    rw [w573381]
    field_simp
  have w685512 : v * u ^ 2 ≤ 20 := by
    rw [hvu, div_le_iff₀ hu0]
    nlinarith
  have hsplit : 2 * (k : ℝ) * u / u ^ 4 = v * Real.exp (-2) := by
    rw [w573381, mul_assoc (2 * (k : ℝ) * u / u ^ 4), ← Real.exp_add]
    norm_num
  have w182117 : v ^ k ≤ u ^ 8 := by
    by_cases w739633 : 20 ≤ u ^ 2
    · have hv1 : v ≤ 1 := by nlinarith
      exact (pow_le_one₀ w961853 hv1).trans (one_le_pow₀ (by linarith))
    · push_neg at w739633
      have w150750 : u ≤ 5 := by nlinarith
      have w810295 : k ≤ 5 := Nat.ceil_le.2 (by exact_mod_cast w150750)
      have w004267 : 0 ≤ u ^ 2 - 9 := by nlinarith
      have w411760 : v ≤ u := by nlinarith [mul_nonneg w961853 w004267]
      exact (pow_le_pow_left₀ w961853 w411760 k).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have w703382 : Real.exp (-2) ^ k ≤ Real.exp (-2 * u) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hrhs : (Real.exp (-u) * u ^ 6) ^ 2 = Real.exp (-2 * u) * u ^ 12 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hsplit, mul_pow, hrhs]
  have w393283 : 0 ≤ v ^ k := pow_nonneg w961853 k
  have he0 : 0 ≤ Real.exp (-2) ^ k := pow_nonneg (Real.exp_pos _).le k
  have w265392 : 0 ≤ u ^ 4 := by positivity
  calc u ^ 4 * (v ^ k * Real.exp (-2) ^ k) ≤ u ^ 4 * (u ^ 8 * Real.exp (-2 * u)) := by gcongr
    _ = Real.exp (-2 * u) * u ^ 12 := by ring

theorem w389047 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) (hm : (Fintype.card w.D : ℝ) * m * Real.log sc.Y ≤ sc.T ^ (1 / 4 : ℝ))
    (w009678 : 2 ≤ c) :
    w682062 w.toExt (√sc.T) ((sc.e + Real.exp (-(sc.T ^ (1 / 4 : ℝ)))) * sc.T ^ 2) (R.w293067 a q X) := by
  classical
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have he0 := sc.w126749
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg w404670.le _
  have w265392 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  obtain ⟨-, hIn, hn⟩ := w774467.v075138 ha
  obtain ⟨-, -, w892596⟩ := w774467.w777609 R ha hq hX
  obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists _ w892596 (by norm_num)
  rw [hn] at hQ
  have hSp : P ∈ w.w467740 := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  obtain ⟨E, hE⟩ := w774467.w763269 hc ha hq hX P hP
  have w904687 : w369767 (fun o i => E i o) := by convert hE.1
  have hd : dist (w.v040221 P (R.w293067 a q X)) (w.v886128.v896483 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ sc.e :=
    hQ E (w883580.Field.v690086.w564933.w390263 w hE (show sc.τ / 4 ≤ sc.τ by linarith [sc.w282656]))
  obtain ⟨-, -, g, -, -, w408410⟩ := id ha
  have hst : ∀ i : Unit × (L ≃ₐ[ℚ] L), w849085 m (a i.2) := fun i => (w408410 i.2).1
  have hnm := w.v886128.w555798 P h7 hst (ϱ := 1) (fun i μ _ => (w408410 i.2).2.2 0 μ) w904687
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) ≤ Fintype.card w.D := by
    have h := w802017.w554542 (w := w)
    rw [Finset.card_univ] at h
    rw [Fintype.card_prod, Fintype.card_unit, one_mul]
    exact_mod_cast h
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have w569273 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have w011886 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.w694196 P hP).2
  have hsq : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg m)) w011886 w569273 (by positivity)) hm
  have hσ : w225675 (w.v886128.v896483 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ √u := by
    refine hnm.trans ?_
    rw [NNReal.coe_one, one_mul]
    exact Real.sqrt_le_sqrt hsq
  have hsub : w523772 (w.v886128.v896483 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) := by
    rw [w.v886128.w762173 P h7]
    exact w883580.Field.v690086.w788763 _ fun k => Cone.w533841 (w.v886128.sys P h7) hst w904687 k
  set x := w.v886128.v896483 P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E with hx
  set a0 : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with w189117
  have w870350 : (a0 : ℝ) = √sc.T := rfl
  have ha0 : 0 < a0 := by
    rw [← NNReal.coe_pos, w870350]
    exact Real.sqrt_pos.2 w404670
  have w578897 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := hsub.w386026 hσ ha0 w578897
  rw [w870350, Real.sq_sqrt w404670.le, Real.sq_sqrt hu0, ← w265392] at h1
  have h2 := h1.trans (w799719 hu3)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have htail : dist x (x.v311397 a0) ≤ Real.exp (-u) * u ^ 6 := by
    nlinarith [dist_nonneg (x := x) (y := x.v311397 a0)]
  set y := R.w293067 a q X with hy
  have w451795 : dist y (y.v311397 a0) = dist (w.v040221 P y) ((w.v040221 P y).v311397 a0) := by
    have h1 := w560912.w387374 a0 y
    have h2 := w560912.w387374 a0 (w.v040221 P y)
    rw [w.w529982 hSp] at h2
    have hsq : dist y (y.v311397 a0) ^ 2 = dist (w.v040221 P y) ((w.v040221 P y).v311397 a0) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.v311397 a0)
    have d2 := dist_nonneg (x := w.v040221 P y) (y := (w.v040221 P y).v311397 a0)
    apply le_antisymm <;> nlinarith
  have hl : dist (x.v311397 a0) ((w.v040221 P y).v311397 a0) ≤ sc.e := by
    have := (w560912.w743507 a0).dist_le_mul x (w.v040221 P y)
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans ((dist_comm x (w.v040221 P y)).trans_le hd)
  have w409173 : dist y (y.v311397 a0) ≤ 2 * sc.e + Real.exp (-u) * u ^ 6 := by
    rw [w451795]
    calc dist (w.v040221 P y) ((w.v040221 P y).v311397 a0)
        ≤ dist (w.v040221 P y) x + dist x (x.v311397 a0) + dist (x.v311397 a0) ((w.v040221 P y).v311397 a0) :=
          dist_triangle4 _ _ _ _
      _ ≤ sc.e + Real.exp (-u) * u ^ 6 + sc.e := by gcongr
      _ = 2 * sc.e + Real.exp (-u) * u ^ 6 := by ring
  refine ⟨y.v311397 a0, w199992 a0 y, w409173.trans ?_⟩
  rw [← w265392]
  have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have w911930 : 1 ≤ u ^ 6 := one_le_pow₀ (by linarith)
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have w927355 : 9 * u ^ 6 ≤ u ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu0 6)
    linarith
  have w376869 : sc.e * (9 * u ^ 6) ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left w927355 he0.le
  have w004267 : sc.e * 1 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_left w911930 he0.le
  have w754179 : Real.exp (-u) * u ^ 6 ≤ Real.exp (-u) * u ^ 8 := mul_le_mul_of_nonneg_left (by linarith) hx0
  have w478989 : (u ^ 4) ^ 2 = u ^ 8 := by ring
  rw [w478989]
  linarith

theorem w600950 {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : Loc Z) (hH : H Z ≤ sc.T ^ (1 / 4 : ℝ))
    (he : Real.exp (-(sc.T ^ (1 / 4 : ℝ))) ≤ sc.e) :
    w682062 w.toExt (√sc.T) (sc.e * sc.T ^ 2) (w851296 w.W Z) := by
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg w404670.le _
  have w265392 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  have w691000 := w761826 (W := w.W) w512847
  have hσ : w225675 (w851296 w.W Z) ≤ √u := by
    have h2 : w225675 (w851296 w.W Z) ^ 2 ≤ u := by rw [w691000]; exact hH
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)
  set a : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with ha
  have w870350 : (a : ℝ) = √sc.T := rfl
  have ha0 : 0 < a := by
    rw [← NNReal.coe_pos, w870350]
    exact Real.sqrt_pos.2 w404670
  have w578897 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := (w432732 (W := w.W) w512847).w386026 hσ ha0 w578897
  rw [w870350, Real.sq_sqrt w404670.le, Real.sq_sqrt hu0, ← w265392] at h1
  have h2 := h1.trans (w799719 hu3)
  have hd := dist_nonneg (x := w851296 w.W Z) (y := (w851296 w.W Z).v311397 a)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have hfin : Real.exp (-u) * u ^ 6 ≤ sc.e * sc.T ^ 2 := by
    rw [← w265392]
    have w470346 : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have w911673 : Real.exp (-u) * u ^ 6 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_right he (by positivity)
    have w376869 : sc.e * u ^ 6 ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left w470346 sc.w126749.le
    have hsq : (u ^ 4) ^ 2 = u ^ 8 := by ring
    rw [hsq]
    linarith
  refine ⟨(w851296 w.W Z).v311397 a, w199992 a _, ?_⟩
  nlinarith

theorem w996571 {ρ ρ' o o' : ℝ} {y z : w.W.M.F} (hy : w682062 w.toExt ρ o y) (hz : w682062 w.toExt ρ' o' z) :
    w682062 w.toExt (ρ + ρ') (o + o') (y ⊞₂ z) := by
  obtain ⟨y', w907117, w590547⟩ := hy
  obtain ⟨z', w382807, w775185⟩ := hz
  exact ⟨y' ⊞₂ z', w907117.box w382807, (w933315 y z y' z').trans (add_le_add w590547 w775185)⟩

theorem w429746 {ρ o : ℝ} {y : w.W.M.F} {κ : ℝ≥0} (hκ : κ ≤ 1) (hy : w682062 w.toExt ρ o y) :
    w682062 w.toExt ρ o (κ • y) := by
  obtain ⟨y', w907117, w590547⟩ := hy
  have hm1 : v296260 (w.W.M.Sub Unit) = 1 := w.W.mass
  have hρ : 0 ≤ ρ := w907117.v827238 hm1
  refine ⟨κ • y', (w907117.smul κ).mono ?_, ?_⟩
  · have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    nlinarith [κ.coe_nonneg]
  · rw [w903466.v039638]
    have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    have hd := dist_nonneg (x := y) (y := y')
    nlinarith [κ.coe_nonneg]

end w920300.v476373
