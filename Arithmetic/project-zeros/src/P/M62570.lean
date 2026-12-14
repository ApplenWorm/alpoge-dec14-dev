module

public import P.M26907
public import P.M52753
public import P.M77177
public import P.M77629
public import P.M60014
public import P.M09991
public import P.M66853

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w717963

theorem w041887 {u v : ℝ} (w573381 : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem w029662 {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

end w920300.w717963

namespace w920300

open MeasureTheory
open w883580 w883580.Field w357961 w357961.w080701 w357961.w080701.w063112 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w497097.w872034 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ v : R.supp → Fin w231743.I → w541013.w556548 L, (∀ p b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v p b)) →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149) +
          ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149) ≤
        w231743.a₀ * w231743.x ^ 5 * Real.sqrt w231743.I := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c2, w009678⟩ := w117123.v620471 (L := L) β₀ A a K₀ Q cH
  refine ⟨max 4 c2, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  have w148024 : 4 ≤ w402844 := le_trans (le_max_left _ _) w380836
  obtain ⟨w838305, hx2⟩ := w009678 w402844 (le_trans (le_max_right _ _) w380836) w908345 w066321 c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have w110546 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have w579870 : (0 : ℝ) ≤ d := by linarith
  obtain ⟨w465394, w076856⟩ : ∃ w465394 : ℝ, w465394 = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨w752523, w019127⟩ : ∃ w752523 : ℝ,
      w752523 = 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := ⟨_, rfl⟩
  obtain ⟨w862646, -, hx3⟩ := w717963.w595661 d (max 1 w465394) (max 1 w752523) (Real.log K₀) w110546
    (le_max_left _ _) (le_max_left _ _) (Real.log_natCast_nonneg K₀)
  refine ⟨max (max w838305 w862646) 16, fun w231743 R hx v w573381 X w698149 w073787 => ?_⟩
  haveI := w231743.w107780
  have w548431 : w838305 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have w236513 : w862646 ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have w874153 : (16 : ℝ) ≤ w231743.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, w901459, -⟩ := hx2 w231743 R w548431
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have w232948 : 0 ≤ Real.log w231743.x := Real.log_nonneg hx1
  have w203942 : 0 < Real.log w231743.x := Real.log_pos (by linarith)
  have w246520 : Real.log w231743.x ≤ w231743.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.w146648 R.w931760
  have hT : (100 : ℝ) ≤ w231743.sc.T := w231743.sc.w487912
  have w236722 : w231743.sc.T ≤ w231743.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have w633068 : w231743.sc.T ≤ w231743.h := le_trans w236722 w231743.w370779.w712866
  have hh : 0 < w231743.h := by linarith
  have w646872 : w231743.h ≤ w231743.h * w231743.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have w898231 : w231743.h ≤ w231743.sc.lo :=
    le_trans w646872 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) w231743.w370779.w406919)
  have w206306 : (1 : ℝ) ≤ w231743.sc.lo := by linarith
  have ha0 : 0 < w231743.a₀ := by show 0 < w231743.h * w231743.x; exact mul_pos hh hx0
  have w330824 : (w231743.w246276 : ℝ) ≤ w231743.x * Real.log w231743.x ^ 2 + 1 := by
    unfold w177254.w246276; exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have w254087 : 1 ≤ w231743.w246276 := by unfold w177254.w246276; exact Nat.ceil_pos.mpr (mul_pos hx0 (pow_pos w203942 2))
  have w164249 : (1 : ℝ) ≤ w231743.w246276 := by exact_mod_cast w254087
  have w975906 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
  have w550909 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have w400209 : 1 ≤ w465394 := by
    have ha := R.w128842
    have w702812 : (1 : ℝ) ≤ cH := by exact_mod_cast R.w146648
    rw [w076856]; nlinarith
  have hxq : w231743.x ≤ (R.q₀ : ℝ) :=
    calc w231743.x = w231743.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ w231743.x ^ w465394 := Real.rpow_le_rpow_of_exponent_le hx1 w400209
      _ ≤ R.q₀ := by rw [w076856]; exact R.w313123
  have w603552 : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le w975906]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have w881253 : 0 ≤ Real.log R.q₀ := by linarith
  have w608108 : Real.log R.q₀ ≤ Real.log 2 + max 1 w465394 * Real.log w231743.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * w231743.x ^ w465394) :=
      Real.log_le_log w975906 (by rw [w076856]; exact R.w993878)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have := mul_le_mul_of_nonneg_right (le_max_right 1 w465394) w232948
    linarith
  have w610489 : (100 : ℝ) ≤ R.Z := R.w472339
  have w683104 : 0 ≤ Real.log R.Z := Real.log_nonneg (by linarith)
  have w830244 : Real.log R.Z ≤ max 1 w752523 * Real.log w231743.x := by
    have h1 := Real.log_le_log (by linarith) R.w319990
    rw [Real.log_rpow hx0] at h1
    have h2 : (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * Real.log w231743.x ≤
        max 1 w752523 * Real.log w231743.x :=
      mul_le_mul_of_nonneg_right (by rw [← w019127]; exact le_max_right 1 w752523) w232948
    push_cast at h1 h2 ⊢
    linarith
  have w024811 : w231743.x * Real.log w231743.x ^ 2 ≤ R.Z := by
    have h3 : w231743.x * Real.log w231743.x ^ 2 ≤ w231743.x ^ 3 := by
      have : Real.log w231743.x ^ 2 ≤ w231743.x ^ 2 := pow_le_pow_left₀ w232948 w246520 2
      calc w231743.x * Real.log w231743.x ^ 2 ≤ w231743.x * w231743.x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
        _ = w231743.x ^ 3 := by ring
    have h4 : w231743.x ^ (3 : ℕ) ≤ w231743.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have := R.w128842
      push_cast
      linarith
    have h5 : w231743.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hx0 _).le (one_le_pow₀ w550909)) R.w357577
    linarith
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast R.w325845.pos
  have w950516 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have w741428 : Real.log (Q : ℝ) ≤ Real.log K₀ := Real.log_le_log w332728 (by exact_mod_cast R.w423972)
  have w751357 := hx3 w231743.x w236513 (Real.log R.q₀) (Real.log R.Z) w231743.w246276 (Real.log Q) w881253 w608108 w683104 w830244
    (Nat.cast_nonneg _) w330824 w950516 w741428
  have w033232 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n := by simp [w497097.q']
  have w492324 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have w049930 : (1 : ℝ) ≤ w231743.sc.lo ^ 3 := one_le_pow₀ w206306
  have w402867 : (R.q' : ℝ) * w231743.sc.lo ^ 3 ≤ w231743.q := by rw [w033232]; exact R.w488351
  have w579850 : (R.q' : ℝ) ≤ w231743.q := by nlinarith
  have w522255 : Real.log R.q' ≤ Real.log w231743.q := Real.log_le_log w492324 w579850
  have w142431 : Real.log w231743.q ≤ 2 * w231743.x ^ 2 := w231743.w141350
  have hN : (w231743.N : ℝ) ≤ w231743.I * w231743.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin w231743.N)))
      (t := (Finset.univ : Finset (Fin w231743.I))) (f := w231743.w683382) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (w231743.N : ℝ) = ∑ b : Fin w231743.I,
        (((Finset.univ.filter fun ν => w231743.w683382 ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin w231743.I, (((Finset.univ.filter fun ν => w231743.w683382 ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin w231743.I, w231743.x := Finset.sum_le_sum fun b _ => w231743.w335799 b
      _ = w231743.I * w231743.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.v958648 : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold w497097.v958648 w497097.w388437 w497097.w253013
    have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.w309291
    exact w672787 (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans w231743.w551512 (by norm_num))) w603552
  have hI0 : (0 : ℝ) ≤ w231743.I := Nat.cast_nonneg _
  have w585466 : (Fintype.card R.w558414 : ℝ) + w231743.I ≤ w231743.I * (w231743.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.w558414 = w231743.N + w231743.I * R.v958648 := by
      simp [w497097.w558414, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have w811978 : (Fintype.card w231743.w.D : ℝ) = d := by rw [hd, w953319.w320291 w231743.w.tov166225]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (w231743.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg w579870 (by linarith : (0 : ℝ) ≤ w231743.x + 3 * Real.log R.q₀ + 1); linarith
  have w619423 : ((Fintype.card R.w558414 : ℝ) + w231743.I) * (d * (2 * w231743.x ^ 2)) ≤ w231743.I * (w231743.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right w585466 (mul_nonneg w579870 (by positivity : (0 : ℝ) ≤ 2 * w231743.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.w558414 := Nat.cast_nonneg _
  have hUp : w369767 fun o => ((fun k => X k o), fun b => w698149 b o) := w073787
  have w623420 : w369767 (fun o b => w698149 b o) := w949131 (E := fun o k => X k o) hUp
  have w010870 : ∀ b, w369767 (w698149 b) := fun b => ((w834876 (E := fun b o => w698149 b o)).1 w623420).1 b
  let e : (R.w558414 → w778835 w231743.w.D w231743.q) × (Fin w231743.I → w778835 w231743.w.D R.q') ≃
      (R.w558414 → w778835 w231743.w.D w231743.q) × (Fin w231743.I → w778835 w231743.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + w909024 (w231743.w.v072991 1) w231743.q (-w136914 (w231743.w.v072991 1) (z.2 (R.w600635 k))), z.2)
      invFun := fun z => (fun k => z.1 k - w909024 (w231743.w.v072991 1) w231743.q (-w136914 (w231743.w.v072991 1) (z.2 (R.w600635 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have w494636 : w369767 (v908891 (fun o k => R.w521003 X w698149 k o) (fun o b => w698149 b o)) := w523873 hUp e
  have w767853 : w369767 (fun o k => R.w521003 X w698149 k o) := w812984 w494636
  have w442900 : w225675 (R.w350316 X w698149) ^ 2 = R.w141361 := by
    unfold w497097.w350316
    rw [w761826 w767853.1, w293663 w767853]
    unfold w497097.w141361
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have w488933 : R.w141361 ≤ w231743.I * (w231743.x ^ 2 * S) := by
    unfold w497097.w141361
    rw [w811978]
    have h1 := mul_le_mul_of_nonneg_left w142431 (mul_nonneg hP0 w579870)
    have h0 := mul_nonneg hI0 (mul_nonneg w579870 (by positivity : (0 : ℝ) ≤ 2 * w231743.x ^ 2))
    linarith
  have w786050 : w225675 (R.w350316 X w698149) ≤ Real.sqrt w231743.I * (w231743.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (w603083 (R.w350316 X w698149))]
    exact w717963.w029662 hI0 hx0.le (by rw [w442900]; exact w488933)
  have w990265 : w704569 (fun o => ((fun b => w909024 (w231743.w.v072991 1) (Q ^ R.r') (w231743.w.w623945 1 (w698149 b) o)),
      fun k => R.w521003 X w698149 k o)) (fun o => ((fun k => X k o), fun b => w698149 b o)) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have w755456 : ∀ b, w698149 b ω = w698149 b ω' := fun b => congrFun h2 b
    simp only [w497097.w521003, w883580.Field.v690086.w178017.w425505, w883580.Field.v690086.w178017.w623945, hX, w755456]
  have hL2 : Loc (fun o => ((fun b => w909024 (w231743.w.v072991 1) (Q ^ R.r') (w231743.w.w623945 1 (w698149 b) o)),
      fun k => R.w521003 X w698149 k o)) := by
    obtain ⟨I, hI⟩ := hUp.1
    exact ⟨I, fun ω ω' hω => w990265 ω ω' (hI hω)⟩
  have hcard : Real.log (Fintype.card ((R.w558414 → w778835 w231743.w.D w231743.q) × (Fin w231743.I → w778835 w231743.w.D R.q'))) =
      Fintype.card R.w558414 * (Fintype.card w231743.w.D * Real.log w231743.q) +
        w231743.I * (Fintype.card w231743.w.D * Real.log R.q') := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
    try ring
  have w312697 : w225675 (R.w367924 X w698149) ^ 2 ≤ w231743.I * (w231743.x ^ 2 * S) := by
    unfold w497097.w367924
    rw [w761826 hL2]
    refine le_trans (w899499 hUp.1 w990265) ?_
    rw [w293663 hUp, hcard, w811978]
    have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w142431 w579870) hP0
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w522255.trans w142431) w579870) hI0
    linarith only [e1, e2, w619423]
  have w392273 : w225675 (R.w367924 X w698149) ≤ Real.sqrt w231743.I * (w231743.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (w603083 (R.w367924 X w698149))]
    exact w717963.w029662 hI0 hx0.le w312697
  have hwt : ∀ p : v921748 L, 0 ≤ w231743.w.w866283 p := fun p => by
    simp only [Ext.w866283]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have w704251 : ∀ p ∈ R.w361913, (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    intro p hp
    have hK : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact h.2
    · have := R.w423972; omega
  have hmn : w231743.w246276 ≤ R.sc'.n := by rw [R.n'_eq]; unfold w177254.w246276; exact Nat.ceil_mono w024811
  obtain ⟨w583508, w528665⟩ : ∃ w583508 : ℝ, w583508 = Real.sqrt (d * w231743.w246276 * Real.log R.Z + 1) := ⟨_, rfl⟩
  have w096747 : 0 ≤ d * w231743.w246276 * Real.log R.Z + 1 := by
    exact add_nonneg (mul_nonneg (mul_nonneg w579870 (Nat.cast_nonneg w231743.w246276)) w683104) zero_le_one
  have w167635 : ∀ p ∈ R.w361913, w225675 (R.w131330 p.1 p.2 (v p) X w698149) ≤
      w231743.w226739 p.1 * (Real.sqrt w231743.I * (w583508 + w231743.x * Real.sqrt S)) := by
    intro p hp
    have w460004 : (5 : ℝ) ≤ (p.1.1.P : ℕ) := by exact_mod_cast (R.pl p.1 p.2).w982104
    have hP0 : (0 : ℝ) < (p.1.1.P : ℕ) := by linarith only [w460004]
    have w497236 : 0 < w231743.w226739 p.1 := by
      unfold w177254.w226739; exact div_pos (mul_pos (by linarith only [w164249]) ha0) hP0
    have w034648 := R.w487660 p.1 p.2
    have hZT : R.Z ≤ R.sc'.T :=
      le_trans (le_self_pow₀ (by linarith only [w610489] : (1 : ℝ) ≤ R.Z) (by omega : w402844 ≠ 0)) w034648.2.1
    have w761064 : (R.L' p).g.β ≤ w231743.w226739 p.1 := by
      show (R.pl p.1 p.2).g.β ≤ _
      rw [R.w174129, R.β_eq]
      unfold w177254.w226739 w177254.a₀
      have w158248 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
        have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast w704251 p hp
        exact le_trans this (pow_le_pow_right₀ w550909 (by norm_num))
      have hhx : 0 < w231743.h * w231743.x := mul_pos hh hx0
      calc w231743.h * w231743.x / (R.q₀ : ℝ) ^ 3 ≤ w231743.h * w231743.x / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hhx.le hP0 w158248
        _ ≤ w231743.w246276 * (w231743.h * w231743.x) / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hhx.le w164249) hP0.le
    have w630299 : ∀ b, w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 ((R.L' p).w740982 (v p b)) := fun b => by
      obtain ⟨-, -, -, hon, -⟩ := w573381 p b
      exact ⟨w254087, hmn, (R.L' p).g, (R.L' p).w654594, (R.L' p).w989337, hon⟩
    have hb : ∀ b, w225675 ((R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 (v p b)) R.q' (w698149 b)) ^ 2 ≤
        w231743.w226739 p.1 ^ 2 * (d * w231743.w246276 * Real.log R.Z + 1) := by
      intro b
      obtain ⟨-, -, hAv, hon, -⟩ := w573381 p b
      have := w717963.w680715 (R.L' p) R.w351637 hZT w497236 hon w254087 hmn hAv w761064 w901459 (w010870 b)
      rw [hd]; exact this
    have hy : ∀ b, w521195 ((R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 (v p b)) R.q' (w698149 b)) := fun b =>
      (R.ℛ.w252960 (w698149 b) (w630299 b) w901459 (w010870 b)).smul _
    have hf : ∀ b, v050344 (w698149 b) ((R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 (v p b)) R.q' (w698149 b)) := fun b =>
      w717963.w979112 w231743.w (R.ℛ.fix (w698149 b) (w630299 b) w901459 (w010870 b)) _
    have w046396 := w717963.w446847 w231743.w (X := w698149) w623420
      (fun b => (R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 (v p b)) R.q' (w698149 b)) hy hf
    have w271898 : w225675 (w381257 Finset.univ fun b => (R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 (v p b)) R.q' (w698149 b)) ≤
        w231743.w226739 p.1 * (Real.sqrt w231743.I * w583508) := by
      apply w717963.w041887
        (mul_nonneg w497236.le (mul_nonneg (Real.sqrt_nonneg _) (by rw [w528665]; exact Real.sqrt_nonneg _)))
      rw [w046396]
      calc ∑ b, w225675 ((R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 (v p b)) R.q' (w698149 b)) ^ 2
          ≤ ∑ _b : Fin w231743.I, w231743.w226739 p.1 ^ 2 * (d * w231743.w246276 * Real.log R.Z + 1) :=
            Finset.sum_le_sum fun b _ => hb b
        _ = (w231743.w226739 p.1 * (Real.sqrt w231743.I * w583508)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
              Real.sq_sqrt hI0, w528665, Real.sq_sqrt w096747]
            ring
    calc w225675 (R.w131330 p.1 p.2 (v p) X w698149)
        ≤ w225675 (w381257 Finset.univ fun b => (R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 (v p b)) R.q' (w698149 b)) +
            w225675 ((w231743.w226739 p.1).toNNReal • R.w350316 X w698149) := w717963.w342624 _ _
      _ ≤ w231743.w226739 p.1 * (Real.sqrt w231743.I * w583508) + w231743.w226739 p.1 * (Real.sqrt w231743.I * (w231743.x * Real.sqrt S)) := by
            rw [w889675, Real.coe_toNNReal _ w497236.le]
            exact add_le_add w271898 (mul_le_mul_of_nonneg_left w786050 w497236.le)
      _ = w231743.w226739 p.1 * (Real.sqrt w231743.I * (w583508 + w231743.x * Real.sqrt S)) := by ring
  have w317757 : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 / ((p.1.1.P : ℕ) : ℝ) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) := by
    have h := w717963.w180836 w231743.w (R.q₀ ^ 2) (R.w361913.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact w704251 p' hp')
    rw [Finset.sum_map] at h
    have hl : Real.log (((R.q₀ ^ 2 : ℕ) : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
      push_cast; rw [Real.log_pow]; norm_num
    rw [hl] at h
    exact h
  have w823039 : ∑ p ∈ R.w002556, w231743.w.w866283 p.1 ≤ Real.log (Q : ℝ) := by
    have h := w717963.w365637 w231743.w Q (R.w002556.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact (Finset.mem_filter.1 hp').2)
    rw [Finset.sum_map] at h
    exact h
  have hK0 : 0 ≤ w231743.w246276 * w231743.a₀ * (Real.sqrt w231743.I * (w583508 + w231743.x * Real.sqrt S)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (by rw [w528665]; exact Real.sqrt_nonneg _) (mul_nonneg hx0.le (Real.sqrt_nonneg _))))
  have w810971 : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
        (w231743.w246276 * w231743.a₀ * (Real.sqrt w231743.I * (w583508 + w231743.x * Real.sqrt S))) :=
    calc ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149)
        ≤ ∑ p ∈ R.w361913, w231743.w.w866283 p.1 / ((p.1.1.P : ℕ) : ℝ) *
            (w231743.w246276 * w231743.a₀ * (Real.sqrt w231743.I * (w583508 + w231743.x * Real.sqrt S))) :=
          Finset.sum_le_sum fun p hp => by
            have h1 := mul_le_mul_of_nonneg_left (w167635 p hp) (hwt p.1)
            unfold w177254.w226739 at h1
            calc _ ≤ _ := h1
              _ = _ := by ring
      _ = (∑ p ∈ R.w361913, w231743.w.w866283 p.1 / ((p.1.1.P : ℕ) : ℝ)) *
            (w231743.w246276 * w231743.a₀ * (Real.sqrt w231743.I * (w583508 + w231743.x * Real.sqrt S))) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right w317757 hK0
  have w351318 : 0 ≤ w231743.w182585 := by unfold w177254.w182585; exact mul_nonneg (by positivity) ha0.le
  have hQ : ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149) ≤
      Real.log (Q : ℝ) * (w231743.w182585 * (Real.sqrt w231743.I * (w231743.x * Real.sqrt S))) := by
    rw [← Finset.sum_mul]
    have hu : w225675 (R.w378991 X w698149) ≤ w231743.w182585 * (Real.sqrt w231743.I * (w231743.x * Real.sqrt S)) := by
      unfold w497097.w378991
      rw [w889675, Real.coe_toNNReal _ w351318]
      exact mul_le_mul_of_nonneg_left w392273 w351318
    exact mul_le_mul w823039 hu (w603083 _) w950516
  have hI' : 0 ≤ w231743.a₀ * Real.sqrt w231743.I := mul_nonneg ha0.le (Real.sqrt_nonneg _)
  calc ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w225675 (R.w131330 p.1 p.2 (v p) X w698149) +
        ∑ p ∈ R.w002556, w231743.w.w866283 p.1 * w225675 (R.w378991 X w698149)
      ≤ 2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
          (w231743.w246276 * w231743.a₀ * (Real.sqrt w231743.I * (w583508 + w231743.x * Real.sqrt S))) +
        Real.log (Q : ℝ) * (w231743.w182585 * (Real.sqrt w231743.I * (w231743.x * Real.sqrt S))) := add_le_add w810971 hQ
    _ = w231743.a₀ * Real.sqrt w231743.I *
          ((w231743.w246276 : ℝ) * (2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀)) *
              (Real.sqrt (d * w231743.w246276 * Real.log R.Z + 1) +
                w231743.x * Real.sqrt (2 * d * (w231743.x + 3 * Real.log R.q₀ + 1))) +
            Real.log (Q : ℝ) * (2 * w231743.x ^ 2) * (w231743.x * Real.sqrt (2 * d * (w231743.x + 3 * Real.log R.q₀ + 1)))) := by
        rw [← hS, ← w528665]; unfold w177254.w182585; ring
    _ ≤ w231743.a₀ * Real.sqrt w231743.I * w231743.x ^ 5 := mul_le_mul_of_nonneg_left w751357 hI'
    _ = w231743.a₀ * w231743.x ^ 5 * Real.sqrt w231743.I := by ring

end w920300
