module

public import P.M57269
public import P.M31879
public import P.M39691
public import P.M52753
public import P.M77177
public import P.M60014
public import P.M09991
public import P.M66853
public import P.M06874
public import P.M41598

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383

open w357961.w080701.w063112

set_option maxHeartbeats 800000 in
theorem w396495 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
    haveI := w231743.w107780
    haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.w325845.ne_zero⟩
    w369767 (w774157 R X w698149) ∧ w369767 (w486047 R X w698149) ∧ Real.log (Fintype.card (R.w558414 → w778835 w231743.w.D w231743.q)) ≤ R.Z ∧
      Real.log (Fintype.card ((Fin w231743.I → w778835 w231743.w.D (Q ^ R.r')) × (R.w558414 → w778835 w231743.w.D w231743.q))) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨w383179, w377287⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  refine ⟨w383179, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨w330657, w238005⟩ := w377287 w402844 w380836 w908345 w066321 c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have w110546 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have w579870 : (0 : ℝ) ≤ d := by linarith
  obtain ⟨w465394, w076856⟩ : ∃ w465394 : ℝ, w465394 = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  refine ⟨max w330657 16, fun w231743 R hx X w698149 w073787 => ?_⟩
  haveI := w231743.w107780
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.w325845.ne_zero⟩
  have w874153 : (16 : ℝ) ≤ w231743.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w488933⟩ := w238005 w231743 R (le_trans (le_max_left _ _) hx)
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
  refine ⟨w767853, ?_, ?_, ?_⟩
  ·
    have hdvd : Q ^ R.r' ∣ R.q' := by unfold w497097.q'; exact Dvd.intro _ rfl
    let φ : ZMod R.q' →+ ZMod (Q ^ R.r') := (ZMod.castHom hdvd (ZMod (Q ^ R.r'))).toAddMonoidHom
    have hφ : Function.Surjective φ := ZMod.ringHom_surjective (ZMod.castHom hdvd (ZMod (Q ^ R.r')))
    let f : (Fin w231743.I → w778835 w231743.w.D R.q') →+ (Fin w231743.I → w778835 w231743.w.D (Q ^ R.r')) :=
      AddMonoidHom.compLeft (AddMonoidHom.compLeft φ w231743.w.D) (Fin w231743.I)
    have w596599 : Function.Surjective f := fun y =>
      ⟨fun b j => (hφ (y b j)).choose, funext fun b => funext fun j => (hφ (y b j)).choose_spec⟩
    have w766263 : v527728 f := w920300.w502244.w836660.w840341 f w596599
    have w221939 := w357961.w080701.w369767.swap w494636
    have h2 := w357961.w080701.w368836.w536229 w221939 w766263 (w357961.w080701.w546029 (Equiv.refl _))
    convert h2 using 1
    funext o
    refine Prod.ext ?_ rfl
    funext b j
    show w909024 (w231743.w.v072991 1) (Q ^ R.r') (w231743.w.w623945 1 (w698149 b) o) j = φ (w698149 b o j)
    simp only [w883580.Field.v690086.w178017.w623945]
    rw [w920300.w541013.w719335.w782113]
    simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val]
  ·
    have hc1 : Real.log (Fintype.card (R.w558414 → w778835 w231743.w.D w231743.q)) = R.w141361 := by
      unfold w497097.w141361
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    rw [hc1]; exact w488933
  ·
    have w009678 : Real.log (Fintype.card ((Fin w231743.I → w778835 w231743.w.D (Q ^ R.r')) × (R.w558414 → w778835 w231743.w.D w231743.q))) =
        w231743.I * (Fintype.card w231743.w.D * (R.r' * Real.log Q)) + R.w141361 := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      unfold w497097.w141361
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
      ring
    rw [w009678]
    have w332728 : (0 : ℝ) < Q := by exact_mod_cast R.w325845.pos
    have w669174 : (Q : ℝ) ^ R.r' ≤ R.q' := by
      rw [w033232]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ w550909)
    have w577621 : R.r' * Real.log Q ≤ Real.log w231743.q := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) w669174).trans w522255
    have w376262 : 0 ≤ Real.log w231743.q := by linarith [w231743.w455381, sq_nonneg w231743.x]
    have w528251 : R.w141361 = Fintype.card R.w558414 * (Fintype.card w231743.w.D * Real.log w231743.q) := by
      unfold w497097.w141361; ring
    have hD0 : (0 : ℝ) ≤ Fintype.card w231743.w.D := Nat.cast_nonneg _
    have hsum : w231743.I * (Fintype.card w231743.w.D * (R.r' * Real.log Q)) + R.w141361 ≤
        ((Fintype.card R.w558414 : ℝ) + w231743.I) * (d * (2 * w231743.x ^ 2)) := by
      rw [w528251, w811978]
      have h1 : w231743.I * (d * (R.r' * Real.log Q)) ≤ w231743.I * (d * (2 * w231743.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w577621.trans w142431) w579870) hI0
      have h2 : (Fintype.card R.w558414 : ℝ) * (d * Real.log w231743.q) ≤ Fintype.card R.w558414 * (d * (2 * w231743.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w142431 w579870) hP0
      linarith
    refine hsum.trans (w619423.trans ?_)
    obtain ⟨G, hG⟩ : ∃ G : ℕ, G = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
    have w417284 : 1 ≤ G := by rw [hG]; exact Fintype.card_pos
    have w423175 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.two_le
    have w785789 : d ≤ (R.q₀ : ℝ) ^ G := by
      rw [hd, ← hG]
      calc (G : ℝ) ≤ 2 ^ G := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ (R.q₀ : ℝ) ^ G := pow_le_pow_left₀ (by norm_num) w423175 G
    have w563214 : Real.log R.q₀ ≤ R.q₀ := (Real.log_le_sub_one_of_pos w975906).trans (by linarith)
    have w383785 : S ≤ 2 * d * (5 * R.q₀) := by
      have w660186 : w231743.x + 3 * Real.log R.q₀ + 1 ≤ 5 * R.q₀ := by linarith
      rw [hS]; exact mul_le_mul_of_nonneg_left w660186 (by linarith)
    have hxa : w231743.x ^ a * w231743.x ^ 2 ≤ w231743.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.w128842])
    have w511248 : 10 * (R.q₀ : ℝ) ^ (G + 1) ≤ (R.q₀ : ℝ) ^ (10 * G) := by
      have w376869 : (2 : ℝ) ^ 8 ≤ (R.q₀ : ℝ) ^ (9 * G - 1) :=
        (pow_le_pow_left₀ (by norm_num) w423175 8).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have he : (R.q₀ : ℝ) ^ (10 * G) = (R.q₀ : ℝ) ^ (G + 1) * (R.q₀ : ℝ) ^ (9 * G - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he]
      have : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (G + 1) := by positivity
      nlinarith
    have w737398 : 0 ≤ w231743.x ^ a := Real.rpow_nonneg hx0.le _
    have w728499 : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    have w512847 := R.w357577
    rw [← hG] at w512847
    calc (w231743.I : ℝ) * (w231743.x ^ 2 * S) ≤ w231743.x ^ a * (w231743.x ^ 2 * (2 * d * (5 * R.q₀))) :=
          mul_le_mul w231743.w420302 (mul_le_mul_of_nonneg_left w383785 (by positivity)) (by positivity) w737398
      _ = 10 * (d * R.q₀) * (w231743.x ^ a * w231743.x ^ 2) := by ring
      _ ≤ 10 * ((R.q₀ : ℝ) ^ G * R.q₀) * w231743.x ^ (4 * (a + 30)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w785789 (by linarith)) (by norm_num))
            hxa (by positivity) (by positivity)
      _ = 10 * (R.q₀ : ℝ) ^ (G + 1) * w231743.x ^ (4 * (a + 30)) := by ring
      _ ≤ (R.q₀ : ℝ) ^ (10 * G) * w231743.x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right w511248 w728499
      _ ≤ R.Z := w512847

end w535383

end w920300
