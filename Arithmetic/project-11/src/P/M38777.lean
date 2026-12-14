import P.M60317
import P.M78515
import P.M40161
import P.M44023

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w536976 (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).v885041 ((m : ℝ≥0) • y)) ((A.pl q).v885041 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).w453492 _ _).1.trans ?_
  rw [w560912.w500733, w560912.w500733, w903466.v039638, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (w560912.w473092 (A.pl q).w136977 y y') (Nat.cast_nonneg m)

private theorem w713155 (q : Nat.Primes) (g : w354531) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).v885041 ((m : ℝ≥0) • y)) ((A.pl q).v885041 ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (A.w504797 q g _ y ((A.pl q).v885041 y)).1, A.tow058570.w527087]
  exact w536976 q m (g • y) y

private theorem w358064 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have w463900 : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem w514451 (h : K.w919035) : 1 + 1 ≤ K.Q ^ 59 := by
  have := h.w811410 (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace w319818
variable {R : w348423 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem w097448 (h : K.w919035) (hs : w554842 K dep τ) (hg : w319818 R q m) :
    R.w460297 q m := by
  have hloc : ∀ α, Loc (R.Z α) := R.w024166.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w887369 := (K.w977628 h (Z' := R.Z) 1 R.w024166 (fun α => (w006251 h α).2)
    (w525460 h hs).1).2.1
  have hc := w514451 h
  have hy := (w444176.w876224.w890664 h w887369 R.w595336 R.w377796.2 (by norm_num) (by norm_num)
    hc).1
  have hd : dist ((A.pl q).v885041 ((m : ℝ≥0) • R.yp)) (R.v922057 q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 + (K.w717789 60 + K.w717789 60 + 1)) := by
    refine (w536976 q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, w230348 h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.w889977 K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.w473987 (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.w987722.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.w717789 59) = m * K.w717789 44 := by
    rw [mul_left_comm, h.w257874 (a := 15) (i := 44) rfl]
  have w376242 := h.w473987 (i := 0) (j := 2) (by norm_num)
  have w360717 := h.w216088 (i := 0) (j := 44) (by norm_num)
  have w264636 := h.w216088 (i := 0) (j := 60) (by norm_num)
  rw [K.w346492] at w360717 w264636
  have hunit : K.w717789 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 + (K.w717789 60 + K.w717789 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.w014017 := by
    nlinarith [h.w416030]
  refine ((w634261 h hs hloc (div_nonneg h.w987722.1.le (h.w108856 20).le)
    (mul_nonneg hm (h.w978070 59).le) hg.step).w340776 (R.v922057 q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

theorem w812502 (h : K.w919035) (hs : w554842 K dep τ)
    (hg : w319818 R q m) (g : w354531) (hoff : w587580 (w982874 g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.w717789 60) := by
  have w651147 : w265253 (R.Z ∘ Sum.inl) (w719274 K dep ∘ Sum.inl) 0 :=
    w776761.1 R.Z (w719274 K dep) 0 R.w024166 ⟨Sum.inl, Sum.inl_injective⟩
  have w887369 := (K.w977628 h (Z' := R.Z ∘ Sum.inl) 1 w651147 (fun α => (w006251 h _).2)
    (w525460 h hs).2.1).2.1
  have hc := w514451 h
  have w495259 := (R.w370594.smul h g fun α => R.w024166.1 (Sum.inl α)).w606910 h (i := 99) hoff
  have hy := (w444176.w876224.w890664 h w887369 w495259 R.w370594 (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.w717789 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.w823120 (i := 60) le_rfl]
  exact (w713155 q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

theorem w667249 (h : K.w919035) (hs : w554842 K dep τ) (hg : w319818 R q m) :
    w766658 K q (R.v922057 q m) := by
  have w887369 := (K.w977628 h (Z' := R.Z) 1 R.w024166 (fun α => (w006251 h α).2)
    (w525460 h hs).1).2.1
  have hc := w514451 h
  have hy := (w444176.w876224.w890664 h w887369 R.w595336 R.w595336 (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ w225675 R.y₀.w219048 := by
    rw [← w877358.w128974 (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.w861225 := by linarith [hg.hi, h.w169921.1]
  have w153027 : K.w717789 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.w014017 / 2 * K.J := by
    have h1 := h.w216088 (i := 0) (j := 73) (by norm_num)
    have h2 := h.w473987 (i := 0) (j := 8) (by norm_num)
    rw [K.w346492, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.w355061]) h.w705503.le
  unfold w766658 w348423.v922057
  rw [w877358.w128974, w560912.w500733, w889675, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * w225675 R.y₀.w219048) = (m * Real.log (q : ℕ)) * w225675 R.y₀.w219048 := by ring
    _ ≤ K.w861225 * (w982958.w530450 K.level (w507064 K dep τ) 0 + K.w717789                                60) :=
        by
        gcongr
        · exact h.w026634.le
        · linarith [(abs_le.1 hy).2]
    _ = K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 + K.w717789                                 73 *
        K.J := by
        rw [mul_add, K.w760867]
    _ ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J := by
        linarith [w404939 h hs]

theorem v739766 (h : K.w919035) (hs : w554842 K dep τ) (hg : w319818 R q m) :
    v288354.w175935 K.level R.I (fun y => -w620020.w680012 d q (R.v922057 q m) y)
      ((K.Q : ℝ) ^ 8 * K.w014017 * K.J) (K.w717789 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).w907786 (R.v922057 q m) = 0 := ((A.pl q).w453492 _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (w620020.w805959.w502595 A d q (R.v922057 q m) hvol).2 K.level.w888671 y z
      K.level.w128037 K.level.w872210.box
      K.level.w366885 hy.1 hz.1 hy.2.1 hz.2.1
    have := w358064 K.level.w872210.nonneg K.level.w366885
    linarith [h.w194281]
  · obtain ⟨I', hdisj, w994600⟩ := hg'
    have w028350 : w587580 (w982874 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show w982874 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => w080701.Renaming.w238273 w994600 hdisj.symm (R.w279447 x)]
      exact (show w587580 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [w587580, w080701.v780494]).trans
        h.w987722.1.le
    have hd := hg.w812502 h hs g w028350
    have e1 := (w620020.w805959.w096544 A d q g (g⁻¹ • R.v922057 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (w620020.w805959.lipschitz A d q (g⁻¹ • R.v922057 q m) (R.v922057 q m)
      ((A.w713460 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.v922057 q m) (R.v922057 q m) =
        dist (g • R.v922057 q m) (R.v922057 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ w225675 y.w219048 := dist_nonneg
    have w078760 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.w473987 (i := 0) (j := 13) (by norm_num)
      have := h.w486559
      nlinarith [hg.hi, h.w169921.1, h.w026634]
    have w424931 : Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * dist (g⁻¹ • R.v922057 q m) (R.v922057 q m))
        ≤ K.w717789 60 * K.J * w225675 y.w219048 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * dist (g • R.v922057 q m) (R.v922057 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * (m * (3 * K.w717789 60))) := by gcongr
        _ = K.w717789 60 * w225675 y.w219048 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.w717789 60 * w225675 y.w219048 * K.J := by
          gcongr
          exact mul_nonneg (h.w978070 60).le hn
        _ = K.w717789 60 * K.J * w225675 y.w219048 := by ring
    change -w620020.w680012 d q (R.v922057 q m) y - K.w717789 60 * K.J * w225675 y.w219048 ≤
      -w620020.w680012 d q (R.v922057 q m) (A.tow058570.v481252 g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -w620020.w680012 d q (R.v922057 q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.v922057 q m) v887503.o * w225675 y.w219048 :=
          (w620020.w805959.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (hg.w667249 h hs) dist_nonneg

end w319818

end w403962.w816080
