import P.M72146
import P.M15248
import P.M79075
import P.M10674
import P.M03773
import P.M78089
import P.M35644
import P.M88122
import P.M07387
import P.M71103

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w824376 {F' : Type} [Field F'] (B : w058570 F') (g : w354531)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.v481252 g (w560912.v777704 S) = w560912.v777704 S := by
  refine w560912.ext (funext fun c => ?_)
  rw [w058570.w372066, w560912.w340612]
  split_ifs
  · simp
  · exact hS
  · simp

private theorem w680270 {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by
        rw [h₂, h₃]
        gcongr

private theorem w333656 {L : Type*} [w694147 L] (u v : w560912 L) :
    u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523,
    w903466.w661912, w560912.w028171, w560912.w115079, neg_add_rev]

private theorem w770684 {A : v746865} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    w225675 (y ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048 ≤ w225675 y.w219048 + k := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have h₁ : w225675 (w560912.v777704 T) ≤ 1 := by
    have h₂ := (w560912.w021539 T).trans_eq hm
    rw [← w560912.w626534] at h₂
    nlinarith [w603083 (w560912.v777704 T)]
  have h₃ := (w560912.w257955 hm (w560912.v777704 T)).trans h₁
  rw [← w333656, w560912.w500733]
  have h₄ : w225675 (y.w219048 ⊞₂ (k : ℝ≥0) • (w560912.v777704 T).w219048) ≤
      w225675 y.w219048 + w225675 ((k : ℝ≥0) • (w560912.v777704 T).w219048) := by
    simpa [w903466.w225675] using w903466.w933315 y.w219048 ((k : ℝ≥0) • (w560912.v777704 T).w219048) 0 0
  rw [w889675, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace v235887.v295377
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}
  (V : a.v295377)

private theorem w207178 (h : K.w919035) (k w733626 ny : ℝ) (hk₁ : K.w717789 4 ≤ k)
    (hk₂ : k ≤ 2 * K.w717789 4) (hnx : w733626 ≤ K.Q * K.w014017) (hny : ny ≤ w733626 + k) :
    K.w717789 10 * ny +
        (K.Q : ℝ) ^ 11 * K.w014017 * (K.w717789 60 + k / (K.Q : ℝ) ^ 15 + K.level.w675907)
            +
        K.w717789 40 + 2 * K.w717789 9 * K.w014017 + k ^ 2 / 2 +
        K.w717789 10 * (2 * w733626 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      k * K.w717789 3 := by
  have w378092 := h.w355061
  have hk₀ : 0 ≤ k := (h.w978070 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 11 * K.w717789 60 = K.w717789 49 := h.w257874 rfl
  have e₂ : (K.Q : ℝ) ^ 11 * K.w717789 19 = K.w717789 8 := h.w257874 rfl
  have e₃ : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.w717789 19 := by
    rw [div_le_iff₀ (h.w108856 15)]
    have : (K.Q : ℝ) ^ 15 * K.w717789 19 = K.w717789 4 := h.w257874 rfl
    linarith
  have e₄ : K.w014017 * K.level.w675907 ≤ K.w717789 60 := by
    rw [w444176.w057680, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 w378092.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.w014017)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.w108856 11).le
  have f₃ : (K.Q : ℝ) ^ 11 * K.w014017 * (2 * K.w717789 19) =
      2 * K.w014017 * K.w717789 8 := by
    rw [← e₂]; ring
  have f₄ : (K.Q : ℝ) ^ 11 * K.w014017 * (K.w717789 60 + k / (K.Q : ℝ) ^ 15 +
      K.level.w675907) =
      K.w014017 * ((K.Q : ℝ) ^ 11 * K.w717789 60) +
        (K.Q : ℝ) ^ 11 * K.w014017 * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.w014017 * K.level.w675907) := by ring
  have w475674 := (h.w978070 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny w475674
  have a₂ := mul_le_mul_of_nonneg_left hnx w475674
  have a₃ : K.w717789 10 * (K.Q * K.w014017) = K.w717789 9 * K.w014017 := by
    rw [← h.w716782 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.w717789 60 := by
    rw [w444176.w057680]; gcongr; exact h.w416030
  have c₁ := mul_le_mul_of_nonneg_left (h.w057182 (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.w057182 (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.w057182 (by norm_num : 8 < 9)) w378092.le
  have c₄ := mul_le_mul_of_nonneg_left (h.w057182 (by norm_num : 7 < 8)) w378092.le
  have w319233 := mul_le_mul_of_nonneg_left (h.w057182 (by norm_num : 7 < 49)) w378092.le
  have c₆ := h.w057182 (show 7 < 40 by norm_num)
  have w114470 := h.w057182 (show 7 < 49 by norm_num)
  have w058188 := h.w057182 (show 7 < 60 by norm_num)
  have w509120 : K.w717789 7 ≤ K.w014017 * K.w717789 7 :=
    le_mul_of_one_le_left (h.w978070 7).le h.w416030
  have p₁ : K.w717789 4 * K.w717789 3 = K.w717789 7 * K.w014017 :=
    K.w545562 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.w978070 3).le
  have w268302 : 0 ≤ K.w014017 * K.w717789 7 := mul_nonneg w378092.le (h.w978070 7).le
  rw [f₄, e₁]
  linarith

theorem w151701 (h : K.w919035) (hs : w554842 K dep τ) (x : w689164 (G.v995607 dep (ι → ℤ)))
    (hx : x.v783589 a.w736792) (hw : w756867 x ≤ K.Q) :
    A.v968609 (x.eval V.w130487) ∧ -d.deg (x.eval V.w130487) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, v288354.w836350 K.level a.frame ((N : ℝ≥0) • w560912.v777704 (x.eval V.w130487))
        (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : w756867 x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.w811410 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((w756867 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨w601594, w795580, B, hB, w892596⟩ := v235887.w122264.eval h hs V.w130487 V.w652067 _ _ x
    (hx.mono fun i hi => (V.w379186 h hs i hi).1) hc
  have hfix := a.w208569 V.w652067 x fun i =>
    a.w172871 i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨w601594, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.w837146), fun P hP w982678 E hE => ?_⟩⟩
  · nlinarith [h.w578368]
  obtain ⟨w158248, hd⟩ := w892596 P hP w982678
  refine ⟨(N : ℝ≥0) • w560912.v777704 (x.eval fun i => V.w652067 i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).v481252 g _ = _
    rw [w058570.w527087, w824376 _ g (hfix P hP w158248 E hE.1 g hg)]
  · rw [v746865.w817772, w903466.v039638, v746865.w006805, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [w560912.w047084.w403311]
    exact (hd E hE).trans (w680270 (by linarith [h.w768790])
      (by exact_mod_cast hw))

theorem w287563 (h : K.w919035) (hs : w554842 K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : w689164 (G.v995607 dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).w907786 p = 0)
    (w815496 : w241653 K a.q a.Λ a.frame ω p) (hx : x.v783589 a.w736792) (hw : w756867 x ≤ K.Q) :
    w620020.w653858 d a.q p (x.eval V.w130487) ≤
      K.J * w530770 (w560912.v777704 (x.eval V.w130487)).w219048 (V.rep 0 fun β => ω (G.w036615.v153197 β)).w219048 +
        K.w717789 3 * K.J := by
  obtain ⟨-, hrp, -, hnx, w252782⟩ := V.rep_spec 0 (fun β => ω (G.w036615.v153197 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.w338160 0 (fun β => ω (G.w036615.v153197 β))
  generalize V.rep 0 (fun β => ω (G.w036615.v153197 β)) = y at hrp hnx w252782 hfin ⊢
  obtain ⟨w600426, w966369, w116069⟩ := V.w151701 h hs x hx hw
  generalize x.eval V.w130487 = T at w600426 w966369 w116069 ⊢
  obtain ⟨hk₁, hk₂, hk₀, w615223⟩ := h.w096356
  generalize ⌈K.w717789 4⌉₊ = k at hk₁ hk₂ hk₀ w615223
  have hQ : 1 ≤ K.Q ^ 10 := h.w037240 10
  have w800715 : K.level.w623600 y := (hrp.1.w921159 h hQ).low h
  have hind := w444176.w342079 h k w600426 w966369 w615223 hrp.1
  have w961789 : K.level.w623600 ((k : ℝ≥0) • w560912.v777704 T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := w815496 y (hrp.mono h (h.w216088 (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, w460165, -, -, w546358, -⟩ :=
    v288354.w819794 w776761 w464206 w982958.w485728
  have hπ : 0 ≤ K.π := h.w987722.1.le
  have hμ := h.w837146
  have w074124 := w546358 K.level a.frame y _ _ _ (K.w717789 60) (10 * K.π) K.μ (hrp.w130928 h) le_rfl
    (by push_cast; linarith) (by simp)
  have w661166 := w546358 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (w116069 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.w068945 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.w473987 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.w429866 9) hμ
    linarith [h.w456622.2.1]
  have w800729 := w546358 K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (w460165 K.level a.frame y _ _ _ _ _ _ w074124 w661166 w800715 w961789) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.w978070 60).le (by positivity)) (Real.sqrt_nonneg _)) w800729
  have w942730 : k ≤ K.level.w128037 :=
    w615223.trans ((Nat.le_mul_of_pos_left _ (h.w037240 60)).trans h.low.1)
  have w108786 := w081626 d K.level.w872210.box K.level.w366885 w942730 hfin w800715.2.1
      w600426 a.w907786 hp
    h.w705503.le (h.w978070 10).le hdist (hb y) htop w252782
  have hC : K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.w128037 := by exact_mod_cast K.level.w366885
    have w463900 : Real.log (2 * K.level.w128037) ≤ 2 * K.level.w128037 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037)
        ≤ K.level.w888671 * K.level.w128037 * (2 * K.level.w128037) :=
          mul_le_mul_of_nonneg_left w463900 (mul_nonneg K.level.w872210.nonneg (by linarith))
      _ = 2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.w194281
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (w207178 h k _ _ hk₁ hk₂ hnx
    (w770684 y T k)) h.w705503.le
  have w592256 : √(8 * (K.level.w128037 : ℝ) * K.level.η) = K.level.w675907 := rfl
  rw [w592256] at w108786
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

end v235887.v295377

end w403962.w816080
