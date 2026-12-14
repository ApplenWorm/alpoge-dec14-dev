import P.M86149
import P.M51449

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w197417 (A : v746865) (q : Nat.Primes) (T : A.M.Sub Unit) :
    w225675 (w560912.v777704 T).w219048 ≤ 1 := by
  have hm := (A.pl q).w136977
  refine (w560912.w257955 hm (w560912.v777704 T)).trans ((sq_le_one_iff₀ (w603083 _)).1 ?_)
  exact (w560912.w626534 T).trans_le ((w560912.w021539 T).trans_eq hm)

private theorem w637068 {A : v746865} (d : v622112 A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).w907786 p = 0) {T T' : A.M.Sub Unit} (w795580 : d.deg T' = d.deg T) :
    w620020.w653858 d q p T - Real.log (q : ℕ) * (√(w919496.v560712 T T') * dist p v887503.o) ≤
        w620020.w653858 d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((w620020.w805959.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [w620020.w653858, w795580]
  linarith

private theorem w606554 {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}
    (h : K.w919035) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.w717789 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.w108856 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J) :=
        mul_le_mul hs hr (mul_nonneg w463900 hr0) (by positivity)
    _ = K.w717789 7 * K.J := by
        rw [K.w057680, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 7 by ring]
        field_simp

private theorem w936512 {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    {a : v235887 K dep τ} (h : K.w919035) (hs : w554842 K dep τ) {T T' : A.M.Sub Unit}
    {U : w539527 A n (w536022 dep)} (hT : a.w122264 T U (1 / (K.Q : ℝ) ^ 32) 3)
    (hT' : a.w122264 T' U (1 / (K.Q : ℝ) ^ 32) 3) : w919496.v560712 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.w811410 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have w264636 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (h.w108856 32) (h.w360916 (by norm_num))
  have w687945 := h.w402796 zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := by positivity
  linarith [hT.w624164 h hs hT' hc]

namespace v235887.v295377
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}
  (V : a.v295377)

theorem w013666 (h : K.w919035) (hs : w554842 K dep τ) (z : ι → ℤ)
    (x : w689164 (G.v995607 dep (ι → ℤ))) (hz : a.v732368 z) (hx : x.v783589 a.w736792)
    (hw : w756867 x ≤ K.Q) : a.w653858 z (x.eval V.w130487) ≤ K.w717789 2 * K.J := by
  obtain ⟨w601594, w795580, w305054⟩ := V.w151701 h hs x hx hw
  set T := x.eval V.w130487
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • w560912.v777704 T
  have hy : K.w410513 y := (w444176.w342079 h 1 w601594 w795580 h.w886673
    ((w444176.w434151 h).mono h zero_le_one)).1
  have w800729 : v288354.w836350 K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 15) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine w131692 K.level a.w024166.1 (a.w299417 z hz) ?_
    refine v288354.w348231 w464206 K.level a.frame y _ _ _ _ _ _ (w305054 1)
      (by norm_num) (by linarith [h.w987722.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.w360916 (by norm_num)) h.w837146
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) w800729
  have hΛ : (A.pl a.q).w907786 (g • a.Λ) = 0 := (A.w713460 a.q g a.Λ).1.trans a.w907786
  have w637352 := (w620020.w805959.w096544 A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.tow058570.v481252 g (g⁻¹ • y) = y from smul_inv_smul g y,
    (w620020.w805959.w502595 A d a.q _ hΛ).1] at w637352
  have hn : w225675 (g⁻¹ • y).w219048 ≤ 1 := by
    rw [w444176.w969131 g⁻¹ hy.1, w560912.w500733, w889675]
    simpa using w197417 A a.q T
  have w513829 := h.w705503
  have e₁ : K.w717789 10 * K.J * w225675 (g⁻¹ • y).w219048 ≤ K.w717789 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.w978070 10) w513829).le hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.w014017 * K.J * (1 / (K.Q : ℝ) ^ 15) = K.w717789 4 * K.J := by
    have := (h.w108856 4).ne'
    rw [K.w057680, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 11 * (K.Q : ℝ) ^ 4 by ring]
    field_simp
  have e₃ : K.w717789 10 + K.w717789 4 + K.w717789 40 ≤ K.w717789 2 := by
    linarith [h.w216088 (i := 4) (j := 10) (by norm_num),
      h.w216088 (i := 4) (j := 40) (by norm_num),
      h.w057182 (i := 2) (j := 4) (by norm_num), h.w978070 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ w513829.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at w637352
  change w620020.w653858 d a.q (g • a.Λ) T ≤ _
  linarith

theorem w739948 (h : K.w919035) (hs : w554842 K dep τ)
    (z : ι → ℤ) (x : G.v995607 dep (ι → ℤ)) (hz : a.v732368 z) (hx : a.w736792 x)
    (w869464 : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ w874569 K a.q a.w734448 x.y)) :
    -(K.w717789 2 * K.J) ≤ a.w653858 z (V.w130487 x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have w985800 : -(K.w717789 4 * K.J) ≤ w620020.w653858 d a.q a.Λ T₀ := V.w039261 _ _ _
      hW.1
  have w824459 : a.v732368 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have w313712 : ∀ T, w620020.w861925 A (a.move 0) T = T := fun T => by
    rw [a.w903153]
    exact A.act.one Unit T
  have w592256 := V.w449551 h hs
  have w404670 := w592256 (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.w299417 0 w824459)
  simp only [w313712] at w404670
  have hinv : ∀ g : w354531, w620020.w653858 d a.q (g • a.Λ) (w620020.w861925 A g T₀) =
      w620020.w653858 d a.q a.Λ T₀ :=
    fun g => (w620020.w805959.w096544 A d a.q g a.Λ).2.1 T₀ w404670.1.1
  have w795580 : ∀ g : w354531, d.deg (w620020.w861925 A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ w404670.1.1
  have w513829 := h.w705503
  have hsum : K.w717789 4 + K.w717789 7 + K.w717789 10 ≤ K.w717789 2 := by
    linarith [h.w216088 (i := 4) (j := 7) (by norm_num),
      h.w216088 (i := 4) (j := 10) (by norm_num),
      h.w057182 (i := 2) (j := 4) (by norm_num), h.w978070 4]
  have w721790 := mul_le_mul_of_nonneg_right hsum w513829.le
  have h7 := mul_pos (h.w978070 7) w513829
  have w754179 := mul_pos (h.w978070 10) w513829
  change -(K.w717789 2 * K.J) ≤ w620020.w653858 d a.q (a.move z • a.Λ)
      (w620020.w861925 A (a.move x.y) T₀)
  rcases w869464 with hy | ⟨hy, hst⟩ | ⟨w333658, w387345⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, w313712]
    have hd := w936512 h hs ((w592256 (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.w299417 z hz)).2 hst) (w404670.2 hst)
    have hc := w637068 d ((A.w713460 a.q (a.move z) a.Λ).1.trans a.w907786)
      (w795580 (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) v887503.o = dist a.Λ v887503.o := by
      calc dist (a.move z • a.Λ) v887503.o
          = dist (a.move z • a.Λ) (a.move z • (v887503.o : A.X a.q)) := by
            rw [(A.w713460 a.q (a.move z) v887503.o).2]
        _ = dist a.Λ v887503.o := dist_smul _ _ _
    have hm := w606554 h hd (r := dist (a.move z • a.Λ) v887503.o) dist_nonneg
      (by rw [hdist]; exact a.w994276)
    linarith
  · rw [w333658, a.w903153, one_smul]
    obtain ⟨g, w572354, hoff⟩ := a.small x.y w387345
    have hd := w936512 h hs (w592256 g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (w592256 (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.w299417 x.y hxa)).1
    have hc := w637068 d a.w907786 ((w795580 (a.move x.y)).trans (w795580 g).symm)
    have hm := w606554 h hd (r := dist a.Λ v887503.o) dist_nonneg a.w994276
    have w399197 := (abs_le.1 ((w620020.w805959.lipschitz A d a.q a.Λ (g • a.Λ) a.w907786
      ((A.w713460 a.q g a.Λ).1.trans a.w907786)).1 (w620020.w861925 A g T₀))).1
    rw [hinv, dist_comm] at w399197
    linarith

end v235887.v295377

end w403962.w816080
