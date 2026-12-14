import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E.w816080 (w660530)
open w439130.G (w036615 w536022)

private theorem w192023 {A : v166225} {c : ℝ} (hL : v602443 A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.v132842 q).w907786 p = 0) {T T' : A.M.Sub Unit} (w795580 : A.v957260 T' = A.v957260 T) :
    A.w389865 q p T - Real.log (q : ℕ) * (√(w919496.v560712 T T') * dist p v887503.o) ≤ A.w389865 q p T' := by
  have h := (hL.twist.w994276 q p p hp hp).2.2 T T'
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 w463900
  rw [mul_sub] at hb
  simp only [v166225.w389865, w795580]
  linarith

private theorem w606554 {A : v166225} {n : ℕ} {K : v479324 A n} (hN : K.w306008) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.w485201 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.w654653 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have w376869 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have w820765 := (hN.w654653 8).ne'
  have w382981 := (hN.w654653 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg w463900 hr0) (by have := hN.w654653 15; positivity)
    _ = K.w485201 7 * K.J := by
        rw [v479324.w485201, v479324.lam, w376869]
        field_simp

private theorem w081529 (w731930 : w977764) {A : v166225} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ) (hN : K.w306008)
    (hS : v088177 K dep τ) {T T' : A.M.Sub Unit} {U : w077784 K dep}
    (h : a.w059462 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.w059462 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    w919496.v560712 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.w695891 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (w731930 a hN hS).2 T T' U _ _ 3 3 h h' hc
  have w264636 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.w654653 32) (hN.v321964 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.v170258 zero_le_one (by norm_num)
  have w687945 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.w654653 30) (hN.v321964 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.w654653 32)).le
  linarith

private theorem w508105 {A : v166225} {n : ℕ} {K : v479324 A n} (hN : K.w306008) :
    K.w485201 4 * K.J + K.w485201 7 * K.J + K.w485201 10 * K.J ≤ K.w485201 2 * K.J := by
  have h1 := hN.w841343 (i := 4) (j := 7) (by norm_num)
  have h2 := hN.w841343 (i := 7) (j := 10) (by norm_num)
  have h3 := hN.w059576 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.w317451 4
  have h := mul_le_mul_of_nonneg_right (show K.w485201 4 + K.w485201 7 + K.w485201 10 ≤ K.w485201 2 by linarith)
    hN.w705503.le
  rw [add_mul, add_mul] at h
  exact h

theorem w539748 : w211748 := by
  intro _ w731930 w514042 A n ι _ _ K dep τ a hN hS V z x hz hx w869464
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.w727006
  set l := V.w499190 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have w985800 : -(K.w485201 4 * K.J) ≤ A.w389865 a.q a.Λ T₀ := V.w983705 _ _ _ hb
  have hadm : ∀ w, a.w668408 w → w878527 K a.q a.w892880 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have w824459 : a.w668408 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := w514042 a hN hS V
  have w313712 : ∀ T, A.w362792 (a.mv 0) T = T := fun T => by
    rw [a.w396783]
    exact A.v089970.one Unit T
  have w601594 : A.v968609 T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.w616100 0 (hadm 0 w824459))).1.1
    rwa [w313712] at this
  have hinv : ∀ g : w354531, A.w389865 a.q (g • a.Λ) (A.w362792 g T₀) = A.w389865 a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ w601594
  have w795580 : ∀ g : w354531, A.v957260 (A.w362792 g T₀) = A.v957260 T₀ := fun g => A.w241300 g w601594
  have hvol : ∀ g : w354531, (A.v132842 a.q).w907786 (g • a.Λ) = 0 :=
    fun g => (A.w713460 a.q g a.Λ).1.trans a.w907786
  have hsum := w508105 hN
  have w513829 := hN.w705503
  have w726358 := hN.w317451 7
  have w500233 := hN.w317451 10
  have w483043 := mul_pos w500233 w513829
  change -(K.w485201 2 * K.J) ≤ A.w389865 a.q (a.mv z • a.Λ) (A.w362792 (a.mv x.y) T₀)
  rcases w869464 with hy | ⟨hy, hst⟩ | ⟨w333658, w387345⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, w313712]
    have w857782 := (hv1 (a.mv z) z x.s x.t l hW (a.w616100 z (hadm z hz))).2 hst
    have w404670 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.w616100 0 (hadm 0 w824459))).2 hst
    rw [w313712] at w404670
    have hd : w919496.v560712 (A.w362792 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      w081529 w731930 a hN hS w857782 w404670
    have hc := w192023 hL (hvol (a.mv z)) (T := A.w362792 (a.mv z) T₀) (T' := T₀)
      (w795580 (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) v887503.o = dist a.Λ v887503.o := by
      calc dist (a.mv z • a.Λ) v887503.o = dist (a.mv z • a.Λ) (a.mv z • (v887503.o : A.X a.q)) := by
            rw [(A.w713460 a.q (a.mv z) v887503.o).2]
        _ = dist a.Λ v887503.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) v887503.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.w994276
    have hm : Real.log (a.q : ℕ) * (√(w919496.v560712 (A.w362792 (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) v887503.o) ≤ K.w485201 7 * K.J := w606554 hN hd dist_nonneg hlip
    clear hv1 w857782 w404670 hlip hdist hinv w795580 hvol w313712 w601594
    linarith
  · rw [w333658, a.w396783, one_smul]
    obtain ⟨h, w061861, hoff⟩ := a.small x.y w387345
    have w112154 := (hv1 h x.y x.s x.t l hW hoff).1
    have w137398 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.w616100 x.y (hadm _ hxa))).1
    have hd : w919496.v560712 (A.w362792 h T₀) (A.w362792 (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      w081529 w731930 a hN hS w112154 w137398
    have hc := w192023 hL a.w907786 (T := A.w362792 h T₀) (T' := A.w362792 (a.mv x.y) T₀)
      ((w795580 (a.mv x.y)).trans (w795580 h).symm)
    have hm := w606554 hN hd dist_nonneg a.w994276
    have w399197 := (hL.twist.w994276 a.q a.Λ (h • a.Λ) a.w907786 (hvol h)).1 (A.w362792 h T₀)
    rw [hinv, dist_comm] at w399197
    have w495259 := (abs_le.1 w399197).1
    clear hv1 w112154 w137398 hoff hinv w795580 hvol w313712 w601594 w399197
    linarith

end w439130.w906888.w682013.v992012
