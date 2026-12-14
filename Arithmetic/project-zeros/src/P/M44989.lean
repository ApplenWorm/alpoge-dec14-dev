module
public import P.M69642
public import P.M50779
import P.M08141
import P.M89775

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w075866 (m : ℕ) : 0 ≤ w894435 m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [w894435]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
theorem w818903 : Monotone w894435 := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [w894435] using w075866 b
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul h2 (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by linarith)
theorem w270838 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < w997575 t := w748890.w270838 t
theorem w841073 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    w837720 ℚ (w394675 t) = (w997575 t : ℚ) • t := w748890.w841073 t

namespace v622112
open v746865 w748890
variable {A : v746865} (d : v622112 A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem w978364 : d.deg (⊥ : A.M.Sub ι) = 0 := w748890.w978364 d
theorem w379882 : d.deg (⊤ : A.M.Sub ι) = 0 := w748890.w379882 d
theorem w296861 {U : ι → A.M.Sub Unit} (h : ∀ j, A.v968609 (U j)) : d.deg (w904492.w264436 U) = ∑ j, d.deg (U j) :=
  w748890.w296861 d h
theorem w195057 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.v968609 (S j)) :
    d.deg (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := w748890.w195057 d J S h

private theorem w431544 {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (w997575 t : ℚ) ≠ 0 := by
  exact_mod_cast (w748890.w270838 t).ne'
private theorem w805893 {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (w997575 t : ℤ) ≠ 0 := by
  exact_mod_cast (w748890.w270838 t).ne'

private theorem w177563 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) : w837720 ℚ (w394675 s * w394675 t) = ((w997575 s * w997575 t : ℤ) : ℚ) • (s * t) := by
  rw [w748890.v146168, w748890.w841073, w748890.w841073, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  ring_nf

theorem w776750 (hS : A.v968609 S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : w837720 ℚ t' = (q : ℚ) • t) :
    d.w921249 S t = d.w907786 S t' - w322504.w553964 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have key : q • w394675 t = (w997575 t : ℤ) • t' := w748890.v889877 <| by
    rw [w748890.w295454, w748890.w295454, w748890.w841073, h, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have v := congrArg (d.w907786 S) key
  rw [w748890.w713460 d hS hq, w748890.w713460 d hS (w805893 t), w748890.w715016 (w431544 t) (w748890.w841073 t),
    w748890.w715016 (by exact_mod_cast hq) h] at v
  rw [show Real.log |((w997575 t : ℤ) : ℝ)| = Real.log (w997575 t) by simp] at v
  unfold w921249
  linarith
theorem w830389 (hS : A.v968609 S) (t : Matrix κ ι ℤ) : d.w921249 S (w837720 ℚ t) = d.w907786 S t := by
  rw [d.w776750 hS one_ne_zero (t' := t) (by simp)]
  simp
theorem w372065 (hS : A.v968609 S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.w921249 S (q • t) = d.w921249 S t + w322504.w553964 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨r, u, hr, hu⟩ := w748890.w876982 t
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have h1 : w837720 ℚ (q.num • u) = ((r * q.den : ℤ) : ℚ) • (q • t) := by
    rw [w748890.w295454, hu, smul_smul, smul_smul]
    congr 1
    rw [← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [d.w776750 hS (mul_ne_zero hr (by exact_mod_cast q.den_nz)) h1, d.w776750 hS hr hu, w748890.w713460 d hS hn,
    w748890.w715016 (by exact_mod_cast hr) hu, v747052.Sub.w583701 (Ne.isUnit hq)]
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hd' : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hq', abs_div, Real.log_div (abs_ne_zero.2 (by exact_mod_cast hn)) (abs_ne_zero.2 hd')]
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hr)) (abs_ne_zero.2 hd')]
  ring
theorem w092019 [DecidableEq ι] (hS : A.v968609 S) : d.w921249 S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← w748890.v719688, d.w830389 hS, w748890.w852024 d (s := 1) (Matrix.one_mul _)]
  simp only [v746865.w373349, w748890.v719688, v747052.Sub.v117787, sub_self]
theorem w384732 (hS : A.v968609 S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.w921249 S t = 0 := by
  unfold w921249
  rw [h, w322504.w629957, w748890.w064616 d (by rw [w748890.w715016 (w431544 t) (w748890.w841073 t)]; exact h)]; simp
theorem w732075 (hS : A.v968609 S) {t t' : Matrix κ ι ℚ} (h : S ≤ v747052.Sub.v663963 (t - t') ⊥) :
    d.w921249 S t = d.w921249 S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := w748890.w148852 t t'
  rw [d.w776750 hS hq hu, d.w776750 hS hq hu', w748890.v094646 h, w748890.w819844 d (t := u) (t' := u')]
  rwa [hu, hu', ← smul_sub, v747052.Sub.w956577 (Ne.isUnit (by exact_mod_cast hq))]
theorem w689042 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.v968609 S) (hS' : A.v968609 S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.w921249 (w550236 S S') (Matrix.fromBlocks t 0 0 t') = d.w921249 S t + d.w921249 S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := w748890.w148852 t t'
  have hb : w837720 ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [w748890.w969091, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.w776750 (v746865.w999643 hS hS') hq hb, d.w776750 hS hq hu, d.w776750 hS' hq hu',
    w748890.w006076 d hS hS', v746865.w550236, v747052.Sub.w264154, w322504.w008455]
  ring
theorem w135930 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.v968609 S)
    (t : Matrix κ ι ℚ) : d.w921249 (v639631 e S) (t.submatrix f.symm e.symm) = d.w921249 S t := by
  obtain ⟨q, u, hq, hu⟩ := w748890.w876982 t
  have hp : w837720 ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm := by
    ext i j
    simpa using congrFun (congrFun hu (f.symm i)) (e.symm j)
  rw [d.w776750 (v746865.w807091 _ hS) hq hp, d.w776750 hS hq hu, w748890.w885203 d e f hS, w748890.w402409,
    w748890.w500783]
theorem w605089 (g : w354531 v642603) (hS : A.v968609 S) (t : Matrix κ ι ℚ) :
    d.w921249 ((A.act.hom g).app ι S) t = d.w921249 S t := by
  have h2 := w748890.w647656 d g hS ((2 : ℤ) • w394675 t)
  rw [w748890.w713460 d (v746865.w450670 g hS) two_ne_zero, w748890.w713460 d hS two_ne_zero, w748890.w647656 d g hS,
    w748890.w715016 (w431544 t) (w748890.w841073 t), w748890.w715016 (w431544 t) (w748890.w841073 t)] at h2
  have e := mul_right_cancel₀ (by norm_num : Real.log |((2 : ℤ) : ℝ)| ≠ 0) (add_left_cancel h2)
  unfold w921249
  rw [w748890.w647656 d g hS, e]
theorem w587076 [DecidableEq κ] (hS : A.v968609 S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.w921249 S (p * t) = d.w921249 S t + Real.log |(p.det : ℝ)| := by
  have hc := w177563 p t
  have w557112 : ((w394675 p).det : ℚ) = (w997575 p : ℚ) ^ Fintype.card κ * p.det := by
    rw [Int.cast_det, ← Matrix.det_smul]
    exact congrArg Matrix.det (w748890.w841073 p)
  have hP : (w394675 p).det ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at w557112
    exact (mul_ne_zero (pow_ne_zero _ (w431544 p)) hp) w557112.symm
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← v747052.Sub.v708928, ht]
    exact v747052.Sub.v554012 (Matrix.mul_nonsing_inv p (Ne.isUnit hp))
  rw [d.w776750 hS (mul_ne_zero (w805893 p) (w805893 t)) hc,
    w748890.w530591 d hS (by rw [w748890.w715016 (w431544 t) (w748890.w841073 t)]; exact ht) hP,
    d.w776750 hS (w805893 t) (w748890.w841073 t), htop, ht, w322504.w038050, A.mass, ← Rat.cast_intCast, w557112]
  have w745764 : (w997575 p : ℝ) ≠ 0 := by exact_mod_cast w431544 p
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Int.cast_mul, Int.cast_natCast]
  rw [abs_mul, abs_mul, abs_pow]
  simp only [Nat.abs_cast]
  rw [Real.log_mul w745764 (by exact_mod_cast w431544 t),
    Real.log_mul (pow_ne_zero _ w745764) (abs_ne_zero.2 (by exact_mod_cast hp)), Real.log_pow]
  ring
theorem w912273 (hS : A.v968609 S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.w921249 S (s * t) + d.w921249 (S ⊓ v747052.Sub.v663963 (s * t) ⊥) t = d.w921249 S t + d.w921249 (S.map t : A.M.Sub κ) s := by
  have hc := w177563 s t
  have w193190 := mul_ne_zero (w805893 s) (w805893 t)
  have v := w748890.w808305 d hS (w394675 s) (w394675 t)
  rw [w748890.v933488 (by exact_mod_cast w193190) hc S, w748890.w715016 (w431544 t) (w748890.w841073 t)] at v
  rw [d.w776750 hS w193190 hc, d.w776750 (v746865.w067405 hS (v746865.w258868 _ v746865.w870049)) (w805893 t)
    (w748890.w841073 t), d.w776750 hS (w805893 t) (w748890.w841073 t),
    d.w776750 (v746865.w807091 _ hS) (w805893 s) (w748890.w841073 s)]
  have hl := w322504.w361357 s (S.map t : A.M.Sub κ)
  rw [v747052.Sub.v708928, ← v747052.Sub.w394889, v747052.Sub.v915491] at hl
  rw [← v747052.Sub.v708928]
  rw [← v747052.Sub.v708928] at hl
  push_cast
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast,
    Real.log_mul (by exact_mod_cast w431544 s) (by exact_mod_cast w431544 t)]
  linear_combination v + Real.log (w997575 t) * hl
theorem w367085 [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.w921249 (w550236 S S') (Matrix.fromCols t t') = d.w921249 S t -
      d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := w748890.w148852 t t'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : w837720 ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [w748890.w443614, hu, hu']
    ext i j
    cases j <;> simp
  have w214008 := v746865.w999643 hS hS'
  have v := w748890.w676713 d hS hS' (t := u) (t' := u')
    (by rw [w748890.w715016 hq' hu, w748890.w715016 hq' hu']; exact h)
  rw [w748890.v933488 hq' hc] at v
  rw [show Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ) = w837720 ℚ (Matrix.fromCols 0 1) by
      rw [w748890.w443614, w748890.v450865, w748890.v719688],
    d.w830389 (v746865.w067405 w214008 (v746865.w258868 _ v746865.w870049)), d.w776750 w214008 hq hc,
    d.w776750 hS hq hu, v, v746865.w550236, v747052.Sub.w182493, sup_eq_left.2 h]
  ring

theorem w843038 (hS : A.v968609 S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : w027489 t N) :
    d.w921249 S t ≤ w322504.w553964 (M := A.M) (S.map t) * Real.log N + 2 * w894435 (Fintype.card ι + Fintype.card κ) := by
  by_cases h0 : (S.map t : A.M.Sub κ) = ⊥
  · rw [d.w384732 hS h0, h0, w322504.w629957, zero_mul, zero_add]
    exact mul_nonneg zero_le_two (w075866 _)
  have hD : (0 : ℝ) < w997575 t := by exact_mod_cast w748890.w270838 t
  have w023342 : ∀ k i, ((w394675 t k i).natAbs : ℝ) ≤ w997575 t * N := fun k i => by
    have e : ((w394675 t k i : ℚ) : ℝ) = (w997575 t : ℝ) * (t k i : ℝ) := by
      have := congrFun (congrFun (w748890.w841073 t) k) i
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      push_cast
      ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (ht k i) hD.le
  have hq : ⌊(w997575 t : ℝ) * N⌋₊ ≠ 0 := fun w190203 => h0 <| by
    have hz : w394675 t = 0 := by ext k i; simpa [w190203] using Nat.le_floor (w023342 k i)
    have := w748890.w841073 t
    rw [hz, w748890.v450865] at this
    rw [(smul_eq_zero.1 this.symm).resolve_left (w431544 t)]
    exact v747052.Sub.w679744 S
  have hle := w748890.w204477 d hS hq (t := w394675 t) fun k i => Nat.le_floor (w023342 k i)
  rw [w748890.w715016 (w431544 t) (w748890.w841073 t)] at hle
  have w463900 : Real.log ⌊(w997575 t : ℝ) * N⌋₊ ≤ Real.log (w997575 t) + Real.log N := by
    rw [← Real.log_mul hD.ne' hN.ne']
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (Nat.floor_le (by positivity))
  unfold w921249
  nlinarith [mul_le_mul_of_nonneg_left w463900 (w322504.w847496 (M := A.M) (S.map t : A.M.Sub κ))]
theorem v281426 (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  have e : A.v918804 (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (w550236 S S') =
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ S S' := by simp only [v746865.v918804, v746865.w241798]
  linarith [w748890.v281426 d hS hS']

private theorem w510213 [DecidableEq ι] (hS : A.v968609 S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : w027489 t (|(c : ℝ)| ^ e)) :
    w322504.w553964 S * Real.log |(c : ℝ)| - 2 * w894435 (Fintype.card κ + Fintype.card ι) ≤ d.w921249 S l := by
  have hce : c ^ (e + 1) ≠ 0 := pow_ne_zero _ hc
  have hm := d.w912273 hS t l
  rw [h, d.w372065 hS _ hce, d.w092019 hS, v747052.Sub.v117787, v747052.Sub.w956577 (Ne.isUnit hce),
    v747052.Sub.w814341, inf_bot_eq, d.w384732 v746865.w870049 (v747052.Sub.v985778 _), Rat.cast_pow, abs_pow,
    Real.log_pow] at hm
  have hle := d.w843038 (v746865.w807091 l hS) (pow_pos (abs_pos.2 (by exact_mod_cast hc)) e) ht
  rw [v747052.Sub.v708928, h, v747052.Sub.w583701 (Ne.isUnit hce), v747052.Sub.v117787, Real.log_pow] at hle
  push_cast at hm hle
  nlinarith

private theorem w983261 {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h' a) (by positivity)

private theorem w711638 {p : ℤ × ℤ} {a b : ℤ} (hab : |a| ≤ |b|) (h : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) :
    ht p = Real.log |(b : ℝ)| := by
  have : a.natAbs ≤ b.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht, max_eq_right this, Nat.cast_natAbs, Int.cast_abs]
  · rw [ht, max_eq_left this, Nat.cast_natAbs, Int.cast_abs]

theorem v463046 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.v968609 S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    w322504.w553964 S * ht p - 2 * w894435 (2 * e + 1) ≤ d.w921249 S (w904492.w271316 (p.2 : ℚ) (-p.1) e) := by
  have hcard : Fintype.card (Fin (e + 1)) + Fintype.card (Fin e) = 2 * e + 1 := by simp; ring
  rcases le_total |p.1| |p.2| with h | h
  ·
    have hc : p.2 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.1)).1 (by simpa [h0] using h), h0] at hp
    have key := d.w510213 hS (l := w904492.w271316 (p.2 : ℚ) (-p.1) e)
      (t := (p.2 : ℚ) • w904492.w369979 (p.2 : ℚ) (-p.1) e) (c := p.2) (by exact_mod_cast hc) (e := e)
      (by rw [Matrix.smul_mul, w904492.w998862, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, w904492.w369979, smul_eq_mul]
        split_ifs with hjm
        · rw [show (p.2 : ℚ) * ((-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j))) =
              (-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j) + 1) by ring]
          exact w983261 (α := (p.2 : ℚ)) (β := -(p.1 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_intCast, ← w711638 h (Or.inl ⟨rfl, rfl⟩)] at key
  ·
    have hc : p.1 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.2)).1 (by simpa [h0] using h), h0] at hp
    have key := d.w510213 hS (l := w904492.w271316 (p.2 : ℚ) (-p.1) e)
      (t := (-(p.1 : ℚ)) • w904492.w428476 (p.2 : ℚ) (-p.1) e) (c := -(p.1 : ℚ)) (by simpa using hc) (e := e)
      (by rw [Matrix.smul_mul, w904492.w008266, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, w904492.w428476, smul_eq_mul]
        split_ifs with hjm
        · rw [show (-(p.1 : ℚ)) * ((-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m))) =
              (-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m) + 1) by ring]
          exact w983261 (α := -(p.1 : ℚ)) (β := (p.2 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_neg, Rat.cast_intCast, abs_neg, ← w711638 h (Or.inr ⟨rfl, rfl⟩)] at key

end v622112
end w357961
