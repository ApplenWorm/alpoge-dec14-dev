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

theorem w075866 (m : ℕ) : 0 ≤ w894435 m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem w818903 : Monotone w894435 := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [w894435] using w075866 n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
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

theorem w776750 (hS : A.v968609 S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : w837720 ℚ t' = (q : ℚ) • t) :
    d.w921249 S t = d.w907786 S t' - w322504.w553964 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (w997575 t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (w270838 t).ne'
  have common : (w997575 t : ℤ) • t' = q • w394675 t := v889877 <| by
    rw [w295454, w295454, h, w841073, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := w713460 d hS hd t'
  rw [common, w713460 d hS hq, w715016 (Int.cast_ne_zero.2 hq) h,
    w715016 (Nat.cast_ne_zero.2 (w270838 t).ne') (w841073 t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [w921249]
  linarith
theorem w830389 (hS : A.v968609 S) (t : Matrix κ ι ℤ) : d.w921249 S (w837720 ℚ t) = d.w907786 S t := by
  simpa using d.w776750 hS (t := w837720 ℚ t) (t' := t) one_ne_zero (by simp)
theorem w372065 (hS : A.v968609 S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.w921249 S (q • t) = d.w921249 S t + w322504.w553964 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := w876982 t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : w837720 ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [w295454, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have w463900 : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.w776750 hS (mul_ne_zero ha hd) hu', d.w776750 hS ha hu, w713460 d hS hn,
    v747052.Sub.w583701 hq.isUnit, w715016 (Int.cast_ne_zero.2 ha) hu, w463900, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem w092019 [DecidableEq ι] (hS : A.v968609 S) : d.w921249 S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← v719688, d.w830389 hS, w852024 d (one_mul 1), v746865.w373349, v719688, v747052.Sub.v117787, sub_self]
theorem w384732 (hS : A.v968609 S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.w921249 S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := w876982 t
  rw [d.w776750 hS hq hu, w064616 d ((w715016 (Int.cast_ne_zero.2 hq) hu S).trans h), h, w322504.w629957, zero_mul,
    sub_zero]
theorem w732075 (hS : A.v968609 S) {t t' : Matrix κ ι ℚ} (h : S ≤ v747052.Sub.v663963 (t - t') ⊥) :
    d.w921249 S t = d.w921249 S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := w148852 t t'
  have h' : S ≤ v747052.Sub.v663963 (w837720 ℚ u - w837720 ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, v747052.Sub.w956577 (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.w776750 hS hq hu, d.w776750 hS hq hu', w819844 d h', v094646 h]
theorem w689042 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.v968609 S) (hS' : A.v968609 S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.w921249 (w550236 S S') (Matrix.fromBlocks t 0 0 t') = d.w921249 S t + d.w921249 S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := w148852 t t'
  have h : w837720 ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [w969091, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.w776750 (w999643 hS hS') hq h, d.w776750 hS hq hu, d.w776750 hS' hq hu', w006076 d hS hS',
    v747052.Sub.w264154, w322504.w008455]
  ring
theorem w135930 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.v968609 S)
    (t : Matrix κ ι ℚ) : d.w921249 (v639631 e S) (t.submatrix f.symm e.symm) = d.w921249 S t := by
  obtain ⟨q, u, hq, hu⟩ := w876982 t
  have h : w837720 ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.w776750 (w807091 _ hS) hq h, d.w776750 hS hq hu, w885203 d e f hS, w402409, w500783]
theorem w605089 (g : w354531 v642603) (hS : A.v968609 S) (t : Matrix κ ι ℚ) :
    d.w921249 ((A.act.hom g).app ι S) t = d.w921249 S t := by
  rw [w921249, w921249, w647656 d g hS, ← (A.act.hom g).w169061, A.w610832]
theorem w587076 [DecidableEq κ] (hS : A.v968609 S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.w921249 S (p * t) = d.w921249 S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, w573381⟩ := w148852 t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : w837720 ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [v146168, hu, w573381, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have w557112 : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← w837720, w573381, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (w557112 ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) w557112
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← v747052.Sub.v708928, ht]
    exact v747052.Sub.v554012 (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.w776750 hS (mul_ne_zero hq hq) h, d.w776750 hS hq hu,
    w530591 d hS ((w715016 (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, w322504.w038050, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem w912273 (hS : A.v968609 S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.w921249 S (s * t) + d.w921249 (S ⊓ v747052.Sub.v663963 (s * t) ⊥) t = d.w921249 S t + d.w921249 (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, w573381⟩ := w148852 t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : w837720 ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [v146168, hu, w573381, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := w808305 d hS v u
  rw [v933488 (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, w715016 hq' hu] at hmul
  have hlg := w322504.w361357 s (S.map t : A.M.Sub κ)
  rw [← v747052.Sub.w394889, v747052.Sub.v915491, v747052.Sub.v708928] at hlg
  rw [d.w776750 hS (mul_ne_zero hq hq) h, d.w776750 hS hq hu, d.w776750 (w807091 t hS) hq w573381,
    d.w776750 (w067405 hS (w258868 _ w870049)) hq hu, v747052.Sub.v708928, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem w367085 [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.w921249 (w550236 S S') (Matrix.fromCols t t') = d.w921249 S t -
      d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := w148852 t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := w999643 hS hS'
  have hcols : w837720 ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [w443614, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.w776750 hX hq hcols, d.w776750 hS hq hu, w676713 d hS hS' (by rwa [w715016 hq' hu, w715016 hq' hu']),
    v933488 hq' hcols, v747052.Sub.w182493, sup_eq_left.2 h, ← v450865, ← v719688, ← w443614,
    d.w830389 (w067405 hX (w258868 _ w870049))]
  ring

theorem w843038 (hS : A.v968609 S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : w027489 t N) :
    d.w921249 S t ≤ w322504.w553964 (M := A.M) (S.map t) * Real.log N + 2 * w894435 (Fintype.card ι + Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := w876982 t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ v232916 u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : v232916 u = 0
  · have w407711 : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← w715016 hq' hu, w407711, v746865.w373349, v450865, v747052.Sub.w679744]
    rw [d.w384732 hS hbot, hbot, w322504.w629957, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (w075866 _)
  have w480655 : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (v232916 u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) w480655.le
  have w463900 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul w480655.ne' hN.ne'] at w463900
  have hK := w204477 d hS h₀ entry
  rw [w715016 hq' hu] at hK
  have := mul_le_mul_of_nonneg_left w463900 (w322504.w847496 (M := A.M) (S.map t))
  rw [d.w776750 hS hq hu]
  linarith
theorem v281426 (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [w241798]
  exact w748890.v281426 d hS hS'
private theorem w510213 [DecidableEq ι] (hS : A.v968609 S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : w027489 t (|(c : ℝ)| ^ e)) :
    w322504.w553964 S * Real.log |(c : ℝ)| - 2 * w894435 (Fintype.card κ + Fintype.card ι) ≤ d.w921249 S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.w912273 hS t l
  rw [h, v747052.Sub.w956577 hu, v747052.Sub.w814341, inf_bot_eq, d.w384732 w870049 (v747052.Sub.v985778 l),
    d.w372065 hS _ (pow_ne_zero _ hc), d.w092019 hS, v747052.Sub.v117787, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.w843038 (w807091 l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [v747052.Sub.v708928, h, v747052.Sub.w583701 hu, v747052.Sub.v117787, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem w983261 {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem v463046 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.v968609 S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    w322504.w553964 S * ht p - 2 * w894435 (2 * e + 1) ≤ d.w921249 S (w904492.w271316 (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [v747052.Sub.w791961 S ⊥, d.w384732 w870049 (v747052.Sub.v985778 _), w322504.w629957, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (w075866 _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine w510213 d hS (Int.cast_ne_zero.2 h₂) (w904492.w998862 _ _ _) fun j m => ?_
    rw [w904492.w369979]
    split_ifs with hjm
    · exact w983261 hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine w510213 d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (w904492.w008266 _ _ _) fun j m => ?_
    rw [w904492.w428476]
    split_ifs with hjm
    · exact w983261 hle (by omega)
    · simp

end v622112
end w357961
