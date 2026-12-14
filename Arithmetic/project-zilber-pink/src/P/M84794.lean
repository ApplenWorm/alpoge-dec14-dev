import P.M39001
import P.M89270
import P.M99387
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.H
open Matrix Complex Filter Topology
open W (w225675 w093127 w039537 w921278 w739545 w409063)
open w964983 (v376252 w595371 v930430 w731612 w379299 w488775 w854751)
open N (v298013 w165337)
open N.w019269 (w508730 w863079 w356276 w402188)
open w964983.Y (w007744 v554185 w754151 w911380 w354353 w038680 w241474 w043041 w697322 w341187 w766587 w868153)
open w964983.P (w733844 w611667 w350410)
open U
open scoped N.w931005
theorem w439364 (u : w444407) (w036286 : w660183) (qx : w751264) : w731156 := fun n => by
  obtain ⟨c₂, -, w036286⟩ := w036286 n
  obtain ⟨c₃, -, ry⟩ := w294769 n
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u (c₂ + (c₃ + 4)) n
  refine ⟨c, fun D X l s d Γ Y t B k κ f v a tt ⟨q, q0, w087246, w807418⟩ w450000 hf b y m w408590 => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + Y + B + k + κ) l s (d.trans (by exact_mod_cast (by omega : X ≤ X + Y + B + k + κ))) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := w873925 a
  have w277076 : w921278 T t := ⟨q, q0, by omega, w807418⟩
  have e := w933095 (by omega) S r.1 w277076 m.2
  obtain ⟨P, b', ψ, -, K, w445233⟩ := w659545 S
  have ex : w093127 t *ᵥ x = x := by
    have := w054271 (h := -h) r.1 (by rw [mulVec_neg, e]) m.2
    rwa [w445233, v037707] at this
  obtain ⟨s', τ, κ', F, -⟩ := L.w409144 _ D.L x (L.w915505 K.1) h ((L.w926741 D x K.1).2.1.ge S.pt.2.2.1)
  have s0 : 0 < s' := Nat.pos_of_ne_zero fun z => w408590 (by
    subst z
    rw [S.pt.2.2.2, F.sum.trans (Fin.sum_univ_zero _), L.w611040, NormedSpace.exp_zero, one_mulVec]
    exact K.w717044 (by exact_mod_cast t2))
  obtain ⟨a', j, n1, w570428⟩ := (w036286 D l T _ y x h s' τ κ' (by omega) S F).2.2.2 t s0 r tt w277076 ex e
  have w074002 := K.2.1
  have w744651 : (0 : ℝ) < T ^ 2 := by positivity
  obtain ⟨β, p, p1, p2, -, w182631⟩ := ry D l a' j (T ^ 2) y m.1 w744651 (by
    rw [pow_add, mul_assoc, mul_le_iff_le_one_right (by positivity), pow_add] at w570428
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w548571 le_rfl w074002) (by positivity))
      (w564210 y _ ▸ (w130284 m.1).w374192 _)).trans w570428)
  replace w182631 : ∀ z : ℂ, -2 * T ^ 2 < z.im → w165337 D (G a' (Pi.single j 1) z) y (β z) ∧
      v376252 D (β z) * ‖D.w825404 (G a' (Pi.single j 1) z) y‖ ^ 2 = p z.im * v376252 D y := fun z h => by rw [w648397]; exact w182631 z h
  clear w036286 ry u
  obtain ⟨γ, g1, w731638⟩ := w391801 a' j
  obtain ⟨w, w579066, w247127, w187560, w850106⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero v.2.1.ne' g1
  have cm : ∀ z, Commute ((w093127 t).map ofReal) (G a' (Pi.single j 1) z) := fun z => by
    have k : Commute ((w093127 t).map ofReal) (D.w046811 (w283547 (a'.N j))) := by
      rw [Commute, SemiconjBy, N.w019269.w307075, ← v817012, ← v817012, r.1.2, show w093127 t *ᵥ _ = _ from n1]
    rw [w528688, w115279]
    exact ((Commute.one_right _).add_right (k.smul_right _)).add_right (((k.pow_right 2).smul_right _).smul_right _)
  have fx : ∀ z : ℂ, -2 * T ^ 2 < z.im → β z ∈ w409063 D (w093127 t) := fun z hz => ⟨(w182631 z hz).1.1, by
    have k := ((v990159 D).2.1 _ r).2
    have A := (w354353 w109143 m.1 (w667625 _ _ z) (w182631 z hz).1 (w731153 r.1)).1 (k _ (w182631 z hz).1.1)
    have B := k y m.1
    rw [m.2] at B
    rw [cm, ← w354353 w109143 m.1 (w731153 r.1) B (w667625 _ _ z)] at A
    exact (w911380 w109143 m.1 (w667625 _ _ z) A).symm.trans (w911380 w109143 m.1 (w667625 _ _ z) (w182631 z hz).1)⟩
  have w729349 : w277309 (γ ^ w) * t = t * w277309 (γ ^ w) := Matrix.ext fun i i' => by
    have := congrFun₂ (w731638 w ▸ cm _ : Commute ((w093127 t).map ofReal) (v930430 D (γ ^ w))).eq i i'
    simp only [mul_apply, map_apply, w093127, v930430, w277309, ofReal_ratCast] at this ⊢
    refine Rat.cast_injective (α := ℂ) ?_
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this.symm
  have w586492 := pow_nonneg (w820551 m.1).le k
  have key : ∀ z : ℂ, -2 * T ^ 2 < z.im → ‖w146112 a' (Pi.single j 1) k f y z * √(v376252 D y ^ k)‖ ^ 2 * p z.im ^ k ≤ 1 := fun z hz => by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt w586492, mul_assoc, ← mul_pow, mul_comm (v376252 D y),
      ← (w182631 z hz).2, w915672 m.1 (w182631 z hz).1, w568782 m.1 (w182631 z hz).1]
    exact pow_le_one₀ w923726 (b _ (fx z hz))
  have w' : (0 : ℝ) < 6 * w := by positivity
  have Q := qx (fun z => w146112 a' (Pi.single j 1) k f y z * √(v376252 D y ^ k)) (T ^ 2) (6 * w) (Real.exp k) w744651 w'
    (fun z hz => ((w899878 m.1 (w182631 z hz).1 hf.1.1).differentiableAt.mul_const _).differentiableWithinAt)
    (fun z hz => congrArg (· * _) (w064028 m.1 (w182631 z hz).1 (w206181 w850106) (w731638 w) (hf.2 _ w187560 w729349 _ (fx z hz))))
    (fun z hz => by
      have w456038 := key z (by linarith)
      rw [hz] at w456038
      have w475049 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p2 k) (sq_nonneg _)).trans w456038
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at w475049
      refine (abs_le_of_sq_le_sq' (w475049.trans ?_) (Real.exp_pos _).le).2
      rw [← Real.exp_one_pow, pow_right_comm]
      exact pow_le_pow_left₀ zero_le_two (by nlinarith [Real.add_one_le_exp 1]) k)
    (by
      have l1 : Tendsto (fun z : ℂ => p z.im ^ k) (comap im atTop) atTop := (tendsto_pow_atTop w450000.ne').comp (p1.comp tendsto_comap)
      refine squeeze_zero_norm' (a := fun z : ℂ => √((p z.im ^ k)⁻¹)) ?_ (by
        simpa only [Real.sqrt_zero, Pi.inv_apply] using l1.inv_tendsto_atTop.sqrt)
      filter_upwards [l1.eventually_gt_atTop 0, (tendsto_comap (f := im)).eventually_gt_atTop (-2 * T ^ 2)] with z w617143 w020316
      exact Real.le_sqrt_of_sq_le (by rw [inv_eq_one_div, le_div_iff₀ w617143]; exact key z w020316))
  rw [w879900 _ _ m.1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_add] at Q
  refine Q.trans (Real.exp_le_exp.2 ?_)
  have w456038 : (k : ℝ) + κ ≤ T := by exact_mod_cast (by omega : k + κ ≤ T)
  have w475049 : (w : ℝ) ≤ T := by exact_mod_cast (by have := w247127.trans v.2.2; omega : w ≤ T)
  have : (k : ℝ) + κ ≤ 2 * Real.pi * T ^ 2 / (6 * w) := (le_div_iff₀ w').2 (by
    nlinarith [mul_le_mul w456038 w475049 w.cast_nonneg T.cast_nonneg, mul_le_mul_of_nonneg_right Real.pi_gt_three.le w744651.le])
  linarith
theorem w412795 : w049892 := fun _ u _ r q _ => w439364 u r q
end w581521.w926680.H
