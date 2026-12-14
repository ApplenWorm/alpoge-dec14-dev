import P.M97579
import P.M22927
import P.M12641

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.T
open w901613.K
open E291425 (w687479)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (v954643 K N)}

theorem w589363 : w546555.w205635 := by
  intro δ b w196474
  obtain ⟨C₀, h₀⟩ : ∃ C₀, ∀ e ≤ δ ^ 2, 2 * (w901613.X.w841755 1 e + e) + w220534 1 (w901613.X.w841755 1 e + e) ≤ C₀ :=
    ⟨_, fun e h => Finset.le_sup (f := fun e => 2 * (w901613.X.w841755 1 e + e) + w220534 1 (w901613.X.w841755 1 e + e))
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have i := w497977.v011996
  have k := w497977.const
  have p1 := (i.add (k 1)).pow 2
  obtain ⟨c, hc⟩ := (((k (2 * C₀)).mul i).add (i.mul ((((((k 3).mul (i.mul (k b))).add (k ((b + 1) ^ 3))).add
    (((i.mul (k b)).add p1).mul (k b))).add (k 1)).add ((k b).mul ((((k 3).mul p1).mul (i.add (k 1))).add
      (((k 3).mul p1).pow 2)))))).v958648
  clear i k p1
  refine ⟨c + C₀ + δ ^ b + 2, fun n d hn q H j r t w733864 w477336 inv hH w744003 w555825 z => ?_⟩
  have mp := fun i => v654092 (d.C.C i)
  have D1 : 0 < d.D := (mp 0).trans_le (d.C.le 0 (Nat.zero_le _))
  have w930011 : (1 : ℝ) ≤ δ ^ d.J := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
  obtain ⟨w565506, w383021⟩ := d.one
  have H0 : 0 ≤ H := (w955610.w663510 _).trans hH
  obtain rfl | t0 := eq_or_ne t 0
  · exact w214858.trans_le (by positivity)
  have w521249 : b ≤ d.J := (Nat.pow_le_pow_iff_right w196474).1
    (le_trans (by omega) ((Nat.le_mul_of_pos_right n (Nat.pow_pos D1)).trans d.w641148))
  have w902116 : ∀ i ≤ 3 * d.J, ∀ x, x ≤ n → v893965 (x * d.D) (d.C.X i) := fun i a x y => (d.C.gen i a).1.mono (Nat.mul_le_mul y
    ((Nat.le_mul_of_pos_left _ Module.finrank_pos).trans (Nat.le_self_pow (by omega) _))) subset_rfl
  let s : ℕ → v954643 w687479 1 := fun i => i.rec t fun i y => ((d.C.φ (j + i)).map d.σ).v089970 y
  have hs : ∀ i, j + i ≤ 3 * d.J → s i ≠ 0 ∧
      (∃ c : w687479, (d.C.C (j + i)).v749107 (s i) = c • (d.f.up d.σ)^[i] ((d.C.C j).v749107 t)) ∧ δ ^ i *
        (d.C.m j * v156560 t - d.D * (C₀ * (d.τ + 1))) ≤ d.C.m (j + i) * v156560 (s i) - d.D * (C₀ * (d.τ + 1)) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨t0, ⟨1, (one_smul _ _).symm⟩, by rw [pow_zero, one_mul]; rfl⟩
    | succ i ih =>
      intro a
      obtain ⟨a1, ⟨c, a2⟩, a3⟩ := ih (by omega)
      obtain ⟨c', w560602⟩ := w179702 d.C (j := j + i) a (s i)
      obtain ⟨w747348, w583709, w462446, -⟩ := d.C.step (j + i) a
      refine ⟨v838904.w928304 _ a1, ⟨c' * c ^ δ, w560602.trans ?_⟩, ?_⟩
      · rw [a2, Function.iterate_succ_apply', ← smul_smul]
        exact congrArg _ (funext fun l => by
          simp only [w201436.up, ← eval_map, v565175 ((d.f.hom l).map d.σ), Pi.smul_apply, smul_eq_mul])
      have := h₀ _ w583709
      have w810668 := (w086519 (σ := d.σ) (Nat.pos_of_ne_zero fun w => (Nat.mul_pos (show 0 < δ by omega)
        (mp (j + i))).ne' (by rw [← w747348, w, zero_mul])) w462446
        ((w902116 _ (by omega) _ (by omega)).mono (Nat.le_mul_of_pos_right _ D1) subset_rfl) (d.low _ (by omega)) (d.low _ a)
        a1).trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_add_le_right this)) (by positivity)) _)
      have w623347 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (d.C.le _ a)) (show 0 ≤ C₀ * (d.τ + 1) by positivity)
      have w355749 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ δ by exact_mod_cast w196474)
        (show 0 ≤ d.D * (C₀ * (d.τ + 1)) by positivity)
      replace w810668 := mul_le_mul_of_nonneg_left w810668 (d.C.m (j + i + 1)).cast_nonneg
      rw [← mul_assoc, ← Nat.cast_mul, mul_comm (d.C.m _), w747348, Nat.cast_mul] at w810668
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left a3 δ.cast_nonneg).trans ?_
      change _ ≤ d.C.m (j + i + 1) * v156560 (v838904.v089970 _ _) - _
      change (d.C.m (j + i + 1) : ℝ) * _ ≤ _ at w623347
      linarith
  have u := w733864.2.aeval _ (v838904.v957874 d.g).hom
  have u0 := (v838904.v957874 d.g).w346953 one_pos w733864.1
  obtain ⟨i, hi⟩ : ∃ i : Fin (b + 1), ¬ map d.σ (d.C.C (j + (d.J + i))).q ∣ bind₁ (v838904.v957874 d.g).F q := by
    by_contra! w
    have := (totalDegree_le_of_dvd_of_isDomain (Fintype.prod_dvd_of_isRelPrime (fun i l e =>
      (d.C.C _).prime.irreducible.isRelPrime_iff_not_dvd.2 fun x => e (Fin.ext (by
        have := d.C.ne _ (by omega) _ (by omega) (w563627 _ _ ((d.C.C _).prime.associated_of_dvd (d.C.C _).prime x))
        omega))) w) u0).trans u.totalDegree_le
    rw [(IsHomogeneous.prod _ _ _ fun i _ => (d.C.C _).hom.2.map d.σ).totalDegree
      (Finset.prod_ne_zero_iff.2 fun i _ => (d.C.C _).prime.ne_zero)] at this
    have := (Finset.card_nsmul_le_sum _ _ 1 fun i _ => mp _).trans this
    simp at this
    omega
  have lv : j + (d.J + i) ≤ 3 * d.J := by omega
  have w401937 := d.C.le _ lv
  obtain ⟨-, ⟨c', a2⟩, a3⟩ := hs _ lv
  obtain ⟨y, ρ, w873201, e, hy⟩ := w623790 (d.C.C (j + (d.J + i))) ((w902116 _ lv 2 (by omega)).mono (by omega) subset_rfl)
    (d.low _ lv) d.g (by positivity) fun x a => d.flat _ (by
      obtain ⟨k, l, c, kl, w⟩ := ((d.C.gen _ lv).2 x a).2
      have sc := fun n => Function.Semiconj.iterate_right (f := (d.σ ∘ ·)) (ga := d.f.v089970) (gb := d.f.up d.σ)
        (fun x => funext fun i => eval₂_comp _ _ _) n fun l => eval x ((d.C.C (j + (d.J + i))).ι l)
      refine ⟨k, l, d.σ c, kl, ?_⟩
      rw [show (d.C.C _).v749107 (d.σ ∘ x) = d.σ ∘ _ from funext fun l => (eval₂_comp _ _ _).symm, ← sc, ← sc, w]
      exact funext fun _ => map_mul d.σ _ _)
  have ev : ∀ x, eval x (bind₁ (w727134 y) q) = ρ ^ q.totalDegree * eval (d.g.1 *ᵥ (d.C.C _).v749107 x) q := fun x => by
    rw [w979088, e, v565175 w733864.2]
  have w560602 := w299131 w733864.2 y (fun w => hi (w862466 _ u (MvPolynomial.funext fun x => by
    rw [w331151, v838904.w339930, v838904.w760741, map_zero]
    exact (mul_eq_zero.1 ((ev x).symm.trans (by rw [w, map_zero]))).resolve_left (pow_ne_zero _ w873201)))) (t := s (d.J + i)) (by
    rw [ev, a2, mulVec_smul, v565175 w733864.2, Nat.le_induction (P := fun l _ => eval (d.g.1 *ᵥ (d.f.up d.σ)^[l]
      ((d.C.C j).v749107 t)) q = 0) z (fun l _ h => Function.iterate_succ_apply' _ _ _ ▸ inv _ h) _ (by omega), mul_zero,
      mul_zero])
  have w531508 : v156560 (s (d.J + i)) ≤ w022064 b d.D + (H + b * (3 * (d.D + 1) ^ 2 * (d.U + d.D * d.τ) + (3 * (d.D + 1) ^ 2) ^ 2)) :=
    w560602.trans (add_le_add (Nat.cast_le.2 (by unfold w022064; gcongr)) (add_le_add hH (mul_le_mul (Nat.cast_le.2 w477336)
      (hy.trans (by gcongr)) (w901613.X.w652942 _) b.cast_nonneg)))
  replace hc : (2 * C₀ * d.D + d.D * (w022064 b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) : ℝ) ≤
      (c + C₀ + δ ^ b + 2 : ℕ) * d.D ^ (c + C₀ + δ ^ b + 2) := by
    exact_mod_cast (hc _ D1).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right D1 (by omega)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  have w744651 : 0 ≤ (d.U + H) / δ ^ d.J := by positivity
  have T1 : d.τ + (d.U + H) ≤ δ ^ (d.J + i) * (d.τ + (d.U + H) / δ ^ d.J) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (by omega))
      (Nat.le_add_right d.J i)) (by positivity))
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) w930011) _
  generalize (d.U + H) / δ ^ d.J = W at *
  have w142267 : v156560 (s (d.J + i)) ≤ (w022064 b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) *
      (d.τ + (d.U + H)) := by
    rw [add_mul, add_mul, add_assoc, mul_assoc, add_mul, mul_assoc _ _ (_ + _), add_comm (d.D : ℝ) 1, add_mul 1]
    rw [add_comm (d.D : ℝ) 1] at w531508
    refine w531508.trans (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) ?_)
    gcongr
    exacts [by linarith, by linarith, by linarith, le_mul_of_one_le_right (by positivity) (by linarith)]
  have a7 := le_of_mul_le_mul_left ((a3.trans (sub_le_self _ (by positivity))).trans ((mul_le_mul (Nat.cast_le.2 w401937)
    (w142267.trans (mul_le_mul_of_nonneg_left T1 (by positivity))) (w901613.X.w652942 _) (Nat.cast_nonneg _)).trans_eq (by
      rw [← mul_assoc, mul_left_comm]))) (by positivity)
  have w955566 : v156560 t ≤ d.C.m j * v156560 t := le_mul_of_one_le_left (w901613.X.w652942 _) (Nat.one_le_cast.2 (mp j))
  change v156560 t ≤ _
  nlinarith [mul_nonneg (mul_nonneg d.D.cast_nonneg C₀.cast_nonneg) (show 0 ≤ d.τ - 1 + 2 * W by linarith)]
theorem w877276 : w546555.w759500 := fun _ => w589363

end w901613.T
