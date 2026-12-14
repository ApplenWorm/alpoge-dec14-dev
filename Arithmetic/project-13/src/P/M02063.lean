module

public import P.M34255

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w266426
open Flat (w844658)

theorem w529570 (j : ℕ) : 0 < v489123 j := Real.sqrt_pos.2 (by positivity)

theorem w849464 (j : ℕ) : v489123 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem w919663 : Tendsto v489123 atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def v187697 (j : ℕ) : ℝ := √(v489123 j)

theorem w781547 (j : ℕ) : 0 < v187697 j := Real.sqrt_pos.2 (w529570 j)

theorem w834976 : Tendsto v187697 atTop (𝓝 0) := Real.sqrt_zero ▸ w919663.sqrt

theorem w724371 (x : ℝ) : ∀ᶠ j in atTop, -v187697 j ≤ x * v489123 j := by
  have h : Tendsto (fun j => x * v187697 j) atTop (𝓝 0) := by simpa using w834976.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : v187697 j * v187697 j = v489123 j := Real.mul_self_sqrt (w529570 j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (v187697 j)]
  exact mul_le_mul_of_nonneg_right hj (w781547 j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def w999588 (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * v489123 j

def v957874 (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := v489123 j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def w281506 (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : v879065 (w242071 (n j)) :=
  w444685 (n j) (v023688 (v187697 j)) (w273546 (w999588 e j ξ)) (-v957874 n e j ξ - v187697 j / 2 * Real.log (Fintype.card (w242071 (n j))))

theorem w563347 (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (w281506 n e ξ j).up h =
    w444685 (n j) (v023688 (v187697 j)) (w273546 (w999588 e j ξ))
      (-v957874 n e j ξ + h - v187697 j / 2 * Real.log (Fintype.card (w242071 (n j)))) :=
  congrArg (w444685 (n j) (v023688 (v187697 j)) (w273546 (w999588 e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem w671871 : w023300 atTop (w281506 n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : v297605)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => v187697 j + (∑ r, |ξ r / √(e r)|) * v489123 j) atTop (𝓝 0) := by
    simpa using w834976.add (w919663.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => v879065.w806102 _) (fun j => ?_) hlim
  have : Nonempty (w281506 n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * v489123 j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (w529570 j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (w781547 j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (w529570 j).le
    rw [w999588, abs_mul, abs_of_pos (w529570 j)]
    linarith [w781547 j]

theorem w164079 (j : ℕ) (ξ w005195 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    w273546 (w999588 e j ((1 - θ) • ξ + θ • w005195)) = (1 - θ) • w273546 (w999588 e j ξ) + θ • w273546 (w999588 e j w005195) := by
  funext r
  ext i
  fin_cases i
  · simp [w273546, w999588]
    ring
  · simp [w273546]

theorem w114664 (j : ℕ) (ξ w005195 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    v957874 n e j ((1 - θ) • ξ + θ • w005195) = (1 - θ) * v957874 n e j ξ + θ * v957874 n e j w005195 := by
  simp only [v957874, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem w759093 (j : ℕ) (ξ w005195 : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (w281506 n e ((1 - θ) • ξ + θ • w005195) j).up ((1 - θ) * h + θ * h') =
      w444685 (n j) (v023688 (v187697 j)) ((1 - θ) • w273546 (w999588 e j ξ) + θ • w273546 (w999588 e j w005195))
        ((1 - θ) * ((w281506 n e ξ j).up h).w579066 + θ * ((w281506 n e w005195 j).up h').w579066) := by
  rw [w563347, w563347, w563347, w164079, w114664]
  congr 1
  simp only [w444685]
  ring

def v809032 (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem w358170 (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : v809032 θ a a a :=
  Tag.ext (by module) (by ring)

theorem w523453 {𝒰 : Filter ℕ} [𝒰.NeBot] {r : w879198 _ _} (hr : w180259 F 𝒰 1 (w281506 n e) (w281506 n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' w019165 : κ → Tag _} {a a' w482932 : ι → Tag _} (hb : ∀ k, v809032 θ (b k) (b' k) (w019165 k))
    (ha : ∀ i, v809032 θ (a i) (a' i) (w482932 i)) :
    (r.N w019165 w482932 m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr w019165 w482932 m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have w908846 := funext fun k => (congrArg₂ (fun ζ h => (w281506 n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (w019165 k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (w759093 n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (w281506 n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (w482932 i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (w759093 n e j _ _ _ _ θ)
  rw [w908846, hcol]
  exact w403829 F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem v543941 : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem w471257 (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * v489123 j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have w432456 : Tendsto (fun j => √(1 ^ 2 + (d * v489123 j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((w919663.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div w432456 two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * v489123 j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * v489123 j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * v489123 j) ^ 2) = s at hsq
  rw [mul_pow, w849464] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem w174330 (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (v908891 1 (w281506 n e ζ j) (w281506 n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => w471257 hn r (ξ r / √(e r) - ζ r / √(e r))
  have w107972 : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [w107972] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [v543941 he hn, eventually_all.2 fun r => w724371 (ξ r / √(e r)),
    eventually_all.2 fun r => w724371 (ζ r / √(e r))] with j hpos hξ hζ
  have w974735 : ∀ x : ℝ, (!₂[x, 0] : v297605) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have w342358 : ∀ r, w844658 ![v023688 (v187697 j), w273546 (w999588 e j ξ) r, v023688 (v187697 j) + !₂[0, 1], w273546 (w999588 e j ζ) r + !₂[0, 1]] =
      (w999588 e j ξ r + w999588 e j ζ r + 2 * v187697 j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * v489123 j) ^ 2)) / 2 := fun r => by
    rw [v023688, w273546, w273546, w974735, w974735, w999588, w999588, w620537 (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [w281506, w281506, w233482 F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, w185613 hpos]
  simp only [w342358, v957874, w999588, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem w742527 {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : w879198 _ _} (hr : w180259 F 𝒰 1 (w281506 n e) (w281506 n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (w482381 1 (fun k => (w890221 (n j) j (b k).c).up (-(b k).h))
      (fun i => (w890221 (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have w890221 : ∀ (ξ : Fin q → ℝ) j h, (w281506 n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      w444685 (n j) (v023688 (v187697 j)) (w273546 fun i => ξ i * v489123 j) (-(v489123 j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        v187697 j / 2 * Real.log (Fintype.card (w242071 (n j)))) := fun ξ j h => by
    have w651705 : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [w563347]
    unfold w999588 v957874
    simp only [w651705]
  simp only [one_mul, Function.comp_apply, Tag.map, w890221] at hL
  have w128125 : Tendsto (fun j => Real.exp (-(v187697 j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((w834976.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((v543941 he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (w242071 (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    w279606 F (n := n j) m (fun k i => (b k).c i * v489123 j)
      (fun k => -(v489123 j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * v489123 j)
      (fun k => -(v489123 j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (w781547 j)
      (fun k i => mul_nonneg (hb k i) (w529570 j).le) fun k i => mul_nonneg (ha k i) (w529570 j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul w128125) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end w357961.v174784.w266426
