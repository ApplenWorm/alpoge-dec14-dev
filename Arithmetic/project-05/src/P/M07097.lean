module

public import P.M49581
public import P.M74262
import P.M76341
import P.M88110
import P.M64247
import P.M77897

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem w979658 {N : w322504.{0} K} (d : w322504.w976979 M N) (D : v999155 M k) (D' : v999155 N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.w392085 (D.z v)) (e : ℕ) : d.w779923 _ (D.w915440 e) ≤ D'.w915440 e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.w779923 _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (w741098 (D.g v) e).det := (w879700 (D.det v) e).isUnit
  rw [d.w533253 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact v747052.Sub.v146988 _ (le_iInf (α := N.Sub _) fun j =>
    ((d.w779923 _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace v999155
variable (D : v999155 M k)
theorem w567093 (p : K × K) (a : ℝ) : (D.v565840.v892529 p).step a = (D.w629235 (D.v498322 a)).v892529 p := rfl
private theorem w647229 (p : K × K) (j : ℕ) : (D.v565840.v892529 p).step (D.w492462 - j) = (D.w629235 (j + 1)).v892529 p := by
  rw [w567093, w043232.w533011]
theorem w775319 {p : K × K} (hp : D.w932892 p) : D.v565840.v892529 p = D.v892529 p :=
  w560912.ext (funext fun a => by rw [w567093, D.w203641 _ hp, D.w542641 hp])
set_option linter.unusedVariables false in
theorem w093978 {p : K × K} (hp : p ≠ 0) : w327685 (D.v565840.v892529 p) D.w492462 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [w567093, v498322, Int.ceil_intCast]
  · have := D.w647229 p (2 * D.w492462)
    rwa [w043232.w759288 D (Nat.lt_succ_self _), w657597.w166962,
      show (D.w492462 - (2 * D.w492462 : ℕ) : ℝ) = -D.w492462 by push_cast; ring] at this
  · have : D.v498322 (D.w492462 + 1) = 0 := by
      rw [v498322, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [w567093, this, w043232.w155779, w657597.w166962]
theorem w933723 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w322504.w553964 (D.w915440 e) = ∑ j ∈ Finset.range e, w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) := by
  have w028214 : ∀ j, D.w687699 (j + 1) = w322504.w553964 (D.w915440 (j + 1)) - w322504.w553964 (D.w915440 j) := fun _ => rfl
  simp only [w647229, w657597.w453610 _ hp, w541162, w028214]
  rw [Finset.sum_range_sub fun e => w322504.w553964 (D.w915440 e), w151658.w207618, sub_zero]
theorem w818702 {p : K × K} (hp : p ≠ 0) : (D.v565840.v892529 p).v463997 = ∑ v, (D.z v).v463997 := by
  have hermite := D.w872725 0
  rw [zero_add, D.w933723 hp, ← (D.w093978 hp).w499633, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem w584842 {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.w492462), w322504.w553964 (D.w915440 (e + 1)) =
    (w225675 (D.v565840.v892529 p) ^ 2 + (2 * D.w492462 + 1) * ∑ v, (D.z v).v463997 + D.w492462 * (D.w492462 + 1) * M.v296260) / 2 := by
  have first := (D.w093978 hp).w499633
  have split : 2 * ∑ j ∈ Finset.range (2 * D.w492462), ((2 * D.w492462 : ℕ) - j : ℝ) * w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) =
      ∑ j ∈ Finset.range (2 * D.w492462), (2 * (D.w492462 - j : ℝ) - 1) * w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) +
        (2 * D.w492462 + 1) * ∑ j ∈ Finset.range (2 * D.w492462), w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.w933723 hp, w043232.w184628]
  rw [(D.w093978 hp).w803044, ← D.w818702 hp]
  linear_combination split / 2 - (2 * D.w492462 + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem w399266 {𝔟 : w657597 M} (h : 𝔟.w015542) : Tendsto
    (fun e : ℕ => w322504.w553964 (M := M) (𝔟.b e ⊓ D.w915440 e) - (e - D.w492462) * 𝔟.v857391) atTop (𝓝 (D.w850399 𝔟)) := by
  have w515110 := 𝔟.w363276 D.g D.det D.w560302 (fun v => 2 * D.R v) fun v => w022620 (D.z v) (D.R v)
  have lim := (w515110.sub h.v840176).sub_const (D.w492462 * 𝔟.v857391)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [w086221, ← Finset.mul_sum, w492462]
    push_cast
    ring
  · simp only [w850399, w657597.w625229, w492462, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem w597048 {𝔟 : w657597 M} (h : 𝔟.w015542) {p : K × K} (hp : p ≠ 0) :
    D.w850399 𝔟 ≤ w530770 (w560912.v777704 (𝔟.v892529 p)) (D.v565840.v892529 p) := by
  refine le_of_tendsto (D.w399266 h) ((eventually_ge_atTop (2 * D.w492462)).mono fun e he => ?_)
  have w721853 := w043232.w895724 (D.w093978 hp) (𝔟.v892529 p) he
  simp only [w647229, 𝔟.w453610 hp] at w721853
  linarith [w043232.w552310 D 𝔟 hp e]
private theorem w429924 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    w530770 (w560912.v777704 ((D.w629235 e).v892529 p)) (D.v565840.v892529 p) = w322504.w553964 (D.w915440 e) - (e - D.w492462) * D.w687699 e := by
  have w721853 := w043232.w895724 (D.w093978 hp) ((D.w629235 e).v892529 p) (Nat.le_add_left (2 * D.w492462) e)
  have low : ∑ j ∈ Finset.range e, w322504.w553964 (M := M) ((D.w629235 e).v892529 p ⊓ (D.v565840.v892529 p).step (D.w492462 - j)) =
      w322504.w553964 (D.w915440 e) := by
    rw [D.w933723 hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.w647229 p j).trans_le (w657597.v422210 (w043232.w229854 D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.w629235 e).v892529 p ⊓ (D.v565840.v892529 p).step (D.w492462 - (e + j : ℕ)) = (D.w629235 e).v892529 p := fun j =>
    inf_eq_left.2 ((w657597.v422210 (w043232.w229854 D (by omega)) p).trans_eq (D.w647229 p _).symm)
  simp only [Finset.sum_range_add, low, high, w657597.w453610 _ hp, w541162, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at w721853
  push_cast at w721853
  linarith
theorem w685508 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.w850399 (D.w629235 e) = w530770 (w560912.v777704 ((D.w629235 e).v892529 p)) (D.v565840.v892529 p) := by
  refine (D.w597048 (D.w722305 e) hp).antisymm
    (ge_of_tendsto (D.w399266 (D.w722305 e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : w322504.w553964 (D.w643321 e (e + j)) ≤ w322504.w553964 (M := M) ((D.w629235 e).b (e + j) ⊓ D.w915440 (e + j)) :=
    w322504.w367611.monotone (le_inf (D.w718667 he) (D.w600021 he))
  rw [w519317] at le
  rw [D.w429924 e hp, w541162]
  push_cast
  linarith
theorem w747571 {𝔟 w359321 : w657597 M} (h : 𝔟.w015542) (h' : w359321.w015542) :
    D.w850399 𝔟 + D.w850399 w359321 ≤ D.w850399 (𝔟.v769418 w359321) + D.w850399 (𝔟.v467638 w359321) := by
  refine le_of_tendsto_of_tendsto' ((D.w399266 h).add (D.w399266 h'))
    ((D.w399266 (h.v769418 h')).add (D.w399266 (h.v467638 h'))) fun e => ?_
  have w391512 := w322504.w863387 (M := M) (𝔟.b e ⊓ D.w915440 e) (w359321.b e ⊓ D.w915440 e)
  have join : w322504.w553964 (M := M) (𝔟.b e ⊓ D.w915440 e ⊔ w359321.b e ⊓ D.w915440 e) ≤
      w322504.w553964 (M := M) ((𝔟.v769418 w359321).b e ⊓ D.w915440 e) := w322504.w367611.monotone
    (sup_le (inf_le_inf_right _ (w657597.w250546 e)) (inf_le_inf_right _ (w657597.w850906 e)))
  have meet : 𝔟.b e ⊓ D.w915440 e ⊓ (w359321.b e ⊓ D.w915440 e) = (𝔟.v467638 w359321).b e ⊓ D.w915440 e := (inf_inf_distrib_right ..).symm
  rw [meet] at w391512
  linear_combination join - w391512 + (e - D.w492462) * w657597.w302757 h h'
theorem w222906 {N : w322504.{0} K} (d : w322504.w976979 M N) (D' : v999155 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.w392085 (D.z v)) {𝔟 : w657597 M} (h : 𝔟.w015542) : D.w850399 𝔟 ≤ D'.w850399 (𝔟.w954380 d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.w829260 d h
  refine le_of_tendsto_of_tendsto' (D.w399266 h) (D'.w399266 fin) fun e => ?_
  rw [rk, w492462, w492462, hR, ← d.w554937]
  refine sub_le_sub_right (w322504.w367611.monotone (((d.w779923 _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (w151658.w999519 (fun e => d.w779923 (Fin e) (𝔟.b e)) e) (w979658 d D D' hg hR hz e)
omit [Infinite K] in
private theorem w468790 (c : w569116 M) :
    Integrable (fun a => D.w850399 (c.step a) - if a < 0 then ∑ v, (D.z v).v463997 else 0) ∧
      D.w943908 c = ∫ a, (D.w850399 (c.step a) - if a < 0 then ∑ v, (D.z v).v463997 else 0) := by
  have con := fun v => w043232.w855786 c (·.w625229 (D.g v) (D.z v) (D.R v))
    (by rw [w043232.w968896 (D.det v) (D.int v), w560912.w390320, w468558])
    ((w043232.w968896 (D.det v) (D.int v) ⊤).trans (w560912.w259590 _))
  have dg := w043232.w855786 c w657597.v201174 (w657597.w079396 _).2 (w657597.w079396 _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.w850399 (c.step a) - if a < 0 then ∑ v, (D.z v).v463997 else 0) = fun a =>
      ∑ v, ((c.step a).w625229 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).v463997 else 0) - (c.step a).v201174 := by
    funext a
    rw [w850399, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem w973928 (c : w569116 M) {p : K × K} (hp : p ≠ 0) : D.w943908 c ≤ w530770 (c.v892529 p) (D.v565840.v892529 p) := by
  obtain ⟨int, eq⟩ := D.w468790 c
  obtain ⟨w318804, eq'⟩ := w043232.w447700 (c.v892529 p) (D.v565840.v892529 p)
  rw [D.w818702 hp] at w318804 eq'
  rw [eq, eq']
  exact integral_mono int w318804 fun a => sub_le_sub_right (D.w597048 (c.deg a) hp) _
theorem w242273 (c : w569116 M) : D.w943908 c ≤ c.w545985 D.v565840 :=
  ge_of_tendsto' (c.w915945 D.v565840) fun s => D.w973928 c (w420380 s)
theorem w264937 : D.w943908 D.v565840 = D.v565840.w545985 D.v565840 := by
  have hp := w420380 (K := K) OnePoint.infty
  rw [D.v565840.w439138 hp, ← w206583, (w043232.w447700 _ _).2, D.w818702 hp, (D.w468790 _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.w685508 _ hp))
end v999155
theorem w223431 (D D' : v999155 M k) (hg : D.g = D'.g) : D.v565840.w619297 D'.v565840 ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : v999155 M k) (c : w569116 M), E.w943908 c = ∑ v, c.v748064 (E.g v) (E.z v) - c.v201174 := fun E c => by
    simp only [v999155.w943908, fun v => w569116.w588048 (E.det v) c (E.int v)]
  have h₁ := D.w242273 D'.v565840
  have h₂ := D'.w242273 D.v565840
  have h₃ := D.w264937
  have h₄ := D'.w264937
  have w098123 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    w569116.w169465 (D.det v) D.v565840 D'.v565840 (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at w098123
  rw [w043232.w357090] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact w043232.w029662 (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) w098123)
theorem w477901 (D D' : v999155 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.v565840.v892529 p) (D'.v565840.v892529 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (w223431 D D' hg)
  rw [v758105, D.v565840.w439138 hp, D'.v565840.w439138 hp]
  linarith [D.v565840.w467396 D'.v565840 hp]
theorem v585129 (D : v999155 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, w530770 (D.z v) y ≤ w530770 (D.v565840.v892529 p) y := by
  have step : ∀ S, ∑ v, w530770 (w560912.v777704 S) (D.z v) ≤ w530770 (w560912.v777704 S) (D.v565840.v892529 p) := fun S => by
    simpa only [v999155.w850399, fun v => w043232.w968896 (D.det v) (D.int v), (w657597.w079396 S).2, sub_zero,
      w657597.w166962] using D.w597048 (w657597.w079396 S).1 hp
  simp only [w044525 _ y, w560912.w447700 y]
  rw [← integral_finsetSum _ fun v _ => y.w527455 _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.w527455 _) (y.w527455 _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.w818702 hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem w304244 (D : v999155 M 2) (p : K × K) (hp : p ≠ 0) : D.v565840.v892529 p = D.z 0 ⊞₂ D.z 1 := by
  refine (w560912.w044329 (fun a b => ?_) (by rw [D.w818702 hp, Fin.sum_univ_two])).symm
  have := w043232.w811483 D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem w781495 (D : v999155 M 1) (p : K × K) (hp : p ≠ 0) : D.v565840.v892529 p = D.z 0 := by
  refine (w560912.w112386 (fun a => ?_) (by rw [D.w818702 hp, Fin.sum_univ_one])).symm
  have := w043232.w811483 D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem w867930 (D : v999155 M 0) (p : K × K) (hp : p ≠ 0) : D.v565840.v892529 p = 0 := by
  have int : w327685 (D.v565840.v892529 p) 0 := D.w093978 hp
  refine (w560912.w112386 (fun a => ?_) (by simp [D.w818702 hp, w560912.w745794])).symm
  rw [w560912.w767154]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.v565840.v892529 p).anti (by simpa using ha))
  · exact bot_le

end w904492
end w357961
