module

public import P.M27842
import P.M64247

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

namespace w657597
variable (𝔟 w359321 : w657597 M)
theorem w863589 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w322504.w553964 (M := M) ((𝔟.b (e + 1)).map (w781849 p (e + 1))) = w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e) := by
  rw [w151658.w607057 hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (w151658.w197641 hp), add_sub_cancel_right]

theorem w259485 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (w781849 p e) := w151658.w259485 𝔟.sat.mul hp

private theorem w999220 (p : K × K) (e : ℕ) : (𝔟.b e).map (w781849 p e) ≤ 𝔟.v892529 p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (w781849 p e)) e

private theorem w253269 {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e)) atTop (𝓝 (w322504.w553964 (𝔟.v892529 p))) := by
  simp only [← 𝔟.w863589 hp]
  exact (w694147.w446637 (L := M.Sub Unit) (𝔟.w259485 hp)).comp (tendsto_add_atTop_nat 1)

private theorem w898301 : Monotone fun e => w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.w863589 (w420380 OnePoint.infty)]
  exact w322504.w168669 (𝔟.w259485 (w420380 _) (Nat.succ_le_succ h))

theorem w783979 : Tendsto (fun e => w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e)) atTop (𝓝 𝔟.v857391) :=
  tendsto_atTop_ciSup 𝔟.w898301
    ⟨_, Set.forall_mem_range.2 (𝔟.w898301.ge_of_tendsto (𝔟.w253269 (w420380 OnePoint.infty)))⟩

theorem w453610 {p : K × K} (hp : p ≠ 0) : w322504.w553964 (𝔟.v892529 p) = 𝔟.v857391 :=
  tendsto_nhds_unique (𝔟.w253269 hp) 𝔟.w783979

theorem w407761 (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.v892529 (c • p) = 𝔟.v892529 p :=
  iSup_congr fun e => by rw [w151658.w386714, v747052.Sub.w583701 (pow_ne_zero _ hc).isUnit]

theorem v422210 {𝔟 w359321 : w657597 M} (h : 𝔟 ≤ w359321) (p : K × K) : 𝔟.v892529 p ≤ w359321.v892529 p :=
  iSup_mono fun e => v747052.Sub.v146988 _ (v186788.1 h e)

theorem w934474 : Monotone fun e : ℕ => e * 𝔟.v857391 - w322504.w553964 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.w898301.ge_of_tendsto 𝔟.w783979 e
    push_cast
    linarith

private theorem w459166 (e : ℕ) : w322504.w553964 (𝔟.b e) ≤ e * 𝔟.v857391 := by
  simpa [w151658.w207618] using 𝔟.w934474 e.zero_le

theorem w609642 : 0 ≤ 𝔟.v201174 := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.w459166 e)

theorem w015542.v840176 {𝔟 : w657597 M} (h : 𝔟.w015542) :
    Tendsto (fun e : ℕ => e * 𝔟.v857391 - w322504.w553964 (𝔟.b e)) atTop (𝓝 𝔟.v201174) := tendsto_atTop_ciSup 𝔟.w934474 h

private theorem w015542.w553646 {𝔟 : w657597 M} (h : 𝔟.w015542) (e : ℕ) : e * 𝔟.v857391 - w322504.w553964 (𝔟.b e) ≤ 𝔟.v201174 := le_ciSup h e

private theorem w744138 {𝔟 : w657597 M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.v857391 - w322504.w553964 (𝔟.b e) ≤ C) :
    𝔟.w015542 ∧ 𝔟.v201174 ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem w189637 {𝔟 : w657597 M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ w322504.w553964 (𝔟.b e))
    (high : ∀ e : ℕ, w322504.w553964 (𝔟.b e) ≤ e * ρ) : 𝔟.v857391 = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * w322504.w553964 (𝔟.b e)) atTop (𝓝 𝔟.v857391) := by
    simpa only [Finset.sum_range_sub fun e => w322504.w553964 (𝔟.b e), w151658.w207618, sub_zero] using 𝔟.w783979.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have w681963 : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ w681963, mul_sub, mul_inv_cancel_left₀ w681963.ne']
    exact low e
  · exact (inv_mul_le_iff₀ w681963).2 (high e)

theorem w166962 (S : M.Sub Unit) (p : K × K) : (const S).v892529 p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => w151658.w389757 S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).w999220 p 1).trans_eq' ?_)
  · rw [hb]
    exact (v747052.Sub.w458927 _ S).trans_eq (v747052.Sub.w972527 S)
  · rw [hb, v747052.Sub.v836588 (s := Matrix.of fun _ _ => 1), v747052.Sub.w972527]
    ext
    simp [Matrix.mul_apply, w781849]

theorem w729159 (S : M.Sub Unit) : (const S).v857391 = w322504.w553964 S := by
  rw [← (const S).w453610 (w420380 OnePoint.infty), w166962]

theorem w079396 (S : M.Sub Unit) : (const S).w015542 ∧ (const S).v201174 = 0 := by
  have h := w744138 (𝔟 := const S) (C := 0) fun e => by
    rw [w729159, show (const S).b e = w264436 fun _ => S from rfl, w918782]
    simp
  exact ⟨h.1, h.2.antisymm (w609642 _)⟩

theorem w951173 (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := w800802
theorem w068711 (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := w738055

section
variable [Infinite K] {𝔟 w359321}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem w692322 (𝔟 w359321 : w657597 M) (e : ℕ) : w322504.w553964 (M := M) (𝔟.b e ⊔ w359321.b e) =
    w322504.w553964 (𝔟.b e) + w322504.w553964 (w359321.b e) - w322504.w553964 ((𝔟.v467638 w359321).b e) :=
  eq_sub_of_add_eq (w322504.w863387 _ _)

omit [Infinite K] in
private theorem w115133 (𝔟 w359321 : w657597 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w322504.w553964 (M := M) ((𝔟.b e ⊔ w359321.b e).map (w781849 p e)) ≤ 𝔟.v857391 + w359321.v857391 - w322504.w553964 (M := M) (𝔟.v892529 p ⊓ w359321.v892529 p) := by
  rw [← 𝔟.w453610 hp, ← w359321.w453610 hp, ← w322504.w863387, add_sub_cancel_right, v747052.Sub.v732127]
  exact w322504.w168669 (sup_le_sup (𝔟.w999220 p e) (w359321.w999220 p e))

theorem w856078 (𝔟 w359321 : w657597 M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.v467638 w359321).v857391 ≤ w322504.w553964 (M := M) (𝔟.v892529 p ⊓ w359321.v892529 p) := by
  rw [← w453610 _ hp]
  exact w322504.w168669 (le_inf (v422210 (v186788.2 fun _ => inf_le_left) p) (v422210 (v186788.2 fun _ => inf_le_right) p))

private theorem w676291 (𝔟 w359321 : w657597 M) (s : OnePoint K) (e : ℕ) :
    w322504.w553964 (M := M) ((𝔟.b e ⊔ w359321.b e).map (w781849 (v749107 s) e)) ≤ 𝔟.v857391 + w359321.v857391 - (𝔟.v467638 w359321).v857391 :=
  (w115133 𝔟 w359321 (w420380 s) e).trans (sub_le_sub_left (w856078 𝔟 w359321 (w420380 s)) _)

theorem w015542.v467638 (h : 𝔟.w015542) (h' : w359321.w015542) : (𝔟.v467638 w359321).w015542 :=
  (w744138 (C := 𝔟.v201174 + w359321.v201174) fun e => by
    have := w151658.w386397 (.of_forall fun s => w676291 𝔟 w359321 s e)
    rw [w692322] at this
    linarith [h.w553646 e, h'.w553646 e]).1

theorem w602428 {a : w889322 M} (h : a.v813164) (ρ C : ℝ) (w000881 : ∀ s e, w322504.w553964 (M := M) ((a e).map (w781849 (v749107 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ w322504.w553964 (a e)) :
    (gen a h).w015542 ∧ (gen a h).v857391 = ρ ∧ (gen a h).v201174 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => w322504.w553964 (M := M) (⨆ e, (a e).map (w781849 (v749107 s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ w322504.w553964 ((gen a h).b e) := fun e => (hlg e).trans (w322504.w168669 (w151658.w999519 a e))
  have hrk : (gen a h).v857391 = ρ := w189637 low (w151658.w356860 h w000881)
  have w375690 := w744138 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨w375690.1, hrk, w375690.2, w151658.w999519 a, w151658.w709724 h w000881 hlg⟩

private theorem w497481 (h : 𝔟.w015542) (h' : w359321.w015542) :
    (𝔟.v769418 w359321).w015542 ∧ (𝔟.v769418 w359321).v857391 = 𝔟.v857391 + w359321.v857391 - (𝔟.v467638 w359321).v857391 :=
  (w602428 (𝔟.sat.mul.v479243 w359321.sat.mul) _ (𝔟.v201174 + w359321.v201174) (w676291 𝔟 w359321) fun e => by
    rw [w692322]
    linarith [h.w553646 e, h'.w553646 e, (𝔟.v467638 w359321).w459166 e]).imp_right And.left

theorem w015542.v769418 (h : 𝔟.w015542) (h' : w359321.w015542) : (𝔟.v769418 w359321).w015542 := (w497481 h h').1
theorem w302757 (h : 𝔟.w015542) (h' : w359321.w015542) : (𝔟.v769418 w359321).v857391 + (𝔟.v467638 w359321).v857391 = 𝔟.v857391 + w359321.v857391 :=
  eq_sub_iff_add_eq.1 (w497481 h h').2
theorem w250546 : 𝔟 ≤ 𝔟.v769418 w359321 :=
  v186788.2 fun e => le_sup_left.trans (w151658.w999519 (fun e => 𝔟.b e ⊔ w359321.b e) e)
theorem w850906 : w359321 ≤ 𝔟.v769418 w359321 :=
  v186788.2 fun e => le_sup_right.trans (w151658.w999519 (fun e => 𝔟.b e ⊔ w359321.b e) e)

theorem drop (h : 𝔟.w015542) (h' : w359321.w015542) (T : Finset (OnePoint K)) :
    (𝔟.v769418 w359321).v201174 + (𝔟.v467638 w359321).v201174 + ∑ s ∈ T, (w322504.w553964 (M := M) (𝔟.v892529 (v749107 s) ⊓ w359321.v892529 (v749107 s)) - (𝔟.v467638 w359321).v857391)
      ≤ 𝔟.v201174 + w359321.v201174 := by
  obtain ⟨q, hq, w891608⟩ := w151658.w148432 (M := M) T
  refine le_of_tendsto' (((h.v769418 h').v840176.add
    ((h.v467638 h').v840176.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := w891608 e _ rfl (𝔟.b (e + T.card) ⊔ w359321.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => w115133 𝔟 w359321 (w420380 s) (e + T.card)
  have h₃ : w322504.w553964 (M := M) ((𝔟.b (e + T.card) ⊔ w359321.b (e + T.card)).v663963 (w165934 q e (e + T.card))) ≤
      w322504.w553964 ((𝔟.v769418 w359321).b e) := w322504.w168669 (w151658.w750876 (a := fun e => 𝔟.b e ⊔ w359321.b e) hq rfl)
  have h₄ := h.w553646 (e + T.card)
  have h₅ := h'.w553646 (e + T.card)
  rw [w692322] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (w497481 h h').2,
    Nat.cast_add] at *
  linarith

theorem v691101 (h : 𝔟.w015542) (h' : w359321.w015542) :
    Tendsto (fun s : OnePoint K => w322504.w553964 (M := M) (𝔟.v892529 (v749107 s) ⊓ w359321.v892529 (v749107 s))) cofinite (𝓝 (𝔟.v467638 w359321).v857391) := by
  have := w151658.v750492 (c := 𝔟.v201174 + w359321.v201174) (fun s => sub_nonneg.2 (w856078 𝔟 w359321 (w420380 s)))
    fun T => by linarith [drop h h' T, (𝔟.v769418 w359321).w609642, (𝔟.v467638 w359321).w609642]
  simpa using this.add_const (𝔟.v467638 w359321).v857391
end

theorem w829260 [Infinite K] {N : w322504.{0} K} (d : w322504.w976979 M N) (h : 𝔟.w015542) :
    (𝔟.w954380 d).w015542 ∧ (𝔟.w954380 d).v857391 = 𝔟.v857391 ∧ (𝔟.w954380 d).v201174 ≤ 𝔟.v201174 ∧
      Tendsto (fun s => w919496.v560712 ((𝔟.w954380 d).v892529 (v749107 s)) (d.w779923 Unit (𝔟.v892529 (v749107 s)))) cofinite (𝓝 0) := by
  have w000881 : ∀ s e, (d.w779923 (Fin e) (𝔟.b e)).map (w781849 (v749107 s) e) ≤ d.w779923 Unit (𝔟.v892529 (v749107 s)) := fun s e =>
    (d.map_le _ _).trans ((d.w779923 Unit).monotone (𝔟.w999220 _ e))
  have hgr : ∀ s, w322504.w553964 (d.w779923 Unit (𝔟.v892529 (v749107 s))) = 𝔟.v857391 := fun s => by rw [d.w554937, 𝔟.w453610 (w420380 s)]
  obtain ⟨fin, hrk, w375690, le, lim⟩ := w602428 (𝔟.sat.mul.w954380 d) 𝔟.v857391 𝔟.v201174
    (fun s e => (w322504.w168669 (w000881 s e)).trans_eq (hgr s)) fun e => by rw [d.w554937]; linarith [h.w553646 e]
  refine ⟨fin, hrk, w375690, squeeze_zero (fun s => w919496.w678893 _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.v857391).const_mul 2)⟩
  have h₁ := w322504.w863387 ((𝔟.w954380 d).v892529 (v749107 s)) (d.w779923 Unit (𝔟.v892529 (v749107 s)))
  have h₂ : w322504.w553964 (M := N) (⨆ e, (d.w779923 (Fin e) (𝔟.b e)).map (w781849 (v749107 s) e)) ≤
      w322504.w553964 (M := N) ((𝔟.w954380 d).v892529 (v749107 s) ⊓ d.w779923 Unit (𝔟.v892529 (v749107 s))) :=
    w322504.w168669 (le_inf (iSup_mono fun e => v747052.Sub.v146988 _ (le e)) (iSup_le (w000881 s)))
  rw [hgr, w453610 _ (w420380 s), show (𝔟.w954380 d).v857391 = 𝔟.v857391 from hrk] at h₁
  simp only [w919496.v560712, w322504.w230914]
  linarith
end w657597
end w904492
end w357961
