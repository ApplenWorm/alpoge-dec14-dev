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
private theorem w177749 {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) : w322504.w553964 A ≤ w322504.w553964 B :=
  w322504.w367611.monotone h
private theorem w999220 (p : K × K) (e : ℕ) : (𝔟.b e).map (w781849 p e) ≤ 𝔟.v892529 p :=
  le_iSup (fun e => (𝔟.b e).map (w781849 p e)) e
theorem w863589 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w322504.w553964 (M := M) ((𝔟.b (e + 1)).map (w781849 p (e + 1))) = w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e) := by
  have h := w151658.w607057 (M := M) hp (𝔟.b (e + 1))
  rw [𝔟.sat _ _ e (w151658.w197641 hp)] at h
  linarith
theorem w259485 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (w781849 p e) :=
  w151658.w259485 𝔟.sat.mul hp
private theorem w340688 : ((1 : K), (0 : K)) ≠ 0 := by simp

private theorem w898301 : Monotone fun e => w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e) := fun i j hij => by
  simp only [← 𝔟.w863589 w340688]
  exact w177749 (𝔟.w259485 w340688 (by omega : i + 1 ≤ j + 1))
private theorem w525571 : BddAbove (Set.range fun e => w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e)) :=
  ⟨w322504.w553964 (⊤ : M.Sub Unit),
      by rintro _ ⟨e, rfl⟩; exact (𝔟.w863589 w340688 e).ge.trans (w177749 le_top)⟩
theorem w783979 : Tendsto (fun e => w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e)) atTop (𝓝 𝔟.v857391) :=
  tendsto_atTop_ciSup 𝔟.w898301 𝔟.w525571
private theorem w937634 (e : ℕ) : w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e) ≤ 𝔟.v857391 := le_ciSup 𝔟.w525571 e
theorem w453610 {p : K × K} (hp : p ≠ 0) : w322504.w553964 (𝔟.v892529 p) = 𝔟.v857391 :=
  tendsto_nhds_unique (((w694147.w446637 (𝔟.w259485 hp)).comp
      (tendsto_add_atTop_nat 1)).congr
    fun e => 𝔟.w863589 hp e) 𝔟.w783979
private theorem w153176 (p : K × K) (c : K) : 𝔟.v892529 (c • p) ≤ 𝔟.v892529 p := iSup_mono fun e => by
  rw [w151658.w386714]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w744018]
  exact Submodule.smul_mem _ _ (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩)
theorem w407761 (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.v892529 (c • p) = 𝔟.v892529 p :=
  le_antisymm (𝔟.w153176 p c)
      (by simpa [smul_smul, inv_mul_cancel₀ hc] using 𝔟.w153176 (c • p) c⁻¹)
theorem v422210 {𝔟 w359321 : w657597 M} (h : 𝔟 ≤ w359321) (p : K × K) : 𝔟.v892529 p ≤ w359321.v892529 p :=
  iSup_mono fun e => v747052.Sub.v146988 _ (v186788.1 h e)
theorem w934474 : Monotone fun e : ℕ => e * 𝔟.v857391 - w322504.w553964 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by have := 𝔟.w937634 e; push_cast; linarith
private theorem w459166 (e : ℕ) : w322504.w553964 (𝔟.b e) ≤ e * 𝔟.v857391 := by
  have h := 𝔟.w934474 (Nat.zero_le e)
  have h0 := w151658.w207618 (𝔟.b 0)
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith
theorem w609642 : 0 ≤ 𝔟.v201174 := Real.iSup_nonneg fun e => by linarith [𝔟.w459166 e]
theorem w015542.v840176 {𝔟 : w657597 M} (h : 𝔟.w015542) :
    Tendsto (fun e : ℕ => e * 𝔟.v857391 - w322504.w553964 (𝔟.b e)) atTop (𝓝 𝔟.v201174) := tendsto_atTop_ciSup 𝔟.w934474 h
private theorem w015542.w553646 {𝔟 : w657597 M} (h : 𝔟.w015542) (e : ℕ) : e * 𝔟.v857391 - w322504.w553964 (𝔟.b e) ≤ 𝔟.v201174 :=
  le_ciSup h e
private theorem w744138 {𝔟 : w657597 M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.v857391 - w322504.w553964 (𝔟.b e) ≤ C) :
    𝔟.w015542 ∧ 𝔟.v201174 ≤ C := ⟨⟨C, by rintro _ ⟨e, rfl⟩; exact h e⟩, ciSup_le h⟩
theorem w166962 (S : M.Sub Unit) (p : K × K) : (const S).v892529 p = S := by
  refine le_antisymm (iSup_le fun e y hy => ?_) (le_iSup_of_le 1 fun y hy => ?_)
  · obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
    rw [show v089970 M.W (w781849 p e) x = ∑ i, w781849 p e () i • fun _ : Unit => x i from
      funext fun k => by simp [w830422, Finset.sum_apply, w781849]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((w380618 _ x).1 hx i)
  · refine v747052.Sub.v501117.2 ⟨fun _ => y (), (w380618 _ _).2 fun _ => hy, funext fun k => ?_⟩
    simp [w830422, w781849]
private theorem w046055 (S : M.Sub Unit) (e : ℕ) : w322504.w553964 ((const S).b e) = e * w322504.w553964 S := by
  simp [const, w918782]
theorem w729159 (S : M.Sub Unit) : (const S).v857391 = w322504.w553964 S := by
  simp only [v857391, w046055]
  push_cast
  ring_nf
  exact ciSup_const
theorem w079396 (S : M.Sub Unit) : (const S).w015542 ∧ (const S).v201174 = 0 := by
  have h : ∀ e : ℕ, e * (const S).v857391 - w322504.w553964 ((const S).b e) = 0 := fun e =>
      by rw [w729159, w046055]; ring
  refine ⟨⟨0, by rintro _ ⟨e, rfl⟩; exact (h e).le⟩, ?_⟩
  simp only [v201174, h, ciSup_const]
theorem w951173 (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := w800802
theorem w068711 (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := w738055
private theorem w901192 {x C : ℝ} (h : ∀ k : ℕ, k * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (C / x)
  have := h k
  rw [div_lt_iff₀ (not_le.1 hx)] at hk
  linarith

private theorem w189637 {𝔟 : w657597 M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ w322504.w553964 (𝔟.b e))
    (high : ∀ e : ℕ, w322504.w553964 (𝔟.b e) ≤ e * ρ) : 𝔟.v857391 = ρ := by
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · have sum : ∀ k : ℕ, k * (w322504.w553964 (𝔟.b (n + 1)) - w322504.w553964 (𝔟.b n)) ≤ w322504.w553964 (𝔟.b (n + k)) -
        w322504.w553964 (𝔟.b n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := 𝔟.w898301 (Nat.le_add_right n k)
        rw [← add_assoc]
        push_cast
        simp only at this
        linarith
    refine sub_nonpos.1 (w901192 (C := C) fun k => ?_)
    have := sum k
    have := low n
    have := high (n + k)
    push_cast at *
    linarith
  · refine sub_nonpos.1 (w901192 (C := C) fun k => ?_)
    have := low k
    have := 𝔟.w459166 k
    linarith

section
variable [Infinite K] {𝔟 w359321}
set_option linter.unusedSectionVars false
theorem w856078 (𝔟 w359321 : w657597 M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.v467638 w359321).v857391 ≤ w322504.w553964 (M := M) (𝔟.v892529 p ⊓ w359321.v892529 p) := by
  rw [← w453610 _ hp]
  exact w177749 (le_inf (v422210 (v186788.2 fun _ => inf_le_left) p)
      (v422210 (v186788.2 fun _ => inf_le_right) p))
private theorem w692322 (𝔟 w359321 : w657597 M) (e : ℕ) : w322504.w553964 (M := M) (𝔟.b e ⊔ w359321.b e) =
    w322504.w553964 (𝔟.b e) + w322504.w553964 (w359321.b e) - w322504.w553964 ((𝔟.v467638 w359321).b e) := by
  have := w322504.w863387 (𝔟.b e) (w359321.b e)
  change _ = _ - w322504.w553964 (𝔟.b e ⊓ w359321.b e)
  linarith

private theorem w115133 (𝔟 w359321 : w657597 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w322504.w553964 (M := M) ((𝔟.b e ⊔ w359321.b e).map (w781849 p e)) ≤ 𝔟.v857391 + w359321.v857391 - w322504.w553964 (M := M) (𝔟.v892529 p ⊓ w359321.v892529 p) := by
  have := w322504.w863387 (𝔟.v892529 p) (w359321.v892529 p)
  have := w177749 (M := M) (sup_le_sup (𝔟.w999220 p e) (w359321.w999220 p e))
  rw [v747052.Sub.v732127]
  rw [w453610 _ hp, w453610 _ hp] at *
  linarith
private theorem w676291 (𝔟 w359321 : w657597 M) (s : OnePoint K) (e : ℕ) :
    w322504.w553964 (M := M) ((𝔟.b e ⊔ w359321.b e).map (w781849 (v749107 s) e)) ≤ 𝔟.v857391 + w359321.v857391 - (𝔟.v467638 w359321).v857391 :=
  (w115133 𝔟 w359321 (w420380 s) e).trans (by linarith [w856078 𝔟 w359321 (w420380 s)])
theorem w015542.v467638 (h : 𝔟.w015542) (h' : w359321.w015542) : (𝔟.v467638 w359321).w015542 := by
  refine ⟨𝔟.v201174 + w359321.v201174, ?_⟩
  rintro _ ⟨e, rfl⟩
  have := w151658.w386397 (Eventually.of_forall fun s => w676291 𝔟
      w359321 s e)
  have := w692322 𝔟 w359321 e
  have := h.w553646 e
  have := h'.w553646 e
  dsimp only
  linarith

theorem w602428 {a : w889322 M} (h : a.v813164) (ρ C : ℝ) (w000881 : ∀ s e, w322504.w553964 (M := M) ((a e).map (w781849 (v749107 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ w322504.w553964 (a e)) :
    (gen a h).w015542 ∧ (gen a h).v857391 = ρ ∧ (gen a h).v201174 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => w322504.w553964 (M := M) (⨆ e, (a e).map (w781849 (v749107 s) e))) cofinite (𝓝 ρ) := by
  have hle : ∀ e, a e ≤ (gen a h).b e := w151658.w999519 a
  have low : ∀ e : ℕ, e * ρ - C ≤ w322504.w553964 ((gen a h).b e) := fun e => (hlg e).trans (w177749 (hle e))
  have hrk := w189637 low (w151658.w356860 h w000881)
  obtain ⟨hf, hd⟩ := w744138 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨hf, hrk, hd, hle, w151658.w709724 h w000881 hlg⟩

private theorem w497481 (h : 𝔟.w015542) (h' : w359321.w015542) :
    (𝔟.v769418 w359321).w015542 ∧ (𝔟.v769418 w359321).v857391 = 𝔟.v857391 + w359321.v857391 - (𝔟.v467638 w359321).v857391 := by
  obtain ⟨hf, hr, -⟩ := w602428 (𝔟.sat.mul.v479243 w359321.sat.mul) _ (𝔟.v201174 + w359321.v201174)
      (w676291 𝔟 w359321) fun e => by
    have := w692322 𝔟 w359321 e
    have := h.w553646 e
    have := h'.w553646 e
    have := (𝔟.v467638 w359321).w459166 e
    linarith
  exact ⟨hf, hr⟩
theorem w015542.v769418 (h : 𝔟.w015542) (h' : w359321.w015542) : (𝔟.v769418 w359321).w015542 := (w497481 h h').1
theorem w302757 (h : 𝔟.w015542) (h' : w359321.w015542) : (𝔟.v769418 w359321).v857391 + (𝔟.v467638 w359321).v857391 = 𝔟.v857391 + w359321.v857391 := by
  linarith [(w497481 h h').2]
theorem w250546 : 𝔟 ≤ 𝔟.v769418 w359321 :=
  v186788.2 fun e => le_sup_left.trans (w151658.w999519 (fun e => 𝔟.b e ⊔ w359321.b e) e)
theorem w850906 : w359321 ≤ 𝔟.v769418 w359321 :=
  v186788.2 fun e => le_sup_right.trans (w151658.w999519 (fun e => 𝔟.b e ⊔ w359321.b e) e)

theorem drop (h : 𝔟.w015542) (h' : w359321.w015542) (T : Finset (OnePoint K)) :
    (𝔟.v769418 w359321).v201174 + (𝔟.v467638 w359321).v201174 + ∑ s ∈ T, (w322504.w553964 (M := M) (𝔟.v892529 (v749107 s) ⊓ w359321.v892529 (v749107 s)) - (𝔟.v467638 w359321).v857391)
      ≤ 𝔟.v201174 + w359321.v201174 := by
  obtain ⟨q, hq, hL⟩ := w151658.w148432 (M := M) T
  have w513829 := w497481 h h'
  refine le_of_tendsto' ((w513829.1.v840176.add ((h.v467638 h').v840176.comp
      (tendsto_add_atTop_nat T.card))).add_const _)
    fun e => ?_
  have h1 := hL e _ rfl (𝔟.b (e + T.card) ⊔ w359321.b (e + T.card))
  have h2 : w322504.w553964 ((𝔟.b (e + T.card) ⊔ w359321.b (e + T.card)).v663963 (w165934 q e (e + T.card))) ≤
      w322504.w553964 ((𝔟.v769418 w359321).b e) :=
    w177749 (w151658.w750876 (a := fun e => 𝔟.b e ⊔ w359321.b e) (e := e)
            (e' := e + T.card) hq rfl)
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ T) => w115133 𝔟 w359321 (w420380 s) (e + T.card)
  have := w692322 𝔟 w359321 (e + T.card)
  have := h.w553646 (e + T.card)
  have := h'.w553646 (e + T.card)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply] at h3 ⊢
  rw [w513829.2]
  push_cast at *
  linarith
theorem v691101 (h : 𝔟.w015542) (h' : w359321.w015542) :
    Tendsto (fun s : OnePoint K => w322504.w553964 (M := M) (𝔟.v892529 (v749107 s) ⊓ w359321.v892529 (v749107 s))) cofinite (𝓝 (𝔟.v467638 w359321).v857391) := by
  have := w151658.v750492 (c := 𝔟.v201174 + w359321.v201174)
      (fun s => sub_nonneg.2 (w856078 𝔟 w359321 (w420380 s)))
    fun T => by linarith [drop h h' T, (𝔟.v769418 w359321).w609642, (𝔟.v467638 w359321).w609642]
  simpa using this.add_const (𝔟.v467638 w359321).v857391
end

theorem w829260 [Infinite K] {N : w322504.{0} K} (d : w322504.w976979 M N) (h : 𝔟.w015542) :
    (𝔟.w954380 d).w015542 ∧ (𝔟.w954380 d).v857391 = 𝔟.v857391 ∧ (𝔟.w954380 d).v201174 ≤ 𝔟.v201174 ∧
      Tendsto (fun s => w919496.v560712 ((𝔟.w954380 d).v892529 (v749107 s)) (d.w779923 Unit (𝔟.v892529 (v749107 s)))) cofinite (𝓝 0) := by
  have w053260 : ∀ s e, ((d.w779923 (Fin e) (𝔟.b e)).map (w781849 (v749107 s) e)) ≤ d.w779923 Unit (𝔟.v892529 (v749107 s)) :=
    fun s e => (d.map_le _ _).trans ((d.w779923 Unit).mono (𝔟.w999220 _ e))
  obtain ⟨hf, hr, hd, hle, ht⟩ := w602428 (𝔟.sat.mul.w954380 d) 𝔟.v857391 𝔟.v201174
    (fun s e => (w177749 (w053260 s e)).trans_eq (by rw [d.w554937, w453610 _ (w420380 s)]))
    fun e => by have := h.w553646 e; have := d.w554937 (Fin e) (𝔟.b e); linarith
  refine ⟨hf, hr, hd, squeeze_zero (fun s => w919496.w678893 _ _) (fun s => ?_)
    (by simpa using (ht.const_sub 𝔟.v857391).const_mul 2)⟩
  have := w322504.w863387 ((𝔟.w954380 d).v892529 (v749107 s)) (d.w779923 Unit (𝔟.v892529 (v749107 s)))
  have : w322504.w553964 (⨆ e, (d.w779923 (Fin e) (𝔟.b e)).map (w781849 (v749107 s) e)) ≤
      w322504.w553964 ((𝔟.w954380 d).v892529 (v749107 s) ⊓ d.w779923 Unit (𝔟.v892529 (v749107 s))) :=
    w177749 (le_inf (iSup_mono fun e => v747052.Sub.v146988 _ (hle e)) (iSup_le (w053260 s)))
  have hr' : (𝔟.w954380 d).v857391 = 𝔟.v857391 := hr
  have := (𝔟.w954380 d).w453610 (w420380 s)
  have := d.w554937 Unit (𝔟.v892529 (v749107 s))
  simp only [w919496.v560712, w322504.w230914]
  rw [𝔟.w453610 (w420380 s)] at *
  linarith
end w657597
end w904492
end w357961
