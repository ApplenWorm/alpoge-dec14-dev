module

public import P.M57165
public import P.M15594

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w560912 w919496

variable {K : Type}

theorem v234420.v504601 {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : v234420 ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace w326873
variable [Field K] [Infinite K] {M : w322504.{0} K} {hM : M.v296260 = 1} (L : w326873 M hM)

theorem w921517 : w445086 L.dg where
  bot := by rw [← map_bot L.w220534, L.w537502]
  top := by rw [← TopHomClass.map_top L.w220534, L.w537502]
  sub x y := by simpa using L.drop x y ∅
  w241212 := L.w930467

theorem w976351 (s : K) : L.ev s ⊥ = ⊥ := w694147.w510855 (by rw [L.w415611, w694147.val_bot])

def w630835 (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem w942303 (s : K) (x y : L.S) : 0 ≤ L.w630835 s x y := by
  rw [w630835, ← L.w415611 s, sub_nonneg]
  exact w919496.w472769 ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem w686619 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.w921517.sub x y))

variable {L} in
theorem w285251 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.w630835 s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := w686619 hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← w630835.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.w942303 s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.w942303 s x y)] at h
  linarith

section w175802
variable {L} {ξ : w560912 L.S} {R : ℝ}

theorem w847846 (h : L.w991640 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.w921517.w307784 ξ) h).mono fun _ h => h.ne

theorem w212900 (h : L.w991640 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.w921517.w307784 ξ).aemeasurable h

private theorem w023107 (hξ : w032032 ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.w818837 h, L.w921517.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.w921517.bot, ENNReal.toReal_zero]

theorem w262748 (hξ : w032032 ξ R) (h : L.w991640 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.w991640 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (w023107 hξ),
    integral_toReal (L.w921517.w307784 ξ).aemeasurable ((w847846 h).mono fun _ h => h.lt_top), w991640]

theorem w317690 (hξ : w032032 ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.w991640 ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (w023107 hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [w991640, ← e]
  exact ENNReal.ofReal_ne_top

theorem w422931 (A : ℝ≥0) (ξ : w560912 L.S) : L.w991640 (ξ.v311397 A) ≤ L.w991640 ξ := by
  refine lintegral_mono fun a => ?_
  rw [w664324]
  split_ifs
  exacts [L.w921517.top.le.trans zero_le, le_rfl, L.w921517.bot.le.trans zero_le]

end w175802

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def w501155 (x : L.S) : ℝ := 𝔼 i, w530770 (z i) (v777704 (L.ev (ν i) x))

def w442224 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.w501155 ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem w794284 (hR : 0 ≤ R) (hz : ∀ i, w032032 (z i) R) : w774659 R (L.w501155 ν z) where
  bot := by simp only [w501155, L.w976351, ((hz _).w028214 hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [w501155, w501155, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.w415611] using ((hz i).w028214 hR).abs_le ((L.ev (ν i)).mono h)

private theorem w808588 {y : M.F} (hR : 0 ≤ R) (hy : w032032 y R) (s : K) (x x' : L.S) :
    w530770 y (v777704 (L.ev s x)) + w530770 y (v777704 (L.ev s x')) ≤
      w530770 y (v777704 (L.ev s (x ⊔ x'))) + w530770 y (v777704 (L.ev s (x ⊓ x'))) + 2 * R * L.w630835 s x x' := by
  have h₁ := w057316 y (L.ev s x) (L.ev s x')
  simp only [w044525 _ y] at h₁
  have h₂ := (abs_le.1 ((hy.w028214 hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.w028214 hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.w630835 s x x' := by
    have m₁ := w919496.w391512 x x'
    have m₂ := w919496.w391512 (L.ev s x) (L.ev s x')
    rw [L.w415611, L.w415611] at m₂
    rw [w630835, L.w415611]
    linarith
  rw [e] at h₂
  rw [L.w415611, ← w630835] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem w205457 {x : L.S} (h : L.dg x ≠ ∞) :
    L.w442224 ν ϑ z x = (L.w501155 ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem w525240 : L.w442224 ν ϑ z ⊤ = L.w501155 ν z ⊤ := by
  rw [L.w205457 (by simp [L.w921517.top]), L.w921517.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem w152697 (w370961 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.w442224 ν ϑ z x ≤ (L.w501155 ν z x - ϑ * (w762341 L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [w442224, ite_eq_left h]; exact bot_le
  · rw [L.w205457 h, EReal.coe_le_coe_iff]
    gcongr
    exact w108362 _ N x

omit [Nonempty ι] in
theorem w473161 (w370961 : 0 ≤ ϑ) (x : L.S) : L.w442224 ν ϑ z x ≤ L.w501155 ν z x :=
  (L.w152697 w370961 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg w370961 ENNReal.toReal_nonneg)))

private theorem w123838 (hν : v234420 ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, w032032 (z i) R)
    (x y : L.S) : L.w442224 ν ϑ z x + L.w442224 ν ϑ z y ≤ L.w442224 ν ϑ z (x ⊔ y) + L.w442224 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [w442224, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, w442224, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := w686619 hx hy
  rw [L.w205457 hx, L.w205457 hy, L.w205457 h₁, L.w205457 h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have w315711 : L.w501155 ν z x + L.w501155 ν z y ≤
      L.w501155 ν z (x ⊔ y) + L.w501155 ν z (x ⊓ y) + 2 * R * 𝔼 i, L.w630835 (ν i) x y := by
    simp only [w501155, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.w808588 hR (hz i) (ν i) x y
  have mean := hν.v504601 (fun s => L.w942303 s x y) (w285251 hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using w285251 hx hy ∅)
  linarith

private theorem w172072 (w370961 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, w032032 (z i) R) :
    @UpperSemicontinuous L.S _ (w919496.v424952 (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.w442224 ν ϑ z) := by
  let := w919496.v424952 (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.w501155 ν z x - ϑ * (w762341 L.dg N x).toReal < r := by
    by_contra! hN
    have w236842 : L.dg x ≤ ENNReal.ofReal ((L.w501155 ν z x - r) / ϑ) := by
      rw [← L.w921517.w278952]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.w921517.w115616 N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ w370961).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.w501155 ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg w370961.le (ENNReal.toReal_nonneg (a := w762341 L.dg 0 x))]) w370961.le
    rw [L.w205457 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top w236842), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ w370961).1 (ENNReal.toReal_le_of_le_ofReal pos w236842)
    linarith
  have c₁ : Continuous (L.w501155 ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.w794284 ν hR hz).w271176 x y).continuous
  have c₂ : Continuous fun x => (w762341 L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.w921517.w519464 N).w994276 x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.w152697 w370961.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem w107881 {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem w974967 (hν : v234420 ν π) (w370961 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, w032032 (z i) R) :
    ∃ h : w560912 L.S, w032032 h R ∧
      (∀ x, L.dg x ≠ ∞ → L.w501155 ν z x - ϑ * (L.dg x).toReal ≤ w530770 (v777704 x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.w501155 ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = w530770 (v777704 (h.step a)) h := by
  have w028214 := L.w794284 ν hR hz
  obtain ⟨h, hle, heq⟩ := w351473 (L.w442224 ν ϑ z)
    (by rw [L.w205457 (by simp [L.w921517.bot])]; simp [w028214.bot, L.w921517.bot])
    (by rw [L.w525240]; exact EReal.coe_ne_bot _)
    (fun x => ((L.w473161 w370961.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.w123838 hν hR hπ hz) (L.w172072 w370961 hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (w028214.bound hR L.w263693 hS w c x hx))
      rw [L.w525240, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact w107881 _ w fun i => L.w473161 w370961.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [w442224, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, w028214.w468299 ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.w525240, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.w473161 (ν := ν) (z := z) w370961.le (h.step a)
  · simpa only [L.w205457 hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.w205457 (fin a), EReal.coe_eq_coe_iff] using heq a

end w326873

end w357961.w080701
