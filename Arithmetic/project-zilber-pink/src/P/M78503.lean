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

theorem v234420.v504601 {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ}
    (hν : v234420 ν π) {f : K → ℝ} (hf : ∀ s, 0 ≤ f s) {B : ℝ}
    (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hc : ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι :=
    fun c => by convert hν c
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hc (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn, Finset.sum_comp]
  calc _ ≤ ∑ c ∈ Finset.univ.image ν, π * Fintype.card ι * f c :=
        Finset.sum_le_sum fun c _ => by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hc c) (hf c)
    _ ≤ π * B * Fintype.card ι := by
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hB _) hp).trans_eq (by ring)

namespace w326873
variable [Field K] [Infinite K] {M : w322504.{0} K} {hM : M.v296260 = 1} (L : w326873 M hM)

theorem w921517 : w445086 L.dg where
  bot := by rw [← map_bot L.w220534, L.w537502]
  top := by rw [← TopHomClass.map_top L.w220534, L.w537502]
  sub x y := by simpa using L.drop x y ∅
  w241212 := L.w930467

theorem w976351 (s : K) : L.ev s ⊥ = ⊥ := by
  rw [← map_bot L.w220534, L.w688575]

def w630835 (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem w942303 (s : K) (x y : L.S) : 0 ≤ L.w630835 s x y := by
  rw [w630835, sub_nonneg, ← L.w415611 s (x ⊓ y)]
  exact w919496.w472769 (le_inf ((L.ev s).monotone inf_le_left) ((L.ev s).monotone inf_le_right))

variable {L} in
theorem w686619 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) :
    L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ := by
  have h := L.drop x y ∅
  rw [Finset.sum_empty, add_zero] at h
  exact ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) h)

variable {L} in
theorem w285251 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, L.w630835 s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := w686619 hx hy
  have h : L.dg (x ⊔ y) + L.dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (L.w630835 s x y) ≤ L.dg x + L.dg y :=
    L.drop x y T
  rw [← ENNReal.toReal_le_toReal (by simp [*]) (by simp [*]),
    ENNReal.toReal_add (by simp [*]) (by simp),
    ENNReal.toReal_add h₁ h₂, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hx hy] at h
  simp only [ENNReal.toReal_ofReal (L.w942303 _ x y)] at h
  linarith

section w175802
variable {L} {ξ : w560912 L.S} {R : ℝ}

theorem w847846 (h : L.w991640 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top ((w921517 L).w307784 ξ) h).mono fun _ h => h.ne

theorem w212900 (h : L.w991640 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top ((w921517 L).w307784 ξ).aemeasurable h

private theorem w023107 (hξ : w032032 ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp [hξ.w818837 h, (w921517 L).top]
  · simp [hξ.2 a h, (w921517 L).bot]

theorem w262748 (hξ : w032032 ξ R) (h : L.w991640 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.w991640 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (w023107 hξ), w991640,
    integral_toReal ((w921517 L).w307784 ξ).aemeasurable
      ((w847846 h).mono fun _ h => h.lt_top)]

theorem w317690 (hξ : w032032 ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) :
    L.w991640 ξ ≠ ∞ := by
  have e : L.w991640 ξ = ∫⁻ a, ENNReal.ofReal (L.dg (ξ.step a)).toReal :=
    lintegral_congr fun a => (ENNReal.ofReal_toReal (fin a)).symm
  rw [e]; exact ((integrableOn_iff_integrable_of_support_subset (w023107 hξ)).1
    int.1).lintegral_lt_top.ne

theorem w422931 (A : ℝ≥0) (ξ : w560912 L.S) : L.w991640 (ξ.v311397 A) ≤ L.w991640 ξ :=
  lintegral_mono fun a => by
    rw [w664324]
    split_ifs <;> simp [(w921517 L).top, (w921517 L).bot]

end w175802

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def w501155 (x : L.S) : ℝ := 𝔼 i, w530770 (z i) (v777704 (L.ev (ν i) x))

def w442224 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.w501155 ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem w794284 (hR : 0 ≤ R) (hz : ∀ i, w032032 (z i) R) : w774659 R (L.w501155 ν z) where
  bot := by
    have h0 : ∀ i, w530770 (z i) (v777704 (⊥ : M.Sub Unit)) = 0 := fun i => ((hz i).w028214 hR).bot
    simp [w501155, L.w976351, h0]
  abs_le {V W} h := by
    have b : ∀ i, |w530770 (z i) (v777704 (L.ev (ν i) W)) - w530770 (z i) (v777704 (L.ev (ν i) V))| ≤
        R * (val W - val V) := fun i => by
      simpa only [L.w415611] using ((hz i).w028214 hR).abs_le ((L.ev (ν i)).monotone h)
    rw [w501155, w501155, ← Finset.expect_sub_distrib, abs_le]
    constructor
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).1
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).2

private theorem w808588 {y : M.F} (hR : 0 ≤ R) (hy : w032032 y R) (s : K) (x x' : L.S) :
    w530770 y (v777704 (L.ev s x)) + w530770 y (v777704 (L.ev s x')) ≤
      w530770 y (v777704 (L.ev s (x ⊔ x'))) + w530770 y (v777704 (L.ev s (x ⊓ x'))) + 2 * R * L.w630835 s x x' := by
  set a := L.ev s x
  set b := L.ev s x'
  have hi := fun V => w478786 y V (-R) R
  have hs := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) ((hi a).add (hi b))
    ((hi (a ⊔ b)).add (hi (a ⊓ b))) fun c _ => w982858 (y.step c) a b
  rw [intervalIntegral.integral_add (hi a) (hi b),
    intervalIntegral.integral_add (hi _) (hi _)] at hs
  have hm : w530770 y (v777704 a) + w530770 y (v777704 b) ≤ w530770 y (v777704 (a ⊔ b)) + w530770 y (v777704 (a ⊓ b)) := by
    simp only [hy.w649972 hR]
    nlinarith [w919496.w391512 a b]
  have h₁ := (abs_le.1 ((hy.w028214 hR).abs_le ((L.ev s).monotone.le_map_sup x x'))).1
  have h₂ := (abs_le.1 ((hy.w028214 hR).abs_le ((L.ev s).monotone.map_inf_le x x'))).2
  have e₁ : val (L.ev s (x ⊔ x')) - val (a ⊔ b) = L.w630835 s x x' := by
    rw [w630835, L.w415611]
    linarith [w919496.w391512 a b, w919496.w391512 x x', L.w415611 s x, L.w415611 s x']
  have e₂ : val (a ⊓ b) - val (L.ev s (x ⊓ x')) = L.w630835 s x x' := by rw [w630835, L.w415611]
  rw [e₁] at h₁
  rw [e₂] at h₂
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem w205457 {x : L.S} (h : L.dg x ≠ ∞) :
    L.w442224 ν ϑ z x = (L.w501155 ν z x - ϑ * (L.dg x).toReal : ℝ) := by
  simp [w442224, h]

omit [Nonempty ι] in
theorem w525240 : L.w442224 ν ϑ z ⊤ = L.w501155 ν z ⊤ := by
  simp [w442224, (w921517 L).top]

omit [Nonempty ι] in
theorem w473161 (w370961 : 0 ≤ ϑ) (x : L.S) : L.w442224 ν ϑ z x ≤ L.w501155 ν z x := by
  unfold w442224
  split_ifs
  · exact bot_le
  · exact EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg w370961 ENNReal.toReal_nonneg))

private theorem w123838 (hν : v234420 ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, w032032 (z i) R) (x y : L.S) :
    L.w442224 ν ϑ z x + L.w442224 ν ϑ z y ≤ L.w442224 ν ϑ z (x ⊔ y) + L.w442224 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · simp [w442224, hx]
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · simp [w442224, hy]
  obtain ⟨h₁, h₂⟩ := w686619 hx hy
  rw [L.w205457 hx, L.w205457 hy, L.w205457 h₁, L.w205457 h₂, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hl : L.w501155 ν z x + L.w501155 ν z y ≤
      L.w501155 ν z (x ⊔ y) + L.w501155 ν z (x ⊓ y) + 2 * R * 𝔼 i, L.w630835 (ν i) x y := by
    simp only [w501155, ← Finset.expect_add_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun i _ => L.w808588 hR (hz i) (ν i) x y
  have hD := hν.v504601 (f := fun s => L.w630835 s x y) (L.w942303 · x y) (w285251 hx hy)
  have h0 := w285251 hx hy ∅
  rw [Finset.sum_empty] at h0
  nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * R),
    mul_le_mul_of_nonneg_right hπ h0]

private theorem w172072 (w370961 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, w032032 (z i) R) :
    @UpperSemicontinuous L.S _ (w919496.v424952 (L := L.S)).toUniformSpace.toTopologicalSpace _
      (L.w442224 ν ϑ z) := by
  let _ := w919496.v424952 (L := L.S)
  have e : L.w442224 ν ϑ z =
      fun x => ⨅ N : ℕ, ((L.w501155 ν z x - ϑ * (w762341 L.dg N x).toReal : ℝ) : EReal) := by
    funext x
    refine le_antisymm (le_iInf fun N => by
      unfold w442224
      split_ifs with h
      exacts [bot_le, EReal.coe_le_coe_iff.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono h (w108362 _ N x)) w370961.le) _)])
      (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
    obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (L.w501155 ν z x - t) / ϑ < (w762341 L.dg N x).toReal := by
      rcases lt_or_ge ((L.w501155 ν z x - t) / ϑ) 0 with hs | hs
      · exact ⟨0, hs.trans_le ENNReal.toReal_nonneg⟩
      have : ENNReal.ofReal ((L.w501155 ν z x - t) / ϑ) < L.dg x := by
        rcases eq_or_ne (L.dg x) ∞ with h | h
        · rw [h]; exact ENNReal.ofReal_lt_top
        rw [L.w205457 h, EReal.coe_lt_coe_iff] at ht
        rw [ENNReal.ofReal_lt_iff_lt_toReal hs h, div_lt_iff₀ w370961]
        linarith
      rw [← (w921517 L).w278952 x, lt_iSup_iff] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, (ENNReal.ofReal_lt_iff_lt_toReal hs ((w921517 L).w115616 N x)).1 hN⟩
    rw [div_lt_iff₀ w370961] at hN
    exact (iInf_le _ N).trans (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) htc.le)
  rw [e]
  refine upperSemicontinuous_iInf fun N => (continuous_coe_real_ereal.comp ?_).upperSemicontinuous
  refine LipschitzWith.continuous (K := ⟨R + ϑ * N, add_nonneg hR (mul_nonneg w370961.le N.cast_nonneg)⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have a := (L.w794284 ν hR hz).w271176 x y
  have b := ((w921517 L).w519464 N).w994276 x y
  have c := ((w921517 L).w519464 N).w994276 y x
  rw [w640794] at c
  change |_ - _| ≤ (R + ϑ * N) * v560712 x y
  rw [abs_le] at a ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left b w370961.le, mul_le_mul_of_nonneg_left c w370961.le]

private theorem w107881 {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal}
    {g : κ → ℝ} (h : ∀ i, d i ≤ g i) :
    ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem w974967 (hν : v234420 ν π) (w370961 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, w032032 (z i) R) :
    ∃ h : w560912 L.S, w032032 h R ∧
      (∀ x, L.dg x ≠ ∞ → L.w501155 ν z x - ϑ * (L.dg x).toReal ≤ w530770 (v777704 x) h) ∧
      ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.w501155 ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = w530770 (v777704 (h.step a)) h := by
  have hg := L.w794284 ν hR hz
  have hb : L.w442224 ν ϑ z ⊥ = 0 := by simp [w442224, (w921517 L).bot, hg.bot]
  obtain ⟨h, hle, heq⟩ := w351473 (L.w442224 ν ϑ z) hb (by rw [L.w525240]; exact EReal.coe_ne_bot _)
    (fun a => ne_top_of_le_ne_top (EReal.coe_ne_top _) (L.w473161 w370961.le a))
    (L.w123838 hν hR hπ hz) (L.w172072 w370961 hR hz) (3 * R) fun n S w c x hS hx => by
      refine (EReal.sub_le_sub (w107881 _ w fun i => L.w473161 w370961.le (S i))
        le_rfl).trans ?_
      rw [L.w525240, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hg.bound hR L.w263693 hS w c x hx
  refine ⟨h, hg.w468299 ?_ fun a => ?_, fun x hx => ?_, fun a => ?_⟩
  · simpa [L.w525240] using hle ⊤
  · exact EReal.coe_le_coe_iff.1 ((heq a).symm.le.trans (L.w473161 w370961.le _))
  · exact EReal.coe_le_coe_iff.1 ((L.w205457 hx).symm.trans_le (hle x))
  · have hd : L.dg (h.step a) ≠ ∞ := fun hd => by simpa [w442224, hd] using heq a
    exact ⟨hd, EReal.coe_eq_coe_iff.1 ((L.w205457  hd).symm.trans (heq a))⟩

end w326873

end w357961.w080701
