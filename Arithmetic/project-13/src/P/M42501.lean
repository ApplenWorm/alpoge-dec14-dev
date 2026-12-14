module

public import P.M17602
import P.M31527
import P.M64749
import P.M64211
import P.M44549

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
open w903466
def w421156 (deg : L → EReal) (h : w560912 L) : Prop :=
  (∀ S, deg S ≤ (w530770 (v777704 S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (w530770 (v777704 (h.step a)) h : ℝ)
structure w203559 (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  w873438 : @UpperSemicontinuous L _ (w919496.v424952 (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem w203559.w766138 {deg : L → EReal} (hd : w203559 deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem w203559.w105734 {deg : L → EReal} (hd : w203559 deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, w919496.v560712 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := w919496.v424952 (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, w305471⟩ := Metric.eventually_nhds_iff.1 (hd.w873438 T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (w305471 (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem w203559.w351473 {deg : L → EReal} (hd : w203559 deg) (B : ℝ) (hB : ∀ x : w560912 L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → w615686 (fun S => (deg S).toReal) x ≤ B * w225675 x) :
    ∃ h : w560912 L, w421156 deg h ∧ w225675 h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.w766138
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : w560912 L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      w615686 (fun S => (deg S).toReal) x ≤ B * w225675 x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : w925553.w726447 P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c w305471 => ?_, |B| * √(v296260 L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.w105734 fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := w305471 ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (w925553.w798740 h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (w021539 S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.w501296 hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem v895692 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem w351473 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (w873438 : @UpperSemicontinuous L _ (w919496.v424952 (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : w560912 L), Antitone S →
      (∀ z, w530770 z x = ∑ i, w i * w530770 z (v777704 (S i)) - c * z.v463997) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * w225675 x : ℝ)) :
    ∃ h : w560912 L, w421156 deg h := by
  refine (w203559.w351473 ⟨h0, h1, hT, sup, w873438⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := w761673 fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      w615686 f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [w925553.w356603 hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [w044525, w911232, sum _ (w925553.w510089 z), w259590]
    simp only [w044525 z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← v895692, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def w316019 (deg : L → EReal) (h x : w560912 L) : ℝ≥0∞ :=
  ∫⁻ a, (((w530770 (v777704 (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg w985445 : L → EReal} {h h' : w560912 L}
theorem w421156.w499633 (H : w421156 deg h)
    (w873438 : @UpperSemicontinuous L _ (w919496.v424952 (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.v463997 : ℝ) := by
  let _ := w919496.v424952 (L := L)
  refine le_antisymm (w259590 h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => w919496.v560712 (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [w919496.w217093 le_top, v296260, sub_self] using (w389876 h).const_sub (v296260 L)
  have lim : Tendsto (fun n : ℕ => w530770 (v777704 (h.step (-n))) h) atTop (𝓝 h.v463997) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => w259590 h ▸ w335166 (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (w225675 h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (w873438 ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem w894690 {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem w421156.w934655 (hd : w203559 deg) (H : w421156 deg h) :
    w925553.w736887 fun S => (((w530770 (v777704 S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [w925553.w510089, hd.bot], by simp [H.w499633 hd.w873438, w259590], ?_⟩
  let _ := w919496.v424952 (L := L)
  have cont : Continuous fun S : L => w530770 (v777704 S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => w335166 S T h) ?_)
    have lim : Tendsto (fun S => w919496.v560712 S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (w225675 h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.w873438).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using w894690 r.coe_nonneg
theorem w421156.w456489 (hd : w203559 deg) (H : w421156 deg h) : LowerSemicontinuous (w316019 deg h) :=
  (H.w934655 hd).w351212
theorem w421156.w253504 (hd : w203559 deg) (H : w421156 deg h) (x : w560912 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : w560912 L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ w316019 deg h y ≤ w316019 deg h x := (H.w934655 hd).w048976 x hε
end w560912

end w357961
