module

public import P.M26905

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w560912 w919496

variable {L : Type*} [w694147 L]

structure w774659 (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem w032032.w028214 {z : w560912 L} {R : ℝ} (hz : w032032 z R) (hR : 0 ≤ R) :
    w774659 R fun V => w530770 z (v777704 V) where
  bot := by rw [w390320, w087532]
  abs_le := fun {V W} hVW => by
    have hi := w478786 z
    have key : ∀ a, 0 ≤ val (z.step a ⊓ W) - val (z.step a ⊓ V) ∧
        val (z.step a ⊓ W) - val (z.step a ⊓ V) ≤ val W - val V := fun a => by
      have e := w919496.w391512 (z.step a ⊓ W) V
      rw [inf_assoc, inf_eq_right.2 hVW] at e
      have := w919496.w472769 (sup_le inf_le_right hVW : z.step a ⊓ W ⊔ V ≤ W)
      exact ⟨sub_nonneg.2 (w919496.w472769 (inf_le_inf_left _ hVW)), by linarith⟩
    have w181890 : -R ≤ R := by linarith
    have h₁ := intervalIntegral.integral_nonneg (μ := volume) w181890 fun a _ => (key a).1
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) w181890 ((hi W _ _).sub (hi V _ _))
      intervalIntegrable_const fun a _ => (key a).2
    rw [intervalIntegral.integral_sub (hi W _ _) (hi V _ _)] at h₁ h₂
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [hz.w649972 hR, hz.w649972 hR, abs_le]
    constructor <;> nlinarith

namespace w774659
variable {R : ℝ} {g : L → ℝ}

theorem w271176 (hg : w774659 R g) (V W : L) : |g V - g W| ≤ R * v560712 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [w919496.v560712, _root_.abs_le, show val (V ⊔ W) = val V + val W - val (V ⊓ W) by
    linarith [w919496.w391512 V W]]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def w316019 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem w055374 (hg : w774659 R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    w316019 R g V S ≤ w316019 R g V T := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).2
  simp only [w316019, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith

private theorem w681668 (hg : w774659 R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    w316019 R g V T ≤ w316019 R g V S := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).1
  simp only [w316019, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith

private theorem w501778 (hg : w774659 R g) (V : L) : w316019 R g V ⊥ = 0 := by
  simp [w316019, hg.bot, w694147.val_bot]

private theorem w471270 (hg : w774659 R g) (n : ℕ) : ∀ (S : Fin n → L), Antitone S →
    ∀ (w : Fin n → ℝ≥0) (c : ℝ≥0),
    ∃ V, V ≤ ⨆ i, S i ∧ c * w316019 R g V ⊤ ≤ ∑ i, w i * w316019 R g V (S i) := by
  induction n with
  | zero =>
    refine fun S _ w c => ⟨⊥, bot_le, ?_⟩
    simpa using mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
      ((w681668 hg (le_top : (⊥ : L) ≤ ⊤) le_rfl).trans (w501778 hg ⊥).le)
  | succ n ih =>
    intro S hS w c
    have pos : ∀ {V} i, S i ≤ V → 0 ≤ w316019 R g V (S i) := fun i h =>
      (w501778 hg _).ge.trans (w055374 hg bot_le h)
    by_cases hc : c ≤ w 0
    · refine ⟨S 0, le_iSup S 0, ?_⟩
      rw [Fin.sum_univ_succ]
      have h₁ := mul_le_mul_of_nonneg_left (w681668 hg (le_top : S 0 ≤ ⊤) le_rfl) c.coe_nonneg
      have h₂ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) (pos 0 le_rfl)
      have h₃ := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
        mul_nonneg (w i.succ).coe_nonneg (pos i.succ (hS (Fin.zero_le _)))
      linarith
    · obtain ⟨V, hV, h⟩ := ih (fun i => S i.succ) (hS.comp_monotone Fin.strictMono_succ.monotone)
        (fun i => w i.succ) (c - w 0)
      have hV0 : V ≤ S 0 := hV.trans (iSup_le fun i => hS (Fin.zero_le _))
      refine ⟨V, hV0.trans (le_iSup S 0), ?_⟩
      rw [Fin.sum_univ_succ]
      rw [NNReal.coe_sub (not_le.1 hc).le] at h
      nlinarith [mul_le_mul_of_nonneg_left (w681668 hg (le_top : S 0 ≤ ⊤) hV0) (w 0).coe_nonneg]

theorem bound (hg : w774659 R g) (hR : 0 ≤ R) (hm : v296260 L = 1) {n : ℕ} {S : Fin n → L}
    (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : w560912 L)
    (hx : ∀ z, w530770 z x = ∑ i, w i * w530770 z (v777704 (S i)) - c * z.v463997) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * w225675 x := by
  obtain ⟨V, -, hV⟩ := w471270 hg n S hS w c
  have e : ∑ i, (w i : ℝ) * w316019 R g V (S i) = 2 * R * ∑ i, (w i : ℝ) * val (V ⊓ S i) -
      R * ∑ i, (w i : ℝ) * val (S i) - ∑ i, (w i : ℝ) * g (S i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [w316019]; ring
  have cs : ∀ T : L, |w530770 (v777704 T) x| ≤ w225675 x := fun T => by
    have := w626534 T ▸ (w694147.w021539 T).trans hm.le
    exact (w248048 _ _).trans
      (mul_le_of_le_one_left (w603083 x) (by nlinarith [w603083 (v777704 T)]))
  have hV' := hx (v777704 V)
  have hT := hx (v777704 ⊤)
  simp only [w229852, w489059, top_inf_eq] at hV' hT
  rw [e] at hV
  simp only [w316019, inf_top_eq] at hV
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (w530770 (v777704 V) x) |>.trans (cs V)) hR,
    mul_le_mul_of_nonneg_left (neg_le_abs (w530770 (v777704 ⊤) x) |>.trans (cs ⊤)) hR]

theorem w468299 (hg : w774659 R g) {h : w560912 L} (htop : g ⊤ ≤ w530770 (v777704 ⊤) h)
    (w424931 : ∀ a, w530770 (v777704 (h.step a)) h ≤ g (h.step a)) : w032032 h R := by
  refine ⟨?_, fun a ha => w694147.w974805 ?_⟩
  · rw [h.left (-R), eq_top_iff]
    refine le_iInf₂ fun b (hb : b < -R) => (w694147.w614521 ?_).ge
    have h₁ := w595665 h b
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step b ≤ ⊤))).1
    rw [show val (⊤ : L) = v296260 L from rfl] at h₂
    nlinarith [w424931 b]
  · have h₁ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, w694147.val_bot] at h₁
    nlinarith [w365580 h a, w424931 a, w694147.w919790 (h.step a)]

end w774659

end w357961.w080701
