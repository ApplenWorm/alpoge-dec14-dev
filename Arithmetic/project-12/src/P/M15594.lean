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

theorem w032032.w028214 {z : w560912 L} {R : ℝ} (hz : w032032 z R) (hR : 0 ≤ R) : w774659 R fun V => w530770 z (v777704 V) where
  bot := by simp [hz.w649972 hR, w694147.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (w478786 z W (-R) R).sub (w478786 z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (w919496.w472769 (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => w181751 (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (w478786 z W _ _)
      (w478786 z V _ _)] at h₁ h₂
    rw [hz.w649972 hR, hz.w649972 hR, abs_le]
    constructor <;> linarith

namespace w774659
variable {R : ℝ} {g : L → ℝ}

theorem w271176 (hg : w774659 R g) (V W : L) : |g V - g W| ≤ R * v560712 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [w080976, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def w316019 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem w055374 (hg : w774659 R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    w316019 R g V S ≤ w316019 R g V T := by
  rw [w316019, w316019, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem w681668 (hg : w774659 R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    w316019 R g V T ≤ w316019 R g V S := by
  rw [w316019, w316019, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem w501778 (hg : w774659 R g) (V : L) : w316019 R g V ⊥ = 0 := by
  simp [w316019, hg.bot, w694147.val_bot]

private theorem w471270 (hg : w774659 R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * w316019 R g V ⊤ ≤ ∑ i, w i * w316019 R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, w159613⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => w159613 m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ w316019 R g (S k) (S i) := fun i hi =>
      (hg.w501778 (S k)).ge.trans (hg.w055374 bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → w316019 R g (S k) ⊤ ≤ w316019 R g (S k) (S i) := fun i hi =>
      hg.w681668 le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * w316019 R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * w316019 R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : w316019 R g ⊥ ⊤ ≤ 0 := (hg.w681668 le_top le_rfl).trans (hg.w501778 ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.w681668 le_top bot_le) (w i).coe_nonneg

theorem bound (hg : w774659 R g) (hR : 0 ≤ R) (hm : v296260 L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : w560912 L) (hx : ∀ z, w530770 z x = ∑ i, w i * w530770 z (v777704 (S i)) - c * z.v463997) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * w225675 x := by
  obtain ⟨V, hV⟩ := hg.w471270 hS w c
  have w236842 : ∀ U : L, |w530770 (v777704 U) x| ≤ w225675 x := fun U => by
    refine (w248048 _ _).trans (mul_le_of_le_one_left (w603083 x) ?_)
    rw [← sq_le_one_iff₀ (w603083 _), w626534, ← hm]
    exact w021539 U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (w236842 V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (w236842 ⊤)).1 hR
  simp only [hx, w229852, w489059, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [w316019, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem w468299 (hg : w774659 R g) {h : w560912 L} (htop : g ⊤ ≤ w530770 (v777704 ⊤) h)
    (w424931 : ∀ a, w530770 (v777704 (h.step a)) h ≤ g (h.step a)) : w032032 h R := by
  refine ⟨?_, fun a ha => w694147.w510855 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (w694147.w232318 ?_).ge
    have h₁ := w595665 h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (v296260 L - val (h.step a)) := by
      rw [v296260] at *
      linarith [w424931 a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := w365580 h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, w694147.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [w424931 a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end w774659

end w357961.w080701
