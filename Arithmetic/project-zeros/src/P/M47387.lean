module

public import P.M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

structure w481926 {L : Type*} [w694147 L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, w919496.v560712 a b < ε) → a ∈ 𝒟

namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L]

theorem w399117 (x y : w560912 L) (a b : ℝ) :
    (w663959 x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have hs : Ici a ×ˢ Iio b = Ici a ×ˢ (univ : Set ℝ) \ Ici a ×ˢ Ici b := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), w229428, w076839, rel]

theorem w178012 (x y : w560912 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (w663959 x y) :=
    ((w317781 x y).sub (w039952 x y)).integrable_sq
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : ℝ × ℝ => sq_nonneg (p.1 - p.2)) hint (r ^ 2)
  rw [w375710, ← w399117]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) key
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ici, mem_Iio] at hp hq
  show r ^ 2 ≤ (p - q) ^ 2
  have h1 : r ≤ p - q := by linarith
  nlinarith

theorem w936206 (x : w560912 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have hanti : Antitone fun b : Iio a => x.step b := fun b c hbc => x.anti hbc
  have heq : (⨅ b : Iio a, x.step b) = x.step a := by rw [x.left a, iInf_subtype']
  have ht := w694147.w630051 hanti
  rw [heq] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩
end w560912

namespace w481926
open w903466 w919496 w560912
variable {L : Type*} [w694147 L] {𝒟 : Set L} (h : w481926 𝒟)
include h

theorem v763523 {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := w694147.w157497 a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [w640794, w217093 (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem v884146 {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := w694147.w962479 a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [w217093 (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem w767154 (t : ℝ) : (0 : w560912 L).step t ∈ 𝒟 := by
  rw [w560912.w767154]
  split_ifs
  exacts [h.top, h.bot]

theorem w927538 (c : ℝ≥0) {x : w560912 L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [w903466.v720974]
    exact h.w767154 t
  · rw [w560912.w927538 hc]
    exact hx _

theorem w823686 {x y : w560912 L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [w560912.w823686, iInf_subtype']
  exact h.v884146 fun _ => h.v763523 fun b => h.inf _ (hx b) _ (hy _)

theorem v468056 : IsClosed {y : w560912 L | ∀ t, y.step t ∈ 𝒟} :=
  w560912.w521216 fun a ha => h.lim a ha
end w481926

end w357961
