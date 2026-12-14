module

public import P.M89833
public import P.M84161
import P.M05596
import P.M70276
import P.M57946

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

private theorem w233859 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in v620471,
    s.w485201 a ≤ s.w485201 a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [w705811, w580555] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem w647204.mono {j a a' c c' : ℕ} (h : w647204 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : w647204 d n C₀ j a' c' := by
  filter_upwards [h, w233859 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem v599322.mono {j a c c' : ℕ} (h : v599322 d n C₀ j a c) (hc : c ≤ c') : v599322 d n C₀ j a c' := by
  filter_upwards [h, w233859 (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem w018435.mono {C₁ : ℝ} {j a c c' : ℕ} (h : w018435 d n C₀ C₁ j a c) (hc : c ≤ c') : w018435 d n C₀ C₁ j a c' := by
  filter_upwards [h, w233859 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem w183653 (hA : w339979 d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, w647204 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, w491699 hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := w785580 hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := w311764 hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := w779499 hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := w841587 hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨w319233, w405401⟩ := h₅ c₄
    exact ⟨w319233, w405401 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem w839896 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, w018435 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, w441047 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := w931502 hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := w183653 hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem w234926 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in v620471, ∀ j : Fin n,
    ∀ (𝒮 : w889322 A n C₀ s) (z : ℝ), 10 * s.w637976 n C₀ ≤ z → z ≤ C₁ * s.J →
      w978549 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.w485201 5) (s.v739766 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => w839896 hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end w357961.w080701
