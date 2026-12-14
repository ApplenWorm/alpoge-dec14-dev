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

private theorem w647204.mono {j a a' c c' : ℕ} (h : w647204 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') : w647204 d n C₀ j a' c' := by
  filter_upwards [h, w705811, w194841 1] with s h he hl 𝒮 V hV hs
  obtain ⟨y, hy, hL⟩ := h 𝒮 V hV hs
  refine ⟨y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), ?_⟩
  unfold w076961 at hL ⊢
  exact hL.mono (he.2.1 ha) fun p hp E hE => (hp E hE).trans (he.2.1 ha)
private theorem v599322.mono {j a c c' : ℕ} (h : v599322 d n C₀ j a c) (hc : c ≤ c') :
    v599322 d n C₀ j a c' := by
  filter_upwards [h, w194841 1] with s h hl 𝒮
  obtain ⟨l, y, hy, hm⟩ := h 𝒮
  exact ⟨l, y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), hm⟩
private theorem w018435.mono {C₁ : ℝ} {j a c c' : ℕ} (h : w018435 d n C₀ C₁ j a c)
    (hc : c ≤ c') : w018435 d n C₀ C₁ j a c' := by
  filter_upwards [h, w194841 1] with s h hl 𝒮 z hz hzJ L hL
  obtain ⟨y, hy, hl'⟩ := h 𝒮 z hz hzJ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [pow_le_pow_right₀ hl hc]), hl'⟩
private theorem w183653 (hA : w339979 d C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, ∃ c, w647204 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, w491699 hA h₀ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨a₅, h₅⟩ := w785580 hA h₀ hj a
    obtain ⟨a₄, h₄⟩ := w311764 hA h₀ hj a₅
    obtain ⟨a₃, h₃⟩ := w779499 hA h₀ hj a₄
    obtain ⟨a₂, h₂⟩ := w841587 hA h₀ hj a₃
    obtain ⟨c₂, t₂⟩ := ih (by omega) a₂
    obtain ⟨c₄, t₄⟩ := ih (by omega) a₄
    obtain ⟨C₂, e₂⟩ := h₂ c₂
    obtain ⟨C₃, e₃⟩ := h₃ C₂
    obtain ⟨C₄, e₄⟩ := h₄ (max C₃ c₄)
    exact (h₅ C₄).imp fun _ e =>
      e (e₄ ((e₃ (e₂ t₂)).mono (le_max_left _ _)) (t₄.mono le_rfl (le_max_right _ _)))
private theorem w839896 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∀ j ≤ n, ∀ a, ∃ c, w018435 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, w441047 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨b, h⟩ := w931502 hA h₀ C₁ hj a
    obtain ⟨c₁, t₁⟩ := w183653 hA h₀ (j + 1) hj b
    obtain ⟨c₂, t₂⟩ := ih (by omega) b
    exact (h (max c₁ c₂)).imp fun _ e =>
      e (t₁.mono le_rfl (le_max_left _ _)) (t₂.mono (le_max_right _ _))
private theorem w234926 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∃ c : ℕ, ∀ᶠ s : Sc in v620471, ∀ j : Fin n,
    ∀ (𝒮 : w889322 A n C₀ s) (z : ℝ), 10 * s.w637976 n C₀ ≤ z → z ≤ C₁ * s.J →
      w978549 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.w485201 5)
        (s.v739766 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => w839896 hA h₀ C₁ (j + 1) j.2 5
  exact ⟨_, Filter.eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end w357961.w080701
