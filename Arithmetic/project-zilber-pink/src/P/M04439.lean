module
public import P.M41135
public import P.M33943
public import P.M47051
public import P.M50574

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w643795
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {N : Finset (OnePoint (ZMod p))}

theorem w520866 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem w478043 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  calc (N.card : ℝ≥0)⁻¹ = (N.card : ℝ≥0)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
    _ = 1 := w520866 hk

theorem w350588 (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h3 : (3 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have h : (N.card : ℝ≥0)⁻¹ * 3 ≤ 1 := by
    calc (N.card : ℝ≥0)⁻¹ * 3 ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
      _ = 1 := w520866 hk
  apply le_tsub_of_add_le_right
  calc (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ (N.card : ℝ≥0)⁻¹ * 3 := by
        rw [mul_comm, show (3 : ℝ≥0) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le'
    _ ≤ 1 := h

theorem w784827 {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • w868153 U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • w868153 U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact h₀
  · exact h₁
  · exact le_rfl

variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n m : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w489369 (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w530770 (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v)
             (w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U) := by
  have w316566 := w478043 hk
  have hb := w076435 hU hUI hm 1 le_rfl (w873089 (U := U) m)
  have he := w076435 hU hUI hm 0 (zero_le') (w531630 (U := U) m)
  have hB := w076435 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (w939464 (U := U) m _)
  have w745764 := w076435 hU hUI hm (N.card : ℝ≥0)⁻¹ w316566 (w651279 (U := U) m _)
  have h1 := w784827 (w531630 (U := U) m) (w873089 (U := U) m) le_rfl (zero_le')
  have h2 := w784827 (w651279 (U := U) m (N.card : ℝ≥0)⁻¹) (w939464 (U := U) m _) le_rfl (w350588 hk)
  rw [w877101 S hb hB he w745764 (fun i μ _ => h1 i μ) (fun i μ _ => h2 i μ) hE,
    w357135 hUI n _ _ (w873089 m) (w939464 m _), w357135 hUI n _ _ (w531630 m) (w651279 m _),
    w327766 hm, w327766 hm, NNReal.coe_sub w316566]
  push_cast
  ring

theorem w657523 (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w225675 (w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * w025060 p (w868153 U) (w868153 U) := by
  have w316566 := w478043 hk
  have hB := w076435 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (w939464 (U := U) m _)
  have w745764 := w076435 hU hUI hm (N.card : ℝ≥0)⁻¹ w316566 (w651279 (U := U) m _)
  have h2 := w784827 (w651279 (U := U) m (N.card : ℝ≥0)⁻¹) (w939464 (U := U) m _) le_rfl (w350588 hk)
  rw [← w206583, w877101 S hB hB w745764 w745764 (fun i μ _ => h2 i μ) (fun i μ _ => h2 i μ) hE,
    w357135 hUI n _ _ (w939464 m _) (w939464 m _), w357135 hUI n _ _ (w651279 m _) (w651279 m _),
    w327766 hm, w327766 hm, NNReal.coe_sub w316566]
  push_cast
  ring

theorem w282901 (hW : w356041) (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    (w784561 N fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v).v892529 (v343061 (K := w702044 p) p v) = (N.card : ℝ≥0) • w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v := by
  rw [w336367, w463505 S hW hU hUI hm hk hE v]

theorem w581387 (hW : w356041) (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) :
    w225675 (w784561 N fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) ^ 2 = (N.card : ℝ) ^ 2 *
      ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * w025060 p (w868153 U) (w868153 U)) := by
  rw [← w628217.w528274 _ (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))), w282901 S hW hU hUI hm hk hE,
    w889675, mul_pow, w657523 S hU hUI hm hk hE]
  push_cast
  ring

theorem w718264 (hW : w356041) (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w628217.v748064 (v343061 (K := w702044 p) p v) (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) (w784561 N fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U)) := by
  refine (w628217.w863831 _ _ _).trans (le_of_eq ?_)
  rw [w282901 S hW hU hUI hm hk hE, w659468, w489369 S hU hUI hm hk hE]
  push_cast
  ring

theorem w531778 :
    (w784561 N fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v).v201174 = ∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) (w784561 N fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) - w225675 (w784561 N fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) ^ 2 := by
  have h := (w739140 N fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v).eq
  unfold w628217.w943908 at h
  rw [Finset.sum_map] at h
  simp only [w714229.w737623] at h
  linarith

end w883580.Cone.w643795
