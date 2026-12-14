module
public import P.M41135
public import P.M33943
public import P.M90746
public import P.M04439
public import P.M50574
public import P.M79343
public import P.M88540

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.w835475

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w050858 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) : (w045069 S n N U m E₁ E₂).w106031 := by
  unfold w045069 w784561
  exact (w518792 p _ _).fin.smul _

theorem w642012 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (w045069 S n N U m E₁ E₂).v892529 (v343061 (K := w702044 p) p s) =
      w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have w532320 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold w045069
  rw [w628217.w407761, w336367, w463505 S hW hU hUI hm hk hE s, smul_smul, inv_mul_cancel₀ w532320, one_smul]

theorem w786636 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) :
    w225675 (w045069 S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * w025060 p (w868153 U) (w868153 U) := by
  rw [← w628217.w528274 _ (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p))), w642012 S hW hU hUI hm hk hE,
    w643795.w657523 S hU hUI hm hk hE]

theorem w478053 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) (r : W.M.F) :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, w530770 r (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) ≤ w530770 (w628217.w220534 _ r) (w045069 S n N U m E₁ E₂) := by
  unfold w045069
  rw [w659468]
  have h := w618355 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) r
  have h' : ∑ w ∈ N, w530770 r (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) =
      ∑ w ∈ N, w530770 (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) r :=
    Finset.sum_congr rfl fun w _ => w044525 _ _
  rw [h']
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem w154767 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) : (w045069 S n N U m E₁ E₂).v201174 ≤ (1 - 2 * (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U) := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have w375690 := w643795.w531778 S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := w643795.w581387 S hW hU hUI hm hk hE
  have w387345 : (w045069 S n N U m E₁ E₂).v201174 = (N.card : ℝ)⁻¹ * (w784561 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v)).v201174 := by
    simp [w045069, w628217.v201174, w628217.w366098, ENNReal.toReal_mul]
  have hc : ∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) ((fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) v) (w784561 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v)) ≤
      ∑ _v ∈ N, (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U)) :=
    Finset.sum_le_sum fun v _ => w643795.w718264 S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  rw [w387345, w375690, hn]
  calc (N.card : ℝ)⁻¹ * (∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) ((fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) v) (w784561 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v)) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * w025060 p (w868153 U) (w868153 U)))
      ≤ (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U))) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * w025060 p (w868153 U) (w868153 U))) := by
        gcongr
    _ = (1 - 2 * (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U) := by
        field_simp
        ring

theorem w045887 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U) - (1 - 2 * (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U) ≤
      ∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (θ v • w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) (w045069 S n N U m E₁ E₂) - (w045069 S n N U m E₁ E₂).v201174 := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have w375690 := w643795.w531778 S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := w643795.w581387 S hW hU hUI hm hk hE
  have w387345 : (w045069 S n N U m E₁ E₂).v201174 = (N.card : ℝ)⁻¹ * (w784561 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v)).v201174 := by
    simp [w045069, w628217.v201174, w628217.w366098, ENNReal.toReal_mul]
  have hcon : ∀ v, w628217.v748064 (v343061 (K := w702044 p) p v) (θ v • (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) v) (w045069 S n N U m E₁ E₂) =
      (N.card : ℝ)⁻¹ * w628217.v748064 (v343061 (K := w702044 p) p v) (θ v • (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) v) (w784561 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v)) := by
    intro v
    unfold w045069
    rw [w628217.w148742]
    push_cast
    rfl
  have key : ∀ v ∈ N, (θ v : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U))) -
      ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U)) - w628217.v748064 (v343061 (K := w702044 p) p v) ((fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) v) (w784561 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v))) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (θ v • (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) v) (w784561 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v)) := by
    intro v w573381
    have hc := w643795.w718264 S hW hU hUI hm hk hE v
    have w663229 : (θ v : ℝ) ≤ 1 := by exact_mod_cast hθ v w573381
    have w965683 : (0 : ℝ) ≤ θ v := (θ v).2
    have w857340 := w628217.w508263 (w784561 N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v)) (v343061 (K := w702044 p) p v) 0 ((fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) v) (θ v) ⟨w965683, w663229⟩
    beta_reduce at w857340
    rw [w628217.w831344, w903466.w539883.w976422 _ (hθ v w573381)] at w857340
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [hcon, ← Finset.mul_sum]
  rw [w387345, w375690, hn]
  have e1 : (N.card : ℝ)⁻¹ * ((∑ v ∈ N, (θ v : ℝ)) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U)))) = (∑ v ∈ N, (θ v : ℝ)) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U)) := by
    field_simp
  have e2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U)))) - (N.card : ℝ)⁻¹ * ((N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * w025060 p (w868153 U) (w868153 U))) =
      (1 - 2 * (N.card : ℝ)⁻¹) * w025060 p (w868153 U) (w868153 U) := by
    field_simp
    ring
  have hm' := mul_le_mul_of_nonneg_left hsum hε
  nlinarith [e1, e2, hm']

theorem w329944 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, w849085 n (a v))
    (hc : ∀ v, w849085 n (c v)) (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < w441589 N (a - c) m μ) {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep (v908891 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z (y v)) (s : OnePoint (ZMod p)) :
    w530770 (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s)
             (w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v))
        (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂ (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂
          y (Function.invFun (v343061 (K := w702044 p) p) v)) (w045069 S n N U m E₁ E₂) := by
  classical
  have w532320 : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have w951981 : (N.card : ℝ)⁻¹ * N.card = 1 := inv_mul_cancel₀ w532320
  have w316566 := w643795.w478043 hk
  have hb := w643795.w076435 hU hUI hm 1 le_rfl (w643795.w873089 (U := U) m)
  have he := w643795.w076435 hU hUI hm 0 zero_le (w643795.w531630 (U := U) m)
  have w758808 := w643795.w784827 (w643795.w531630 (U := U) m) (w643795.w873089 (U := U) m)
    le_rfl zero_le
  have hmeas := w643795.w935520 hU hUI
  set κ := w025060 p (w868153 U) (w868153 U) with hκ
  have w925635 : ∀ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (min (ω v) 1 • w372404 S n (w398937 (m + 1) (w868153 U))
        (w398937 m (w868153 U)) E₁ E₂ v) (w045069 S n N U m E₁ E₂) +
      ((∑ i ∈ Finset.range m, (w025060 p (w883580.v036057 p (a v i)) (w868153 U) + w025060 p (w883580.v036057 p (c v i)) (w868153 U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (w025060 p (w883580.v036057 p (a v m)) (w868153 U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * w025060 p (w883580.v036057 p (c v m)) (w868153 U)) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (w045069 S n N U m E₁ E₂) := by
    intro v w573381
    obtain ⟨ha', hc', w466561, hsa, w890153⟩ := w876814 hU hUI hm (ha v) (hc v) (hac v) (hω v w573381)
    set θ := min (ω v) 1 with hθ
    set a' := a v - θ • w398937 (m + 1) (w868153 U) with w178485
    set c' := c v - θ • w398937 m (w868153 U) with w136706
    have w663229 : θ ≤ 1 := min_le_right _ _
    have w511358 : w849085 n (θ • w398937 (m + 1) (w868153 U)) := w853247 hU hUI hm w663229
    have w191147 : w849085 n (θ • w398937 m (w868153 U)) := w853247 hU hUI hm.le w663229
    have hx : w372404 S n (a v) (c v) E₁ E₂ v =
        θ • w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v ⊞₂ w372404 S n a' c' E₁ E₂ v := by
      conv_lhs => rw [← hsa, ← w890153]
      rw [w532463 S w511358 ha' w191147 hc' hE, w332791 S hb he θ hE]
    have hy0 : 0 ≤ w530770 (w628217.w220534 _ (y v)) (w045069 S n N U m E₁ E₂) := by
      have h := w478053 S hW hU hUI hm hk hE (y v)
      have h0 : ∑ w ∈ N, w530770 (y v) (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          rw [w044525]
          exact w145035 w512847 (w464318 S hb he hE w).1 (w464318 S hb he hE w).2 (hy v w573381)
      rw [h0, mul_zero] at h
      exact h
    have hX := w478053 S hW hU hUI hm hk hE (w372404 S n a' c' E₁ E₂ v)
    have hP := w877101 S ha' hb hc' he w466561 (fun i μ _ => w758808 i μ) hE v
    have hQ : ∀ w, w ≠ v → w530770 (w372404 S n a' c' E₁ E₂ v) (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) =
        v376252 p n a' (w398937 m (w868153 U)) + v376252 p n c' (w398937 (m + 1) (w868153 U)) :=
      fun w hw => w299849 S ha' hb hc' he w466561 (fun i μ _ => w758808 i μ) hE (Ne.symm hw)
    have hsum : ∑ w ∈ N, w530770 (w372404 S n a' c' E₁ E₂ v) (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) =
        (v376252 p n a' (w398937 (m + 1) (w868153 U)) + v376252 p n c' (w398937 m (w868153 U))) +
          ((N.card : ℝ) - 1) * (v376252 p n a' (w398937 m (w868153 U)) + v376252 p n c' (w398937 (m + 1) (w868153 U))) := by
      have hsplit : ∀ w ∈ N, w530770 (w372404 S n a' c' E₁ E₂ v) (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) =
          (v376252 p n a' (w398937 m (w868153 U)) + v376252 p n c' (w398937 (m + 1) (w868153 U))) +
            (if w = v then (v376252 p n a' (w398937 (m + 1) (w868153 U)) + v376252 p n c' (w398937 m (w868153 U))) -
              (v376252 p n a' (w398937 m (w868153 U)) + v376252 p n c' (w398937 (m + 1) (w868153 U))) else 0) := by
        intro w _
        by_cases hwv : w = v
        · subst hwv; rw [if_pos rfl, hP]; ring
        · rw [if_neg hwv, hQ w hwv, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' N v, if_pos w573381]
      ring
    have w565120 := w033023 hUI hm a' 1 (w643795.w873089 (U := U) m)
    have w122798 := w033023 hUI hm a' 0 (w643795.w531630 (U := U) m)
    have w083796 := w033023 hUI hm c' 1 (w643795.w873089 (U := U) m)
    have w740575 := w033023 hUI hm c' 0 (w643795.w531630 (U := U) m)
    have w861954 : ∀ i, a v i = (θ • w398937 (m + 1) (w868153 U)) i + a' i := fun i => by
      conv_lhs => rw [← hsa]
      rfl
    have w553095 : ∀ i, c v i = (θ • w398937 m (w868153 U)) i + c' i := fun i => by
      conv_lhs => rw [← w890153]
      rfl
    have w628006 : ∀ i, i ≤ m → w025060 p (w883580.v036057 p (a v i)) (w868153 U) = w025060 p (w883580.v036057 p (a' i)) (w868153 U) + θ * κ := by
      intro i hi
      refine w067475 hU hUI (ha'.1 i) ⟨ha'.2.1.choose, fun μ => ha'.2.1.choose_spec i μ⟩ θ ?_
      rw [w861954 i, Pi.smul_apply]
      unfold w398937
      rw [if_pos (by omega)]
    have w323235 : ∀ i, i < m → w025060 p (w883580.v036057 p (c v i)) (w868153 U) = w025060 p (w883580.v036057 p (c' i)) (w868153 U) + θ * κ := by
      intro i hi
      refine w067475 hU hUI (hc'.1 i) ⟨hc'.2.1.choose, fun μ => hc'.2.1.choose_spec i μ⟩ θ ?_
      rw [w553095 i, Pi.smul_apply]
      unfold w398937
      rw [if_pos hi]
    have w552238 : c v m = c' m := by
      rw [w553095 m]
      simp [w398937]
    have w553500 : ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (a' i)) (w868153 U) =
        ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (a v i)) (w868153 U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => w628006 i (Finset.mem_range.1 hi).le, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have w236722 : ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (c' i)) (w868153 U) =
        ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (c v i)) (w868153 U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => w323235 i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have w838079 := w628006 m le_rfl
    rw [w552238] at *
    have h1 := w628217.w935685 (w045069 S n N U m E₁ E₂) (v343061 (K := w702044 p) p v) (w372404 S n (a v) (c v) E₁ E₂ v) (y v)
    have h2 := w628217.w935685 (w045069 S n N U m E₁ E₂) (v343061 (K := w702044 p) p v)
      (θ • w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) (w372404 S n a' c' E₁ E₂ v)
    rw [← hx] at h2
    rw [hsum, w565120, w122798, w083796, w740575, w553500, w236722] at hX
    rw [Finset.sum_add_distrib]
    push_cast at hX ⊢
    have key : (N.card : ℝ)⁻¹ * (((∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (a v i)) (w868153 U) - m * θ * κ) +
        1 * w025060 p (w883580.v036057 p (a' m)) (w868153 U) + (∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (c v i)) (w868153 U) - m * θ * κ + 0 * w025060 p (w883580.v036057 p (c' m)) (w868153 U))) +
        ((N.card : ℝ) - 1) * ((∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (a v i)) (w868153 U) - m * θ * κ + 0 * w025060 p (w883580.v036057 p (a' m)) (w868153 U)) +
          (∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (c v i)) (w868153 U) - m * θ * κ + 1 * w025060 p (w883580.v036057 p (c' m)) (w868153 U)))) =
        ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (a v i)) (w868153 U) + ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (c v i)) (w868153 U) -
          2 * m * θ * κ + (N.card : ℝ)⁻¹ * (w025060 p (w883580.v036057 p (a v m)) (w868153 U) - θ * κ) +
          (1 - (N.card : ℝ)⁻¹) * w025060 p (w883580.v036057 p (c' m)) (w868153 U) := by
      rw [w838079]
      linear_combination (∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (a v i)) (w868153 U) +
        ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (c v i)) (w868153 U) - 2 * m * θ * κ + w025060 p (w883580.v036057 p (c' m)) (w868153 U)) * w951981
    linarith
  have w795580 : w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w372404 S n (a (Function.invFun (v343061 (K := w702044 p) p) v))
        (c (Function.invFun (v343061 (K := w702044 p) p) v)) E₁ E₂ (Function.invFun (v343061 (K := w702044 p) p) v) ⊞₂
          y (Function.invFun (v343061 (K := w702044 p) p) v)) (w045069 S n N U m E₁ E₂) =
      ∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (w045069 S n N U m E₁ E₂) -
        (w045069 S n N U m E₁ E₂).v201174 := by
    unfold w628217.w943908
    rw [Finset.sum_map]
    simp only [w714229.w737623]
  have hcon := w045887 S hW hU hUI hm hk hE (fun v => min (ω v) 1) (fun v _ => min_le_right _ _)
  have w401666 := Finset.sum_le_sum w925635
  rw [Finset.sum_add_distrib] at w401666
  have hA := w897255 hW ha hc hac (N := N)
  have hC := w156049 hW ha hc hac (N := N)
  have hCA : ∀ i, ∀ μ ∈ v383305 p, w994188 N a c i μ ≤ w418272 N a c i μ := fun i μ hμ => (w649752 hW ha hc hac i μ hμ).1
  have w536209 := w643795.w076435 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (w643795.w939464 (U := U) m _)
  have w132949 := w643795.w076435 hU hUI hm (N.card : ℝ≥0)⁻¹ w316566 (w643795.w651279 (U := U) m _)
  have w374189 := w643795.w784827 (w643795.w651279 (U := U) m (N.card : ℝ≥0)⁻¹) (w643795.w939464 (U := U) m _)
    le_rfl (w643795.w350588 hk)
  rw [w877101 S hA w536209 hC w132949 hCA (fun i μ _ => w374189 i μ) hE s,
    w033023 hUI hm _ _ (w643795.w939464 m _), w033023 hUI hm _ _ (w643795.w651279 m _), w795580,
    NNReal.coe_sub w316566]
  have htA : ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (w418272 N a c i)) (w868153 U) +
      ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (w994188 N a c i)) (w868153 U) =
      ∑ v ∈ N, ∑ i ∈ Finset.range m, (w025060 p (w883580.v036057 p (a v i)) (w868153 U) + w025060 p (w883580.v036057 p (c v i)) (w868153 U)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => w373634 hW hU hUI ha hc hac i
  have w106705 : w025060 p (w883580.v036057 p (w418272 N a c m)) (w868153 U) + w025060 p (w883580.v036057 p (w994188 N a c m)) (w868153 U) =
      ∑ v ∈ N, w025060 p (w883580.v036057 p (a v m)) (w868153 U) + ∑ v ∈ N, w025060 p (w883580.v036057 p (c v m)) (w868153 U) := by
    rw [w373634 (N := N) hW hU hUI ha hc hac m, Finset.sum_add_distrib]
  have w430034 := w539625 hU hUI ha hc hac ω hω hg
  beta_reduce at hcon
  have hR : ∑ v ∈ N, ((∑ i ∈ Finset.range m, (w025060 p (w883580.v036057 p (a v i)) (w868153 U) + w025060 p (w883580.v036057 p (c v i)) (w868153 U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (w025060 p (w883580.v036057 p (a v m)) (w868153 U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * w025060 p (w883580.v036057 p (c v m)) (w868153 U)) =
      (∑ v ∈ N, ∑ i ∈ Finset.range m, (w025060 p (w883580.v036057 p (a v i)) (w868153 U) + w025060 p (w883580.v036057 p (c v i)) (w868153 U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, w025060 p (w883580.v036057 p (a v m)) (w868153 U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, w025060 p (w883580.v036057 p (c v m)) (w868153 U) := by
    rw [eq_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hR] at w401666
  have hfin : (∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (w418272 N a c i)) (w868153 U) +
        (1 - (N.card : ℝ)⁻¹) * w025060 p (w883580.v036057 p (w418272 N a c m)) (w868153 U)) +
      (∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (w994188 N a c i)) (w868153 U) +
        (N.card : ℝ)⁻¹ * w025060 p (w883580.v036057 p (w994188 N a c m)) (w868153 U)) =
      ((∑ v ∈ N, ∑ i ∈ Finset.range m, (w025060 p (w883580.v036057 p (a v i)) (w868153 U) + w025060 p (w883580.v036057 p (c v i)) (w868153 U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, w025060 p (w883580.v036057 p (a v m)) (w868153 U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, w025060 p (w883580.v036057 p (c v m)) (w868153 U)) +
      ((∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * κ - (1 - 2 * (N.card : ℝ)⁻¹) * κ) := by
    linear_combination htA + (1 / 2 : ℝ) * w106705 + (1 / 2 - (N.card : ℝ)⁻¹) * w430034
  push_cast
  linarith [w401666, hcon, hfin]


end w883580.Cone
