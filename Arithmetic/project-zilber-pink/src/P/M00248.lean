import Mathlib
import P.M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.B.w802600

open scoped NNReal ENNReal Topology
open Filter w211692.B

noncomputable section

section Norms

variable {σ : Type} [Fintype σ]

theorem w845028 (F : (σ →₀ ℕ) → ℂ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (F : MvPowerSeries σ ℂ) = F n := rfl

theorem w705579 (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by simp [wt]

theorem w868425 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem w925656 {ρ : σ → ℝ≥0} (hρ : w045484 ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  exact_mod_cast (hρ i).ne'

theorem w795782 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem w517183 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) :
    wt ρ a = ((∏ i, ρ i ^ a i : ℝ≥0) : ℝ≥0∞) := by
  simp [wt]

theorem w437962 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α ≤ w982518 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) α

theorem w690101 {x w y : ℝ≥0∞} (hw : w ≠ 0) (h : x * w ≤ y) (hy : y < ⊤) : x < ⊤ := by
  by_contra hx
  rw [not_lt, top_le_iff] at hx
  rw [hx, ENNReal.top_mul hw] at h
  exact hy.ne (top_le_iff.1 h)

theorem w537902 (ha : w494149) (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) :
    w982518 ρ (-f) = w982518 ρ f := by
  have := (ha σ ρ f 0 (-1)).2.1
  rw [neg_one_smul] at this
  simpa using this

theorem w898353 (ha : w494149) (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    w982518 ρ (f - g) ≤ w982518 ρ f + w982518 ρ g := by
  rw [sub_eq_add_neg, ← w537902 ha ρ g]
  exact (ha σ ρ f (-g) 0).1

theorem w852179 (ha : w494149) {ι : Type} (ρ : σ → ℝ≥0) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) : w982518 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, w982518 ρ (F i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [w211692.B.w113202]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc w982518 ρ (F i + ∑ j ∈ s, F j) ≤ w982518 ρ (F i) + w982518 ρ (∑ j ∈ s, F j) :=
          (ha σ ρ _ _ 0).1
      _ ≤ _ := by gcongr

theorem w611648 (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) (c : ℂ) :
    w982518 ρ (MvPowerSeries.monomial α c) = (‖c‖₊ : ℝ≥0∞) * wt ρ α := by
  classical
  unfold w982518
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro β hβ
    simp [MvPowerSeries.coeff_monomial, hβ]

theorem w631096 {ρ : σ → ℝ≥0} (hρ : w045484 ρ) {f : MvPowerSeries σ ℂ} (hf : w982518 ρ f < ⊤) :
    f ∈ w636764 σ := ⟨ρ, hρ, hf⟩

theorem w886230 : w045484 (fun _ : σ => (1 : ℝ≥0)) := fun _ => one_pos

theorem w793078 (α : σ →₀ ℕ) (c : ℂ) : MvPowerSeries.monomial α c ∈ w636764 σ :=
  w631096 w886230 (by
    rw [w611648]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (w795782 _ _)))

theorem w477838 : (0 : MvPowerSeries σ ℂ) ∈ w636764 σ :=
  w631096 w886230 (by simp [w211692.B.w113202])

theorem w355723 : (1 : MvPowerSeries σ ℂ) ∈ w636764 σ := by
  rw [← MvPowerSeries.monomial_zero_one]
  exact w793078 0 1

theorem w461457 {ρ ρ' : σ → ℝ≥0} (h : w045484 ρ) (h' : w045484 ρ') :
    w045484 (fun i => min (ρ i) (ρ' i)) := fun i => lt_min (h i) (h' i)

theorem w155830 (ha : w494149) (hc : w888116) {f g : MvPowerSeries σ ℂ} (hf : f ∈ w636764 σ)
    (hg : g ∈ w636764 σ) : f + g ∈ w636764 σ := by
  obtain ⟨ρ, hρ, w475551⟩ := hf
  obtain ⟨ρ', w694965, w206356⟩ := hg
  refine w631096 (w461457 hρ w694965)
    (lt_of_le_of_lt (ha σ _ f g 0).1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) w475551
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) w206356

theorem w466333 (hb : w371885) (hc : w888116) {f g : MvPowerSeries σ ℂ} (hf : f ∈ w636764 σ)
    (hg : g ∈ w636764 σ) : f * g ∈ w636764 σ := by
  obtain ⟨ρ, hρ, w475551⟩ := hf
  obtain ⟨ρ', w694965, w206356⟩ := hg
  refine w631096 (w461457 hρ w694965)
    (lt_of_le_of_lt (hb σ _ f g) (ENNReal.mul_lt_top ?_ ?_))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) w475551
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) w206356

theorem w331044 (ha : w494149) {f : MvPowerSeries σ ℂ} (hf : f ∈ w636764 σ) : -f ∈ w636764 σ := by
  obtain ⟨ρ, hρ, w475551⟩ := hf
  exact w631096 hρ (by rwa [w537902 ha])

theorem w789894 (ha : w494149) (hc : w888116) {f g : MvPowerSeries σ ℂ} (hf : f ∈ w636764 σ)
    (hg : g ∈ w636764 σ) : f - g ∈ w636764 σ := by
  rw [sub_eq_add_neg]
  exact w155830 ha hc hf (w331044 ha hg)

def w729691 (ha : w494149) (hb : w371885) (hc : w888116) (σ : Type) [Fintype σ] :
    Subring (MvPowerSeries σ ℂ) where
  carrier := w636764 σ
  mul_mem' := w466333 hb hc
  one_mem' := w355723
  add_mem' := w155830 ha hc
  zero_mem' := w477838
  neg_mem' := w331044 ha

theorem w070411 (ha : w494149) (hb : w371885) (hc : w888116) {x : MvPowerSeries σ ℂ} :
    x ∈ w729691 ha hb hc σ ↔ x ∈ w636764 σ := Iff.rfl

end Norms

section Order

variable {σ : Type} [Fintype σ]

def w682678 (σ : Type) [Fintype σ] (i : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ i)

theorem w137692 (i : σ) : (w682678 σ i).Prime := Nat.prime_nth_prime _

theorem w093277 : Function.Injective (w682678 σ) := by
  intro i j h
  have := Nat.nth_injective (by exact Nat.infinite_setOfPred_prime) h
  exact (Fintype.equivFin σ).injective (Fin.ext this)

def w856897 (α : σ →₀ ℕ) : ℕ := ∏ i, w682678 σ i ^ α i

theorem w979766 (α : σ →₀ ℕ) : 0 < w856897 α :=
  Finset.prod_pos fun i _ => pow_pos (w137692 i).pos _

theorem w638593 (α : σ →₀ ℕ) (i : σ) : (w856897 α).factorization (w682678 σ i) = α i := by
  classical
  unfold w856897
  rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (w137692 j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, (w137692 i).factorization]
    simp
  · intro j _ hj
    rw [Nat.factorization_pow, (w137692 j).factorization]
    simp [Finsupp.single_apply, w093277.ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem w076988 : Function.Injective (w856897 (σ := σ)) := fun a b h =>
  Finsupp.ext fun i => by rw [← w638593 a i, ← w638593 b i, h]

open Classical in
def w957393 (f : MvPowerSeries σ ℂ) : σ →₀ ℕ :=
  if h : ∃ α, MvPowerSeries.coeff α f ≠ 0 then
    Function.argminOn w856897 {α | MvPowerSeries.coeff α f ≠ 0} h else 0

theorem w293087 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    ∃ α, MvPowerSeries.coeff α f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPowerSeries.ext fun n => by simp [h n])

theorem w701928 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : MvPowerSeries.coeff (w957393 f) f ≠ 0 := by
  have h := w293087 hf
  unfold w957393
  rw [dif_pos h]
  exact Function.argminOn_mem w856897 {α | MvPowerSeries.coeff α f ≠ 0} h

theorem w976470 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) {α : σ →₀ ℕ}
    (hα : MvPowerSeries.coeff α f ≠ 0) (w713276 : α ≠ w957393 f) : w856897 (w957393 f) < w856897 α := by
  have h := w293087 hf
  have hle : w856897 (w957393 f) ≤ w856897 α := by
    unfold w957393
    rw [dif_pos h]
    exact not_lt.1 (Function.not_lt_argminOn w856897 {α | MvPowerSeries.coeff α f ≠ 0} hα)
  exact lt_of_le_of_ne hle fun e => w713276 (w076988 e).symm

end Order

section Weights

variable {σ : Type} [Fintype σ]

def w398963 (σ : Type) [Fintype σ] (s : ℕ) : σ → ℝ≥0 := fun i => ((w682678 σ i : ℝ≥0) ^ s)⁻¹

theorem w729008 (s : ℕ) : w045484 (w398963 σ s) := fun i => by
  unfold w398963
  have : (0 : ℝ≥0) < (w682678 σ i : ℝ≥0) := by exact_mod_cast (w137692 i).pos
  positivity

theorem w547761 (s : ℕ) (α : σ →₀ ℕ) :
    wt (w398963 σ s) α = ((((w856897 α : ℕ) : ℝ≥0) ^ s)⁻¹ : ℝ≥0) := by
  rw [w517183]
  congr 1
  unfold w398963 w856897
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem w272060 (s : ℕ) (i : σ) : w398963 σ s i ≤ (2⁻¹ : ℝ≥0) ^ s := by
  unfold w398963
  rw [inv_pow]
  have h2 : (2 : ℝ≥0) ≤ (w682678 σ i : ℝ≥0) := by exact_mod_cast (w137692 i).two_le
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 s)

theorem w061897 (ε : ℝ≥0) (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, w398963 σ s i < ε := by
  have ht : Tendsto (fun s : ℕ => (2⁻¹ : ℝ≥0) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs i
  exact lt_of_le_of_lt (w272060 s i) hs

theorem w151106 (hc : w888116) (t : MvPowerSeries σ ℂ) (ht : t ∈ w636764 σ) :
    ∀ᶠ s in atTop, w982518 (w398963 σ s) t < ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := ht
  have : ∀ᶠ s in atTop, ∀ i, w398963 σ s i ≤ ρ i :=
    Filter.eventually_all.2 fun i => (w061897 (ρ i) (hρ i)).mono fun s hs => (hs i).le
  filter_upwards [this] with s hs
  exact lt_of_le_of_lt (hc σ _ _ hs t) hfin

end Weights

section w813283

variable {σ : Type} [Fintype σ]

theorem w502665 (ha : w494149) (hc : w888116) (g : MvPowerSeries σ ℂ) (hg : g ∈ w636764 σ)
    (a : σ →₀ ℕ) (h1 : MvPowerSeries.coeff a g = 1)
    (hlt : ∀ α, α ≠ a → MvPowerSeries.coeff α g ≠ 0 → w856897 a < w856897 α) :
    ∀ᶠ s in atTop, w982518 (w398963 σ s) (g - MvPowerSeries.monomial a 1) ≤ wt (w398963 σ s) a / 2 := by
  classical
  set u := g - MvPowerSeries.monomial a (1 : ℂ) with w428303
  have hu : ∀ α, MvPowerSeries.coeff α u ≠ 0 → w856897 a + 1 ≤ w856897 α := by
    intro α hα
    by_cases hαa : α = a
    · subst hαa
      simp [u, h1, MvPowerSeries.coeff_monomial] at hα
    · have : MvPowerSeries.coeff α g ≠ 0 := by
        simpa [u, MvPowerSeries.coeff_monomial, hαa] using hα
      exact hlt α hαa this
  obtain ⟨s₀, hs₀⟩ := (w151106 hc u (w789894 ha hc hg (w793078 a 1))).exists
  set M : ℝ≥0 := (w982518 (w398963 σ s₀) u).toNNReal with hM
  have w775561 : w982518 (w398963 σ s₀) u = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hs₀.ne).symm
  set c : ℝ≥0 := ((w856897 a : ℕ) : ℝ≥0) with w215133
  have hc0 : 0 < c := by
    simp only [c]
    exact_mod_cast w979766 a
  set d : ℝ≥0 := c + 1 with w760176
  have hbound : ∀ t : ℕ, w982518 (w398963 σ (s₀ + t)) u ≤
      (M : ℝ≥0∞) * (((d ^ t)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [← w775561]
    unfold w982518
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : MvPowerSeries.coeff α u = 0
    · simp [hα]
    · rw [mul_assoc]
      gcongr
      rw [w547761, w547761, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hN : d ≤ ((w856897 α : ℕ) : ℝ≥0) := by
        have := hu α hα
        simp only [d, c]
        exact_mod_cast this
      rw [pow_add, mul_inv]
      gcongr
  have hr : 1 < d / c := by
    rw [one_lt_div hc0]
    exact lt_add_one c
  have hT : ∀ᶠ t in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ t :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop _
  have hT' : ∀ᶠ s in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ (s - s₀) :=
    (tendsto_sub_atTop_nat s₀).eventually hT
  filter_upwards [hT', eventually_ge_atTop s₀] with s hs1 w344415
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le w344415
  rw [Nat.add_sub_cancel_left] at hs1
  refine (hbound t).trans ?_
  rw [w547761, ← ENNReal.coe_mul, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe]
  rw [div_pow, le_div_iff₀ (pow_pos hc0 t)] at hs1
  have hdt : 0 < d ^ t := by positivity
  have hc' : c ≠ 0 := hc0.ne'
  rw [← div_eq_mul_inv, div_le_iff₀ hdt]
  calc M = 2 * M * c ^ (s₀ + t) * ((c ^ (s₀ + t))⁻¹ / 2) := by field_simp
    _ ≤ d ^ t * ((c ^ (s₀ + t))⁻¹ / 2) := by
        gcongr
        rw [pow_add, ← mul_assoc]
        exact hs1
    _ = (c ^ (s₀ + t))⁻¹ / 2 * d ^ t := mul_comm _ _

end w813283

section Basis

variable {σ : Type} [Fintype σ]

theorem w624444 (c : ℂ) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.monomial 0 c * f) = c * MvPowerSeries.coeff α f := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp

theorem w670398 (ha : w494149) (hb : w371885) (hc : w888116) (I : Ideal (w729691 ha hb hc σ)) :
    ∃ (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ),
      (∀ a ∈ A, ∃ hg : g a ∈ w636764 σ, (⟨g a, hg⟩ : w729691 ha hb hc σ) ∈ I) ∧
      (∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
        ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → w856897 a < w856897 α) ∧
      ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ w957393 (f : MvPowerSeries σ ℂ) := by
  classical
  let E : Set (σ →₀ ℕ) :=
    {e | ∃ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 ∧ w957393 (f : MvPowerSeries σ ℂ) = e}
  let Mi : Set (σ →₀ ℕ) := {e | Minimal (· ∈ E) e}
  have w137548 : E.IsPWO := Set.isPWO_of_wellQuasiOrderedLE E
  have w170259 : Mi.Finite := by
    have hanti : IsAntichain (· ≤ ·) Mi := by
      intro x hx y hy w713276 hle
      exact w713276 (le_antisymm hle (hy.2 hx.1 hle))
    exact WellQuasiOrderedLE.finite_of_isAntichain hanti
  let pick : (σ →₀ ℕ) → w729691 ha hb hc σ := fun e => if he : e ∈ E then Classical.choose he else 0
  have w816570 : ∀ e ∈ E, pick e ∈ I ∧ (pick e : MvPowerSeries σ ℂ) ≠ 0 ∧
      w957393 (pick e : MvPowerSeries σ ℂ) = e := by
    intro e he
    simp only [pick, dif_pos he]
    exact Classical.choose_spec he
  let g : (σ →₀ ℕ) → MvPowerSeries σ ℂ := fun e =>
    MvPowerSeries.monomial 0 ((MvPowerSeries.coeff e (pick e : MvPowerSeries σ ℂ))⁻¹) *
      (pick e : MvPowerSeries σ ℂ)
  refine ⟨w170259.toFinset, g, ?_, ?_, ?_⟩
  · intro a w772803
    have w931121 : a ∈ E := ((Set.Finite.mem_toFinset w170259).1 w772803).1
    refine ⟨w466333 hb hc (w793078 _ _) (pick a).2, ?_⟩
    have : (⟨g a, w466333 hb hc (w793078 _ _) (pick a).2⟩ : w729691 ha hb hc σ) =
        ⟨MvPowerSeries.monomial 0 ((MvPowerSeries.coeff a (pick a : MvPowerSeries σ ℂ))⁻¹),
          w793078 _ _⟩ * pick a := rfl
    rw [this]
    exact I.mul_mem_left _ (w816570 a w931121).1
  · intro a w772803
    have w931121 : a ∈ E := ((Set.Finite.mem_toFinset w170259).1 w772803).1
    obtain ⟨-, w713276, w625139⟩ := w816570 a w931121
    have hmem := w701928 w713276
    rw [w625139] at hmem
    refine ⟨?_, ?_⟩
    · simp only [g]
      rw [w624444, inv_mul_cancel₀ hmem]
    · intro α hαa hα
      simp only [g] at hα
      rw [w624444] at hα
      have hα' : MvPowerSeries.coeff α (pick a : MvPowerSeries σ ℂ) ≠ 0 := right_ne_zero_of_mul hα
      have := w976470 w713276 hα' (by rw [w625139]; exact hαa)
      rwa [w625139] at this
  · intro f hf w029106
    have hE : w957393 (f : MvPowerSeries σ ℂ) ∈ E := ⟨f, hf, w029106, rfl⟩
    obtain ⟨m, hm, w159613⟩ := w137548.exists_le_minimal hE
    exact ⟨m, (Set.Finite.mem_toFinset w170259).2 w159613, hm⟩

theorem w124983 {x : ℝ≥0∞} (hx : x < ⊤) : 2 * x < ⊤ :=
  ENNReal.mul_lt_top (by simp) hx

theorem w414858 (ha : w494149) (hb : w371885) (hc : w888116) (h4 : w529457) (I : Ideal (w729691 ha hb hc σ))
    (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ)
    (w249795 : ∀ a ∈ A, ∃ hg : g a ∈ w636764 σ, (⟨g a, hg⟩ : w729691 ha hb hc σ) ∈ I)
    (hlead : ∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
      ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → w856897 a < w856897 α)
    (w159613 : ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ w957393 (f : MvPowerSeries σ ℂ)) :
    ∀ᶠ s in atTop, ∀ f ∈ I, w982518 (w398963 σ s) (f : MvPowerSeries σ ℂ) < ⊤ →
      ∃ q : A → MvPowerSeries σ ℂ, (∀ a, q a ∈ w636764 σ) ∧
        (f : MvPowerSeries σ ℂ) = ∑ a, q a * g a ∧
        ∑ a, w982518 (w398963 σ s) (q a) * wt (w398963 σ s) (a : σ →₀ ℕ) ≤
          2 * w982518 (w398963 σ s) (f : MvPowerSeries σ ℂ) := by
  classical
  have w000881 : ∀ᶠ s in atTop, ∀ a : A,
      w982518 (w398963 σ s) (g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) ≤
        wt (w398963 σ s) (a : σ →₀ ℕ) / 2 :=
    Filter.eventually_all.2 fun a =>
      w502665 ha hc (g a) (w249795 a a.2).1 a (hlead a a.2).1 (hlead a a.2).2
  filter_upwards [w000881] with s hs
  intro f hfI hfin
  obtain ⟨h, r, hfr, hbound, w035530⟩ := h4 σ A (w398963 σ s) (w729008 s) (fun a => (a : σ →₀ ℕ))
    (fun a => g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) hs (f : MvPowerSeries σ ℂ) hfin
  have w511102 : (f : MvPowerSeries σ ℂ) = ∑ a, h a * g a + r := by
    simpa only [add_sub_cancel] using hfr
  have w025590 : ∀ a, h a ∈ w636764 σ := by
    intro a
    refine w631096 (w729008 s) (w690101 (w925656 (w729008 s) (a : σ →₀ ℕ)) ?_
      (w124983 hfin))
    exact le_trans (Finset.single_le_sum (f := fun a => w982518 (w398963 σ s) (h a) *
      wt (w398963 σ s) (a : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ a)) hbound
  let rr : w729691 ha hb hc σ := f - ∑ a, (⟨h a, (w070411 ha hb hc).2 (w025590 a)⟩ : w729691 ha hb hc σ) *
    ⟨g a, (w070411 ha hb hc).2 (w249795 a a.2).1⟩
  have w923386 : rr ∈ I :=
    I.sub_mem hfI (I.sum_mem fun a _ => I.mul_mem_left _ (w249795 a a.2).2)
  have w227885 : (rr : MvPowerSeries σ ℂ) = r := by
    simp only [rr]
    push_cast
    rw [w511102]
    ring
  have hr0 : r = 0 := by
    by_contra hr
    obtain ⟨a, w772803, hle⟩ := w159613 rr w923386 (by rw [w227885]; exact hr)
    rw [w227885] at hle
    exact w035530 (w957393 r) (w701928 hr) ⟨a, w772803⟩ hle
  exact ⟨h, w025590, by rw [w511102, hr0, add_zero], hbound⟩

end Basis

section w399263

theorem w593830 (ha : w494149) (hb : w371885) (hc : w888116) (h4 : w529457) : w390086 := by
  intro σ K _ _ J _ a w278159 ε hε
  classical
  let a' : ∀ k, J k → w729691 ha hb hc σ := fun k j => ⟨a k j, (w070411 ha hb hc).2 (w278159 k j)⟩
  let I : K → Ideal (w729691 ha hb hc σ) := fun k => Ideal.span (Set.range (a' k))
  choose A g w249795 hlead w159613 using fun k => w670398 ha hb hc (I k)
  have hcx : ∀ k (e : A k), ∃ c : J k → w729691 ha hb hc σ,
      ∑ j, c j * a' k j = ⟨g k e, (w070411 ha hb hc).2 (w249795 k e e.2).1⟩ :=
    fun k e => (Ideal.mem_span_range_iff_exists_fun).1 (w249795 k e e.2).2
  choose c w863149 using hcx
  have E2 := Filter.eventually_all.2 fun k =>
    w414858 ha hb hc h4 (I k) (A k) (g k) (w249795 k) (hlead k) (w159613 k)
  have w209888 : ∀ᶠ s in atTop, ∀ k (e : A k) (j : J k),
      w982518 (w398963 σ s) (c k e j : MvPowerSeries σ ℂ) < ⊤ :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun e =>
      Filter.eventually_all.2 fun j => w151106 hc _ (c k e j).2
  obtain ⟨s, hs1, w344415, w874173⟩ := ((w061897 (σ := σ) ε hε).and (E2.and w209888)).exists
  set ρ := w398963 σ s with hρ
  let d : ∀ k, A k → J k → ℝ≥0 := fun k e j =>
    (2 * w982518 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ)).toNNReal
  have hd : ∀ k e j, ((d k e j : ℝ≥0) : ℝ≥0∞) =
      2 * w982518 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ) := by
    intro k e j
    exact ENNReal.coe_toNNReal
      (ENNReal.div_lt_top (w124983 (w874173 k e j)).ne (w925656 (w729008 s) _)).ne
  refine ⟨ρ, w729008 s, hs1, ∑ k, ∑ e : A k, ∑ j, d k e j, ?_⟩
  intro k f hf w160923
  have w439759 : f ∈ w636764 σ := w631096 (w729008 s) hf
  have hfI : (⟨f, (w070411 ha hb hc).2 w439759⟩ : w729691 ha hb hc σ) ∈ I k := by
    obtain ⟨h, w025590, hfh⟩ := w160923
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j => ⟨h j, (w070411 ha hb hc).2 (w025590 j)⟩, Subtype.ext ?_⟩
    simp only [a']
    push_cast
    exact hfh.symm
  obtain ⟨q, w966650, hfq, hqb⟩ := w344415 k _ hfI hf
  have hg : ∀ e : A k, g k e = ∑ j, (c k e j : MvPowerSeries σ ℂ) * a k j := by
    intro e
    have := congrArg Subtype.val (w863149 k e)
    simp only [a'] at this
    push_cast at this
    exact this.symm
  refine ⟨fun j => ∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ), ?_, ?_⟩
  · change f = _ at hfq
    rw [hfq]
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    have hq : ∀ e : A k, w982518 ρ (q e) ≤ 2 * w982518 ρ f / wt ρ (e : σ →₀ ℕ) := by
      intro e
      rw [ENNReal.le_div_iff_mul_le (Or.inl (w925656 (w729008 s) _))
        (Or.inl (w795782 _ _))]
      exact le_trans (Finset.single_le_sum (f := fun e : A k => w982518 ρ (q e) *
        wt ρ (e : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ e)) hqb
    have hsum : ∑ e : A k, d k e j ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
      calc ∑ e : A k, d k e j ≤ ∑ e : A k, ∑ j', d k e j' :=
            Finset.sum_le_sum fun e _ =>
              Finset.single_le_sum (f := fun j' => d k e j') (fun _ _ => zero_le)
                (Finset.mem_univ j)
        _ ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
            Finset.single_le_sum (f := fun k' => ∑ e : A k', ∑ j', d k' e j')
              (fun _ _ => zero_le) (Finset.mem_univ k)
    calc w982518 ρ (∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ))
        ≤ ∑ e : A k, w982518 ρ (q e * (c k e j : MvPowerSeries σ ℂ)) := w852179 ha ρ _ _
      _ ≤ ∑ e : A k, w982518 ρ (q e) * w982518 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => hb σ ρ _ _
      _ ≤ ∑ e : A k, (2 * w982518 ρ f / wt ρ (e : σ →₀ ℕ)) *
            w982518 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hq e) zero_le
      _ = ∑ e : A k, ((d k e j : ℝ≥0) : ℝ≥0∞) * w982518 ρ f := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hd]
          simp only [div_eq_mul_inv]
          ring
      _ = ((∑ e : A k, d k e j : ℝ≥0) : ℝ≥0∞) * w982518 ρ f := by
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ((∑ k, ∑ e : A k, ∑ j, d k e j : ℝ≥0) : ℝ≥0∞) * w982518 ρ f :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hsum) zero_le

theorem w288879 (ha : w494149) (hb : w371885) (hc : w888116) (h4 : w529457) : w302640 := by
  intro σ _ S hS
  classical
  let S' : Set (w729691 ha hb hc σ) := {x | (x : MvPowerSeries σ ℂ) ∈ S}
  let I : Ideal (w729691 ha hb hc σ) := Ideal.span S'
  obtain ⟨A, g, w249795, hlead, w159613⟩ := w670398 ha hb hc I
  have hT : ∀ e : A, ∃ T : Finset (w729691 ha hb hc σ), (↑T : Set (w729691 ha hb hc σ)) ⊆ S' ∧
      (⟨g e, (w070411 ha hb hc).2 (w249795 e e.2).1⟩ : w729691 ha hb hc σ) ∈
        Submodule.span (w729691 ha hb hc σ) (↑T : Set (w729691 ha hb hc σ)) :=
    fun e => Submodule.mem_span_finite_of_mem_span (w249795 e e.2).2
  choose T hTS w467158 using hT
  let w639170 : Finset (w729691 ha hb hc σ) := Finset.univ.biUnion T
  refine ⟨w639170.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hy
    exact hTS e he
  · intro f hf
    have w439759 : f ∈ w636764 σ := hS hf
    have hfI : (⟨f, (w070411 ha hb hc).2 w439759⟩ : w729691 ha hb hc σ) ∈ I := Ideal.subset_span hf
    obtain ⟨s, hs1, w344415⟩ :=
      ((w414858 ha hb hc h4 I A g w249795 hlead w159613).and (w151106 hc f w439759)).exists
    obtain ⟨q, w966650, hfq, -⟩ := hs1 _ hfI w344415
    have w477261 : (⟨f, (w070411 ha hb hc).2 w439759⟩ : w729691 ha hb hc σ) ∈
        Submodule.span (w729691 ha hb hc σ) (↑w639170 : Set (w729691 ha hb hc σ)) := by
      have : (⟨f, (w070411 ha hb hc).2 w439759⟩ : w729691 ha hb hc σ) =
          ∑ e : A, (⟨q e, (w070411 ha hb hc).2 (w966650 e)⟩ : w729691 ha hb hc σ) *
            ⟨g e, (w070411 ha hb hc).2 (w249795 e e.2).1⟩ := by
        apply Subtype.ext
        push_cast
        exact hfq
      rw [this]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (Finset.mem_univ e))) (w467158 e)
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 w477261
    refine ⟨fun x => if hx : (x : MvPowerSeries σ ℂ) ∈ w636764 σ then
      ((cf ⟨x, (w070411 ha hb hc).2 hx⟩ : w729691 ha hb hc σ) : MvPowerSeries σ ℂ) else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with hx
      · exact (cf _).2
      · exact w477838
    · have h1 := congrArg Subtype.val hcf
      simp only [smul_eq_mul] at h1
      push_cast at h1
      rw [Finset.sum_coe_sort (w639170.image Subtype.val) (fun x => (if hx : x ∈ w636764 σ then
        ((cf ⟨x, (w070411 ha hb hc).2 hx⟩ : w729691 ha hb hc σ) : MvPowerSeries σ ℂ) else 0) * x),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : (y : MvPowerSeries σ ℂ) ∈ w636764 σ := y.2
      rw [dif_pos hy]

end w399263

section w283895

variable {Λ X : Type}

abbrev w986635 (e : Λ ⊕ X →₀ ℕ) : (Λ →₀ ℕ) × (X →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp e

theorem w901860 (e : Λ ⊕ X →₀ ℕ) : w380442 (w986635 e).1 (w986635 e).2 = e := by
  simp [w380442, w986635]

theorem w763806 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : w986635 (w380442 γ β) = (γ, β) := by
  simp [w380442, w986635]

theorem w095755 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : Λ) : w380442 γ β (Sum.inl i) = γ i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inl _ _

theorem w966250 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : X) : w380442 γ β (Sum.inr i) = β i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inr _ _

theorem w107850 (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    w380442 γ β + w380442 γ' β' = w380442 (γ + γ') (β + β') := by
  ext x
  cases x <;> simp [w095755, w966250]

theorem w078617 {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    w380442 γ β ≤ w380442 γ' β' ↔ γ ≤ γ' ∧ β ≤ β' := by
  simp only [Finsupp.le_def, Sum.forall, w095755, w966250]

theorem w679871 (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    w380442 γ β - w380442 γ' β' = w380442 (γ - γ') (β - β') := by
  ext x
  cases x <;> simp [w095755, w966250]

theorem w445703 {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    w380442 γ β = w380442 γ' β' ↔ γ = γ' ∧ β = β' := by
  constructor
  · intro h
    have := congrArg w986635 h
    rw [w763806, w763806] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem w615723 (P Q : Λ ⊕ X →₀ ℕ) : w986635 (P + Q) = w986635 P + w986635 Q := by
  rw [← w901860 P, ← w901860 Q, w107850, w763806, w763806, w763806]
  rfl

theorem w673128 (F : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) (γ : Λ →₀ ℕ) :
    MvPowerSeries.coeff γ (slice F β) = MvPowerSeries.coeff (w380442 γ β) F := rfl

theorem w710308 {F G : MvPowerSeries (Λ ⊕ X) ℂ} (h : ∀ β, slice F β = slice G β) : F = G := by
  ext e
  have := congrArg (MvPowerSeries.coeff (w986635 e).1) (h (w986635 e).2)
  rwa [w673128, w673128, w901860] at this

theorem w837815 {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (∑ i ∈ s, F i) β = ∑ i ∈ s, slice (F i) β := by
  ext γ
  rw [w673128, map_sum, map_sum]
  simp only [w673128]

theorem w882367 (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (w986635 e).2 = 0) :
    MvPowerSeries.coeff e (w639974 (X := X) a) = MvPowerSeries.coeff (w986635 e).1 a := by
  change w639974 (X := X) a e = _
  simp only [w639974]
  rw [if_pos h]

theorem w037937 (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (w986635 e).2 ≠ 0) :
    MvPowerSeries.coeff e (w639974 (X := X) a) = 0 := by
  change w639974 (X := X) a e = _
  simp only [w639974]
  rw [if_neg h]

theorem w648753 (a : MvPowerSeries Λ ℂ) (V : MvPowerSeries (Λ ⊕ X) ℂ) (η : X →₀ ℕ) :
    slice (w639974 a * V) η = a * slice V η := by
  classical
  ext δ
  rw [w673128, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [w673128]
  have w107972 : ∀ p : (Λ →₀ ℕ) × (Λ →₀ ℕ),
      MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff (w380442 p.2 η) V =
        MvPowerSeries.coeff (w380442 p.1 0) (w639974 (X := X) a) *
          MvPowerSeries.coeff (w380442 p.2 η) V := by
    intro p
    rw [w882367 a _ (by rw [w763806]), w763806]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (w380442 p.1 0, w380442 p.2 η)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [w107850, hp, zero_add]
  · intro p _ _ q _ _ h
    simp only [Prod.mk.injEq, w445703] at h
    exact Prod.ext h.1.1 h.2.1
  · intro P hP w713276
    have h1 : (w986635 P.1).2 = 0 := by
      by_contra h
      apply w713276
      rw [w037937 a P.1 h, zero_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hP
    have hsx := congrArg w986635 hP
    rw [w615723, w763806] at hsx
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h1, zero_add] at hsx
    have w788995 : (w380442 (w986635 P.1).1 0, w380442 (w986635 P.2).1 η) = P := by
      refine Prod.ext ?_ ?_
      · show w380442 (w986635 P.1).1 0 = P.1
        rw [← h1, w901860]
      · show w380442 (w986635 P.2).1 η = P.2
        rw [← hsx.2, w901860]
    refine ⟨((w986635 P.1).1, (w986635 P.2).1), Finset.HasAntidiagonal.mem_antidiagonal.2 hsx.1, ?_, w788995⟩
    rw [w107972]
    have e1 : w380442 ((w986635 P.1).1, (w986635 P.2).1).1 0 = P.1 := congrArg Prod.fst w788995
    have e2 : w380442 ((w986635 P.1).1, (w986635 P.2).1).2 η = P.2 := congrArg Prod.snd w788995
    rw [e1, e2]
    exact w713276
  · intro p _ _
    exact w107972 p

theorem w381078 (γ : X →₀ ℕ) (W : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (w045681 γ * W) β = if γ ≤ β then slice W (β - γ) else 0 := by
  ext δ
  rw [w673128, w045681, MvPowerSeries.coeff_monomial_mul]
  by_cases h : γ ≤ β
  · rw [if_pos (w078617.2 ⟨zero_le, h⟩), if_pos h, one_mul, w679871, tsub_zero,
      w673128]
  · rw [if_neg (fun h' => h (w078617.1 h').2), if_neg h, map_zero]

theorem w592237 (c : MvPowerSeries Λ ℂ) (γ : X →₀ ℕ) (V : MvPowerSeries (Λ ⊕ X) ℂ)
    (β : X →₀ ℕ) :
    slice (w639974 c * w045681 γ * V) β = if γ ≤ β then c * slice V (β - γ) else 0 := by
  rw [show w639974 c * w045681 γ * V = w045681 γ * (w639974 c * V) by ring, w381078]
  split_ifs
  · rw [w648753]
  · rfl

end w283895

section w442963

theorem w285532 (ha : w494149) (hb : w371885) (hc : w888116) (w233372 : w525363) (w340827 : w390086) (w588720 : w302640) : w442963 := by
  intro Λ X _ _ Φ hΦ
  classical
  obtain ⟨ρ₀, w150613, w541520⟩ := hΦ
  let w397178 : Λ → ℝ≥0 := fun i => ρ₀ (Sum.inl i)
  let w243586 : X → ℝ≥0 := fun i => ρ₀ (Sum.inr i)
  have w586594 : w045484 w397178 := fun i => w150613 _
  have w864629 : w045484 w243586 := fun i => w150613 _
  have w998417 : ρ₀ = Sum.elim w397178 w243586 := by
    funext x
    cases x <;> rfl
  set a : (X →₀ ℕ) → MvPowerSeries Λ ℂ := slice Φ with w112074
  have w278159 : ∀ β, a β ∈ w636764 Λ := by
    intro β
    refine w631096 w586594 (w690101 (w925656 w864629 β) ?_ w541520)
    rw [w998417, w233372 Λ X w397178 w243586 Φ]
    exact ENNReal.le_tsum (f := fun β => w982518 w397178 (a β) * wt w243586 β) β
  let a' : (X →₀ ℕ) → w729691 ha hb hc Λ := fun β => ⟨a β, (w070411 ha hb hc).2 (w278159 β)⟩
  let w961230 : (X →₀ ℕ) → Ideal (w729691 ha hb hc Λ) := fun β => Ideal.span (a' '' {γ | γ < β})
  let w597623 : Set (X →₀ ℕ) := {β | a' β ∉ w961230 β}
  have w052411 : w597623.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding w597623 hinf
    obtain ⟨gg, hgg⟩ := Set.PartiallyWellOrderedOn.exists_monotone_subseq
      (Set.isPWO_of_wellQuasiOrderedLE w597623) (f := fun n => (e n : X →₀ ℕ)) (fun n => (e n).2)
    let β : ℕ → X →₀ ℕ := fun n => (e (gg n) : X →₀ ℕ)
    have w779935 : Function.Injective β := fun m n h =>
      gg.injective (e.injective (Subtype.ext h))
    have w885866 : ∀ m n, m < n → β m < β n := fun m n hmn =>
      lt_of_le_of_ne (hgg m n hmn.le) (fun h => hmn.ne (w779935 h))
    obtain ⟨F, w875129, w752645⟩ := w588720 Λ (Set.range fun n => a (β n))
      (by rintro _ ⟨n, rfl⟩; exact w278159 _)
    have hFn : ∀ x ∈ F, ∃ n, a (β n) = x := fun x hx => w875129 hx
    choose! w824006 w484146 using hFn
    set N := F.sup w824006 with hN
    have w924582 : a' (β (N + 1)) ∈ w961230 (β (N + 1)) := by
      obtain ⟨h, w025590, hsum⟩ := w752645 (a (β (N + 1))) ⟨N + 1, rfl⟩
      have hrw : a' (β (N + 1)) = ∑ x : F, (⟨h x, (w070411 ha hb hc).2 (w025590 x)⟩ :
          w729691 ha hb hc Λ) * a' (β (w824006 x)) := by
        apply Subtype.ext
        show a (β (N + 1)) = ((∑ x : F, (⟨h x, (w070411 ha hb hc).2 (w025590 x)⟩ :
          w729691 ha hb hc Λ) * a' (β (w824006 x)) : w729691 ha hb hc Λ) : MvPowerSeries Λ ℂ)
        push_cast
        refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
        show h x * (x : MvPowerSeries Λ ℂ) = h x * a (β (w824006 x))
        rw [w484146 x x.2]
      rw [hrw]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨β (w824006 x), w885866 _ _ (Nat.lt_succ_of_le (Finset.le_sup x.2)), rfl⟩)
    exact (e (gg (N + 1))).2 w924582
  set A : Finset (X →₀ ℕ) := w052411.toFinset with w880115
  have w207513 : ∀ β, β ∈ A ↔ a' β ∉ w961230 β := fun β => w052411.mem_toFinset
  have w346887 : ∀ β ∈ A, a β ≠ 0 := by
    intro β hβ h0
    apply (w207513 β).1 hβ
    have : a' β = 0 := Subtype.ext h0
    rw [this]
    exact (w961230 β).zero_mem
  have hgen : ∀ β, a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β}) := by
    intro β
    refine WellFoundedLT.induction
      (motive := fun β => a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β})) β ?_
    intro β ih
    by_cases hβ : β ∈ A
    · exact Ideal.subset_span ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · have h1 : a' β ∈ w961230 β := not_not.1 ((w207513 β).not.1 hβ)
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨γ, hγ, rfl⟩
      exact Ideal.span_mono (Set.image_mono (f := a') fun δ (hδ : δ ∈ A ∧ δ ≤ γ) =>
        (⟨hδ.1, hδ.2.trans hγ.le⟩ : δ ∈ A ∧ δ ≤ β)) (ih γ hγ)
  obtain ⟨ε, hε, w638862⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, ε ≤ w397178 i := by
    by_cases hΛ : Nonempty Λ
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty w397178,
        (Finset.lt_inf'_iff _).2 fun i _ => w586594 i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hΛ ⟨i⟩).elim⟩
  obtain ⟨w405805, w935143, w814015, C, hC⟩ := w340827 Λ (↥A.powerset) (fun T => ↥(T.1))
    (fun T j => a j.1) (fun T j => w278159 _) ε hε
  have hle : ∀ x, Sum.elim w405805 w243586 x ≤ ρ₀ x := by
    intro x
    cases x with
    | inl i => exact (w814015 i).le.trans (w638862 i)
    | inr i => exact le_rfl
  have w873088 : ∑' β, w982518 w405805 (a β) * wt w243586 β < ⊤ := by
    rw [← w233372 Λ X w405805 w243586 Φ]
    exact lt_of_le_of_lt (hc _ _ _ hle Φ) w541520
  have w239411 : ∀ β, w982518 w405805 (a β) < ⊤ := fun β =>
    w690101 (w925656 w864629 β)
      (ENNReal.le_tsum (f := fun β => w982518 w405805 (a β) * wt w243586 β) β) w873088
  have hrep : ∀ β, ∃ h : ↥(A.filter (· ≤ β)) → MvPowerSeries Λ ℂ,
      a β = ∑ j, h j * a j.1 ∧ ∀ j, w982518 w405805 (h j) ≤ (C : ℝ≥0∞) * w982518 w405805 (a β) := by
    intro β
    have hT : A.filter (· ≤ β) ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    refine hC ⟨A.filter (· ≤ β), hT⟩ (a β) (w239411 β) ?_
    have w181343 : a' '' {γ | γ ∈ A ∧ γ ≤ β} =
        Set.range (fun j : ↥(A.filter (· ≤ β)) => a' j.1) := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, Finset.mem_filter.2 hγ⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, Finset.mem_filter.1 j.2, rfl⟩
    have hg := hgen β
    rw [w181343, Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨cc, hcc⟩ := hg
    refine ⟨fun j => (cc j : MvPowerSeries Λ ℂ), fun j => (cc j).2, ?_⟩
    have := congrArg Subtype.val hcc
    push_cast at this
    exact this.symm
  choose hr w606824 w380921 using hrep
  let H : (X →₀ ℕ) → (X →₀ ℕ) → MvPowerSeries Λ ℂ := fun β γ =>
    if β ∈ A then (if γ = β then 1 else 0) else
      (if hγ : γ ∈ A ∧ γ ≤ β then hr β ⟨γ, Finset.mem_filter.2 hγ⟩ else 0)
  have H1 : ∀ β, a β = ∑ γ ∈ A, H β γ * a γ := by
    intro β
    by_cases hβ : β ∈ A
    · simp only [H, if_pos hβ]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγ
        simp [hγ]
      · intro h
        exact absurd hβ h
    · simp only [H, if_neg hβ]
      rw [w606824 β, ← Finset.sum_filter_of_ne (p := fun γ => γ ≤ β)]
      · rw [← Finset.sum_coe_sort (A.filter (fun γ => γ ≤ β))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (Finset.mem_filter.1 j.2)]
      · intro γ _ w713276
        by_contra hle
        apply w713276
        rw [dif_neg (fun h => hle h.2), zero_mul]
  have H2 : ∀ β γ, H β γ ≠ 0 → γ ≤ β := by
    intro β γ h
    simp only [H] at h
    split_ifs at h with h1 h2 h3
    · exact le_of_eq h2
    · exact absurd rfl h
    · exact h3.2
    · exact absurd rfl h
  have hw1 : w982518 w405805 (1 : MvPowerSeries Λ ℂ) = 1 := (ha Λ w405805 0 0 0).2.2
  have w478572 : ∀ γ η, w982518 w405805 (H (η + γ) γ) ≤
      (if η = 0 then 1 else 0) + (C : ℝ≥0∞) * w982518 w405805 (a (η + γ)) := by
    intro γ η
    by_cases hβ : η + γ ∈ A
    · simp only [H, if_pos hβ]
      by_cases hγ : γ = η + γ
      · have hη : η = 0 := add_right_cancel (hγ.symm.trans (zero_add γ).symm)
        rw [if_pos hγ, if_pos hη, hw1]
        exact le_self_add
      · rw [if_neg hγ, w211692.B.w113202]
        exact zero_le
    · simp only [H, if_neg hβ]
      by_cases h : γ ∈ A ∧ γ ≤ η + γ
      · rw [dif_pos h]
        exact le_add_left (w380921 _ _)
      · rw [dif_neg h, w211692.B.w113202]
        exact zero_le
  let U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ := fun γ e =>
    MvPowerSeries.coeff (w986635 e).1 (H ((w986635 e).2 + γ) γ)
  have hUs : ∀ γ η, slice (U γ) η = H (η + γ) γ := by
    intro γ η
    ext δ
    rw [w673128]
    show MvPowerSeries.coeff (w986635 (w380442 δ η)).1 (H ((w986635 (w380442 δ η)).2 + γ) γ) = _
    rw [w763806]
  have hpos : w045484 (Sum.elim w405805 w243586) := by
    intro x
    cases x with
    | inl i => exact w935143 i
    | inr i => exact w864629 i
  have w683070 : ∀ γ, U γ ∈ w636764 (Λ ⊕ X) := by
    intro γ
    refine w631096 hpos ?_
    rw [w233372 Λ X w405805 w243586 (U γ)]
    simp_rw [hUs]
    have hwt : ∀ η, wt w243586 η = wt w243586 (η + γ) * (wt w243586 γ)⁻¹ := by
      intro η
      rw [w868425, mul_assoc, ENNReal.mul_inv_cancel (w925656 w864629 γ) (w795782 _ _),
        mul_one]
    calc ∑' η, w982518 w405805 (H (η + γ) γ) * wt w243586 η
        ≤ ∑' η, ((if η = 0 then 1 else 0) + (C : ℝ≥0∞) * w982518 w405805 (a (η + γ))) * wt w243586 η :=
          ENNReal.tsum_le_tsum fun η => mul_le_mul_of_nonneg_right (w478572 γ η) zero_le
      _ = ∑' η, (if η = 0 then 1 else 0) * wt w243586 η + (C : ℝ≥0∞) *
            ((∑' η, w982518 w405805 (a (η + γ)) * wt w243586 (η + γ)) * (wt w243586 γ)⁻¹) := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun η => ?_
          rw [hwt η]
          ring
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ?_ ?_)⟩
          · rw [tsum_eq_single 0 (fun η hη => by simp [hη])]
            simp [w705579]
          · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective γ)
              (fun β => w982518 w405805 (a β) * wt w243586 β)) w873088
          · exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (w925656 w864629 γ))
  refine ⟨A, U, fun β hβ => w346887 β hβ, fun β hβ => ⟨w683070 β, ?_⟩, ?_⟩
  · rw [hUs, zero_add]
    simp [H, hβ]
  · apply w710308
    intro β
    rw [w837815]
    simp_rw [w592237, hUs]
    change a β = _
    rw [H1 β]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · rw [tsub_add_cancel_of_le h, mul_comm]
    · have : H β γ = 0 := by
        by_contra w713276
        exact h (H2 β γ w713276)
      rw [this, zero_mul]

end w442963

theorem w404240 (ha : w494149) (hb : w371885) (hc : w888116) (w233372 : w525363) (h4 : w529457) : w442963 :=
  w285532 ha hb hc w233372 (w593830 ha hb hc h4) (w288879 ha hb hc h4)

end

end w211692.B.w802600
