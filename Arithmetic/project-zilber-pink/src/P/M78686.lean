module
public import P.M29985
public import P.M45975
public import P.M89851
public import P.M98009
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w827800
open w357961 w357961.w080701 w903466 w714229

variable {p : ℕ} [Fact p.Prime]

def w781875 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}.indicator f

def w070817 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ.indicator f

theorem w680297 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    MeasurableSet {μ : ℝ | 2 * μ ≤ k * (f μ : ℝ)} :=
  measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.coe_nnreal_real)

theorem w703964 (k : ℕ) {f : ℝ → ℝ≥0} (hf : w485894 p f) : w485894 p (w781875 k f) :=
  hf.v371112 (w680297 k hf.1)

theorem w979822 (k : ℕ) {f : ℝ → ℝ≥0} (hf : w485894 p f) : w485894 p (w070817 k f) :=
  hf.v371112 (w680297 k hf.1).compl

theorem w222002 (k : ℕ) (f : ℝ → ℝ≥0) : w781875 k f + w070817 k f = f := by
  funext μ
  simp only [Pi.add_apply, w781875, w070817]
  exact Set.indicator_self_add_compl_apply _ _ _

theorem w793025 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : w781875 k f μ * w070817 k f μ = 0 := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [w781875, w070817, h]

theorem w156544 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    w734125 k f μ = w734125 k (w781875 k f) μ + w734125 k (w070817 k f) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [w781875, w070817, h, w734125]

theorem w041686 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f - w734125 k f) μ = (w781875 k f - w734125 k (w781875 k f)) μ + (w070817 k f - w734125 k (w070817 k f)) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [w781875, w070817, h, w734125]


theorem w464877 {M : w322504.{0} (w702044 p)} (B : w052702 p M) {g : ℝ → ℝ} {C : ℝ} (h0 : ∀ μ, 0 ≤ g μ)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ C) : ∫ μ, g μ ∂B.m ≤ C * B.m.real Set.univ := by
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (integrable_const C)
    ((w499718 (w052702.w122488 B)).mono fun μ hμ => h μ hμ)
  simpa [integral_const, mul_comm] using hle

theorem w199717 {X' : Type*} [MetricSpace X'] [Zero X'] {x : X'} {X L : ℝ} (hX : 0 ≤ X)
    (h : dist x 0 ^ 2 ≤ X ^ 2 * L) : dist x 0 ≤ X * √L := by
  calc dist x 0 = √(dist x 0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(X ^ 2 * L) := Real.sqrt_le_sqrt h
    _ = X * √L := by rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX]

section w052702
variable {M : w322504.{0} (w702044 p)} (B : w052702 p M)

theorem w595925 : w990774 p (e p 0) (e p 1) = w924615 := by
  funext v
  cases v <;> rfl

theorem w049832 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  have h := w985597 (p := p) (s := ((0 : ZMod p) : OnePoint (ZMod p))) (t := OnePoint.infty)
    (OnePoint.coe_ne_infty 0)
  simpa [w924615] using h

theorem w533823 (N : Finset (OnePoint (ZMod p))) (hk : N.card ≠ 0) (s : ZMod p) {f : ℝ → ℝ≥0}
    (hf : w485894 p f) (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) :
    v812354 p N (v957874 B (w781875 N.card f)) s = (N.card : ℝ≥0) • (v957874 B (w734125 N.card (w781875 N.card f)) s ⊞₂
      v957874 B (w781875 N.card f - w734125 N.card (w781875 N.card f)) OnePoint.infty) := by
  set k := N.card with w082246
  have w532320 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have w306636 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hd := w049832 (p := p)
  have h1 := w703964 k hf
  have he1 := w266941 k h1
  have hr1 := w295321 k h1
  have w500537 : ∀ μ ∈ Set.Ico (1 : ℝ) p, w781875 k f μ = 0 ∨
      2 * μ ≤ k * (w781875 k f μ : ℝ) ∧ (w781875 k f μ : ℝ) ≤ μ := by
    intro μ hμ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · right
      have hb : w781875 k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
      rw [hb]
      exact ⟨h, hfμ μ hμ⟩
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  have hc := w052702.w224904 B hd h1 N w500537 (s := (s : OnePoint (ZMod p)))
    (t := OnePoint.infty) (OnePoint.coe_ne_infty s)
  rw [w595925] at hc
  refine hc.trans ?_
  rw [w658576, ← w052702.w306921 B he1 _ (w888454 _), ← w052702.w306921 B hr1 _ (w888454 _)]
  have w619423 : ∀ μ, 0 < μ → 2 * μ ≤ k * (f μ : ℝ) →
      w781875 k f μ = f μ ∧ (w734125 k (w781875 k f) μ : ℝ) = f μ - μ / k ∧ (μ : ℝ) ≤ k * (f μ : ℝ) := by
    intro μ hμ h
    have hb : w781875 k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
    refine ⟨hb, ?_, by linarith⟩
    have h2 : μ / k ≤ (f μ : ℝ) / 2 := by
      rw [div_le_div_iff₀ w306636 two_pos]
      linarith
    have hle : Real.toNNReal μ / k ≤ f μ := by
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ hμ.le]
      linarith [(f μ).2]
    simp only [w734125, hb]
    rw [NNReal.coe_max, NNReal.coe_sub hle]
    push_cast [Real.coe_toNNReal _ hμ.le]
    exact max_eq_left (by linarith)
  have w740289 : ∀ μ, ¬ 2 * μ ≤ k * (f μ : ℝ) → w781875 k f μ = 0 :=
    fun μ h => Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  congr 1
  · refine w477003 B (h1.smul _ |>.v121055 measurable_real_toNNReal) (he1.smul _) (w888454 _) fun μ hμ => ?_
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := w619423 μ hμ0 h
      apply NNReal.eq
      have hle : Real.toNNReal μ ≤ (k : ℝ≥0) * w781875 k f μ := by
        rw [← NNReal.coe_le_coe, hb]
        push_cast [Real.coe_toNNReal _ hμ0.le]
        exact hl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [NNReal.coe_sub hle]
      push_cast [Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
    · have hb := w740289 μ h
      simp [hb, w734125]
  · refine w477003 B ((w485894.v011996).v371112 ?_) (hr1.smul _) (w888454 _) fun μ hμ => ?_
    · exact (h1.1 (measurableSet_singleton 0)).compl
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := w619423 μ hμ0 h
      have w029106 : w781875 k f μ ≠ 0 := by
        rw [hb]
        intro h0
        rw [h0] at h
        simp at h
        linarith
      apply NNReal.eq
      have hle : w734125 k (w781875 k f) μ ≤ w781875 k f μ := w858781 k _ μ
      rw [Set.indicator_of_mem (show μ ∈ {μ | w781875 k f μ ≠ 0} from w029106)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast [NNReal.coe_sub hle, Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
      ring
    · have hb := w740289 μ h
      simp [hb, w734125]

theorem w751519 (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : w485894 p f) {hi : ℝ} (hhi : 0 ≤ hi)
    (w501775 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (v812354 p N (v957874 B (w070817 N.card f)) s) ((N.card : ℝ≥0) • (v957874 B (w734125 N.card (w070817 N.card f)) s ⊞₂
      v957874 B (w070817 N.card f - w734125 N.card (w070817 N.card f)) OnePoint.infty)) ≤
      2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with w082246
  have w532320 : k ≠ 0 := by omega
  have w306636 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero w532320)
  have h2 : w485894 p (w070817 k f) := w979822 k hf
  set f₂ := w070817 k f with w102232
  have w318535 := w117456 N (s : OnePoint (ZMod p)) h2
  set σ := v680926 N (s : OnePoint (ZMod p)) f₂
  set a := hom (v929462 N) f₂ with w692773
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => hom (w938749 N (s : OnePoint (ZMod p)) t) f₂ with w860044
  set h₂ : ℝ → ℝ≥0 := (1 / 2 : ℝ≥0) • f₂ with w692208
  have hh₂ : w485894 p h₂ := h2.smul _
  set g₂ : ℝ → ℝ≥0 := (k : ℝ≥0) • h₂ with w165619
  have hg₂ : w485894 p g₂ := hh₂.smul _
  set D : ℝ → ℝ≥0 := fun μ => w964486 N (f₂ μ / Real.toNNReal μ) with w134855
  set X : ℝ := hi * k / p with w836095
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hX : 0 ≤ X := by positivity
  have w713276 : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have w387345 : ∀ μ, f₂ μ = 0 ∨ (f₂ μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
    intro μ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) (by simpa using h) f
    · right
      exact ⟨Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) h f, by linarith [not_le.1 h]⟩
  have w348618 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases hz : f₂ μ = 0
    · simp [w134855, hz, w497277, hX]
    obtain ⟨hfe, hlt⟩ := (w387345 μ).resolve_left hz
    have w410829 : μ ≤ hi := by
      by_contra hc
      exact hz (hfe.trans (w501775 μ hμ (lt_of_not_ge hc)))
    have w071177 : (N.card : ℝ) * ((f₂ μ / Real.toNNReal μ : ℝ≥0) : ℝ) ≤ 2 := by
      rw [w190138 hμ0.le, hfe, ← mul_div_assoc, div_le_iff₀ hμ0]
      linarith
    have hD := w883580.v589840.w604435 N hk w071177
    calc μ * (D μ : ℝ) ≤ hi * ((N.card : ℝ) / p) :=
          mul_le_mul w410829 hD (D μ).2 hhi
      _ = X := by rw [w836095]; ring
  have w830977 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 0 ≤ μ * (D μ : ℝ) := fun μ hμ =>
    mul_nonneg (zero_le_one.trans hμ.1) (D μ).2
  have hale : ∀ μ, a μ ≤ g₂ μ := by
    intro μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [w692773, hom, Real.toNNReal_of_nonpos hμ]
    rw [← NNReal.coe_le_coe, w692773, w296501 hμ.le, w236361, w190138 hμ.le]
    simp only [w165619, w692208, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hD0 : (0 : ℝ) ≤ w964486 N (f₂ μ / Real.toNNReal μ) := (w964486 N _).2
    have : μ * (((k : ℝ) * (f₂ μ / μ) - w964486 N (f₂ μ / Real.toNNReal μ)) / 2) =
        (k * f₂ μ - μ * w964486 N (f₂ μ / Real.toNNReal μ)) / 2 := by field_simp
    rw [this]
    nlinarith [hμ]
  set c : ℝ → ℝ≥0 := g₂ - a with w839225
  have hc : w485894 p c := hg₂.v121055 w318535.base.1
  have hac : a + c = g₂ := funext fun μ => add_tsub_cancel_of_le (hale μ)
  have w621615 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (c μ : ℝ) = μ * D μ / 2 := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    simp only [w839225, Pi.sub_apply]
    rw [NNReal.coe_sub (hale μ), w692773, w296501 hμ0.le, w236361, w190138 hμ0.le]
    simp only [w165619, w692208, w134855, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have w505184 : w077896 σ a (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨w318535.base, fun _ => w485894.const 0, fun t μ h => (h rfl).elim⟩
  have w398553 : w077896 σ (0 : ℝ → ℝ≥0) b := ⟨w485894.const 0, w318535.w938749, w318535.supp⟩
  have w370639 : w077896 σ c (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hc, fun _ => w485894.const 0, fun t μ h => (h rfl).elim⟩
  have w687633 : field B a b = field B a 0 ⊞₂ field B 0 b := by
    have h := w077896.w861004 B w505184 w398553
    simpa using h
  have w988952 : field B g₂ 0 = field B a 0 ⊞₂ field B c 0 := by
    have h := w077896.w861004 B w505184 w370639
    rwa [hac, add_zero] at h
  have hV : field B g₂ 0 = V B g₂ := by
    unfold field
    have hz : (w381257 Finset.univ fun t => v957874 B ((0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t) t) = 0 :=
      w352282.w131576 fun t _ => w505569 B (w485894.const 0) (w888454 t) (fun _ _ => rfl)
    rw [hz, w360789]
  have hT : (k : ℝ≥0) • (v957874 B (w734125 k f₂) s ⊞₂ v957874 B (f₂ - w734125 k f₂) OnePoint.infty) = V B g₂ := by
    have w107972 : ∀ μ, w734125 k f₂ μ = h₂ μ ∧ (f₂ - w734125 k f₂) μ = h₂ μ := by
      intro μ
      rcases w387345 μ with h0 | ⟨hfe, hlt⟩
      · simp [w734125, h0, w692208]
      have hμ0 : 0 ≤ μ := by
        by_contra hn
        push_neg at hn
        nlinarith [mul_nonneg w306636.le (f μ).2]
      have hle : f₂ μ - Real.toNNReal μ / k ≤ f₂ μ / 2 := by
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hμ0]
        rw [hfe]
        have : (f μ : ℝ) / 2 ≤ μ / k := by
          rw [div_le_div_iff₀ two_pos w306636]
          linarith
        linarith
      have he : w734125 k f₂ μ = f₂ μ / 2 := by
        simp only [w734125]
        exact max_eq_right hle
      refine ⟨by rw [he]; simp [w692208, div_eq_inv_mul], ?_⟩
      rw [Pi.sub_apply, he]
      apply NNReal.eq
      rw [NNReal.coe_sub (half_le_self (f₂ μ).2)]
      simp [w692208]
      ring
    have e1 : v957874 B (w734125 k f₂) s = v957874 B h₂ s :=
      w477003 B (w266941 k h2) hh₂ (w888454 _) fun μ _ => (w107972 μ).1
    have e2 : v957874 B (f₂ - w734125 k f₂) OnePoint.infty = v957874 B h₂ OnePoint.infty :=
      w477003 B (w295321 k h2) hh₂ (w888454 _) fun μ _ => (w107972 μ).2
    rw [e1, e2, w658576, ← w052702.w306921 B hh₂ _ (w888454 _),
      ← w052702.w306921 B hh₂ _ (w888454 _)]
    exact ((w893107 B hg₂ w713276).1).symm
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hn1 : dist (field B 0 b) 0 ≤ X * √(Real.log p) := by
    apply w199717 hX
    have hsq := w077896.w425445 B w398553
    unfold w225675 at hsq
    rw [hsq, ← hm]
    refine w464877 B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [v569417]
      positivity
    · classical
      have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
      have hsum : v569417 ((0 : ℝ → ℝ≥0) μ) (fun t => b t μ) = (μ * D μ) ^ 2 := by
        have ht : ∀ t, ((b t μ : ℝ≥0) : ℝ) * b t μ =
            if v054334 N (f₂ μ / Real.toNNReal μ) (s : OnePoint (ZMod p)) = t then (μ * D μ) ^ 2 else 0 := by
          intro t
          simp only [w860044, hom, w938749, w134855]
          split_ifs <;> push_cast [Real.coe_toNNReal _ hμ0.le] <;> ring
        simp only [v569417, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hsum]
      exact pow_le_pow_left₀ (w830977 μ hμ) (w348618 μ hμ) 2
  have hn2 : dist (field B c 0) 0 ≤ X * √(Real.log p) := by
    apply w199717 hX
    have hsq := w077896.w425445 B w370639
    unfold w225675 at hsq
    rw [hsq, ← hm]
    refine w464877 B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [v569417]
      positivity
    · have hden : v569417 (c μ) (fun t => (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t μ) = 2 * (c μ : ℝ) ^ 2 := by
        simp [v569417, sq]
      rw [hden, w621615 μ hμ]
      have h1 := w830977 μ hμ
      have h2' := w348618 μ hμ
      nlinarith
  rw [w704595 B N _ h2, hT]
  show dist (field B a b) (V B g₂) ≤ _
  rw [w687633, ← hV, w988952]
  calc dist (field B a 0 ⊞₂ field B 0 b) (field B a 0 ⊞₂ field B c 0)
      ≤ dist (field B a 0) (field B a 0) + dist (field B 0 b) (field B c 0) := w933315 _ _ _ _
    _ = dist (field B 0 b) (field B c 0) := by rw [dist_self, zero_add]
    _ ≤ dist (field B 0 b) 0 + dist (field B c 0) 0 := dist_triangle_right _ _ 0
    _ ≤ X * √(Real.log p) + X * √(Real.log p) := add_le_add hn1 hn2
    _ = 2 * N.card * hi * √(Real.log p) / p := by rw [w836095]; ring

theorem w311981 (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : w485894 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (w501775 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (v812354 p N (v957874 B f) s) ((N.card : ℝ≥0) • (v957874 B (w734125 N.card f) s ⊞₂
      v957874 B (f - w734125 N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with w082246
  have hd := w049832 (p := p)
  have h1 := w703964 k hf
  have h2 := w979822 k hf
  have hsplit : v812354 p N (v957874 B f) s = v812354 p N (v957874 B (w781875 k f)) s ⊞₂ v812354 p N (v957874 B (w070817 k f)) s := by
    have h := w052702.w544407 B hd h1 h2 (w793025 k f) N s
    rw [w222002, w595925] at h
    exact h
  have he1 := w266941 k h1
  have w441559 := w266941 k h2
  have hr1 := w295321 k h1
  have w367731 := w295321 k h2
  have w713276 : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have htarget : v957874 B (w734125 k f) s ⊞₂ v957874 B (f - w734125 k f) OnePoint.infty =
      (v957874 B (w734125 k (w781875 k f)) s ⊞₂ v957874 B (w781875 k f - w734125 k (w781875 k f)) OnePoint.infty) ⊞₂
        (v957874 B (w734125 k (w070817 k f)) s ⊞₂ v957874 B (w070817 k f - w734125 k (w070817 k f)) OnePoint.infty) := by
    rw [w858780 B he1 hr1 w441559 w367731 w713276]
    congr 1
    · exact w477003 B (w266941 k hf) (he1.add w441559) (w888454 _)
        fun μ _ => w156544 k f μ
    · exact w477003 B (w295321 k hf) (hr1.add w367731) (w888454 _)
        fun μ _ => w041686 k f μ
  rw [hsplit, htarget, w658576, w533823 B N (by omega) s hf hfμ]
  calc _ ≤ dist ((k : ℝ≥0) • (v957874 B (w734125 k (w781875 k f)) s ⊞₂
          v957874 B (w781875 k f - w734125 k (w781875 k f)) OnePoint.infty))
        ((k : ℝ≥0) • (v957874 B (w734125 k (w781875 k f)) s ⊞₂
          v957874 B (w781875 k f - w734125 k (w781875 k f)) OnePoint.infty)) +
        dist (v812354 p N (v957874 B (w070817 k f)) s) ((k : ℝ≥0) • (v957874 B (w734125 k (w070817 k f)) s ⊞₂
          v957874 B (w070817 k f - w734125 k (w070817 k f)) OnePoint.infty)) := w933315 _ _ _ _
    _ ≤ _ := by
      rw [dist_self, zero_add]
      exact w751519 B N hk s hm hf hhi w501775

end w052702

end w883580.w827800
