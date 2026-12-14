module

public import P.M86498
public import P.M43126

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w631581
open w903466 v767560 v287062 w778370
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

def v791119 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem w629964 {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : w668408 n (v791119 p t) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine .v350086 (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold v791119
  split_ifs <;> constructor <;> linarith

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : v287062 a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, w668408 n φ → v874542 (J.I φ) X
  w368210 : (J.I fun _ => 1).w775541
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (v791119 p t))
  upper : ∀ t, lo ≤ t → Le (J.I (v791119 p t)) ((p * t).toNNReal • X)

theorem v949032.w399659 [IsAlgClosed K] (hM : M.v296260 = 1) {X P₀ : v287062 a} {lo : ℝ} {D : Set ℝ}
    (R₀ : v949032 X P₀ lo D) (hD : Dense D) (hP : P₀.w775541) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.w750599 hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => w087324 (R.E t) (R.E t), fun s t h => R.w652589 trivial trivial h, hR⟩
  have hG : ∀ t, G t = w087324 (R.E t) (R.E t) := fun _ => rfl
  have htop : ∀ t, p * lo ≤ t → G t = w087324 P₀ P₀ := fun t h => w885603 (R.top t trivial h) (R.top t trivial h)
  have hb : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht : Tendsto G atTop (𝓝 (w087324 P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p * lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁ : ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂ : ∀ᵐ x ∂G.measure, x ∉ Ioi (p * lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, w513829, w380577⟩ := w474459 (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.w775305 s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (w400360 _)]
  have a₁ : w668408 G.measure fun _ => 1 := .const zero_le_one
  have aI : ∀ t, w668408 G.measure ((Iic t).indicator 1) := fun t => a₁.v371112 measurableSet_Iic
  have h₁ : Eqv (J.I fun _ => 1) P₀ := by
    refine w104452 (J.v048702 (aI (p * lo)) a₁ ?_) (w104452 (w513829 _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : ∀ t, Eqv (R.Q t) (J.I (v791119 p t)) := fun t => by
    have h₂ := J.w918263 a₁ ((aI t).smul ((p : ℝ≥0) - 1)) (w629964 (p := p) t) (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [v791119, hx, NNReal.coe_sub hp])
    have h₃ := J.w315389 ((p : ℝ≥0) - 1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact v107752 (R.sum t trivial) (w059087 h₂ h₁ (w104452 h₃ (w315389 (w513829 t) _)) (w759140 _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => w380577 X (fun t => R.base t trivial) _ hφ
           w368210 := hP.congr hM (w136838 h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (w759140 _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (w759140 _) }⟩

end w357961.w080701.w631581
