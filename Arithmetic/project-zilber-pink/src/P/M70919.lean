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
theorem w629964 {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : w668408 n (v791119 p t) :=
  w668408.v350086 (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold v791119; split_ifs <;> simp [(Fact.out : p.Prime).one_le])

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
  have h0 : Tendsto G atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = w087324 P₀ P₀ := fun t h =>
    w885603 (R.top t trivial h) (R.top t trivial h)
  have h1 : Tendsto G atTop (𝓝 (w087324 P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h => (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  obtain ⟨J, w513829, hW⟩ := w474459 (n := G.measure) R.E
    (fun s t => R.compat s trivial t trivial)
    (fun s t h => R.mono s trivial t trivial h) fun s t h => by
      rw [R.w775305 s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero]
      exact (ENNReal.toReal_ofReal (w400360 _)).symm
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h =>
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]; simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := ae_iff.2 <| measure_mono_null
    (fun x hx => by by_contra h; simp at h; exact hx ⟨h.1, h.2⟩) (measure_union_null hlo hhi)
  have hA : w668408 G.measure fun _ => (1 : ℝ) := w668408.const zero_le_one
  have hI : ∀ t, w668408 G.measure ((Iic t).indicator 1) := fun t => hA.v371112 measurableSet_Iic
  have h1P : Eqv (J.I fun _ => 1) P₀ := w104452 (J.v048702 (hI (p * lo)) hA
    (hs.mono fun x hx => by simp [hx.2]))
    (w104452 (w513829 (p * lo)) (R.top _ trivial le_rfl))
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  have hQ : ∀ t, Eqv (J.I (v791119 p t)) (R.Q t) := fun t => by
    have hs := J.w918263 hA ((hI t).smul ((p : ℝ≥0) - 1)) (w629964 (p := p) t)
      (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [v791119, hx, hc])
    exact v107752 (w059087 hs h1P (w104452 (J.w315389 _ (hI t) ((hI t).smul _)
      (.of_forall fun _ => rfl)) (w315389 (w513829 t) _)) (w759140 _)) (R.sum t trivial)
  have w379382 : ∀ {A B C : v287062 a}, Le A B → Eqv B C → Le A C := fun ⟨D, h⟩ e =>
    ⟨D, w059087 h (w759140 _) (w759140 _) e⟩
  have w946228 : ∀ {A B C : v287062 a}, Le B A → Eqv B C → Le C A := fun ⟨D, h⟩ e =>
    ⟨D, w059087 h e (w759140 _) (w759140 _)⟩
  exact ⟨{ n := G.measure, supp := hs, J := J
           base := fun hφ => hW X (fun t => R.base t trivial) _ hφ
           w368210 := hP.congr hM (w136838 h1P)
           lower := fun t ht => w379382 (by simpa only [min_eq_left ht] using R.lower t trivial)
             (w136838 (hQ t))
           upper := fun t ht => w946228 (R.upper t trivial ht) (w136838 (hQ t)) }⟩

end w357961.w080701.w631581
