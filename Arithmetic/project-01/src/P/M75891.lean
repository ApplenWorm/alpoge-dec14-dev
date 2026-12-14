module
public import P.M74317
public import P.M59310

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual.w897831

open NumberField IsDedekindDomain w681870
open scoped NNReal

namespace w644333

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
  {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {u : Valuation L ℝ≥0}

def w300071 (O : Subalgebra (𝓞 L) K) (y : K) (c : L) : Prop :=
  c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O

theorem w039455 (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (hu : ∀ c, u c ≤ 1 ↔ w.valuation L c ≤ 1) {c c' : L} (hc' : c' ≠ 0)
    (h : algebraMap L K c / algebraMap L K c' ∈ O) : u c ≤ u c' := by
  rw [← map_div₀, hw, ← hu, map_div₀] at h
  have h0 : u c' ≠ 0 := (Valuation.ne_zero_iff u).mpr hc'
  exact (div_le_one₀ (pos_iff_ne_zero.mpr h0)).mp h

theorem w902257 (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (hu : ∀ c, u c ≤ 1 ↔ w.valuation L c ≤ 1) {c c' : L} (hc' : c' ≠ 0)
    (h : u c ≤ u c') : algebraMap L K c / algebraMap L K c' ∈ O := by
  have h0 : u c' ≠ 0 := (Valuation.ne_zero_iff u).mpr hc'
  rw [← map_div₀, hw, ← hu, map_div₀]
  exact (div_le_one₀ (pos_iff_ne_zero.mpr h0)).mpr h

theorem w929461 (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (hu : ∀ c, u c ≤ 1 ↔ w.valuation L c ≤ 1) {y : K} (hy : y ≠ 0) {c c' : L} (hc : w300071 O y c)
    (hc' : c' ≠ 0) (h : y / algebraMap L K c' ∈ O) : u c ≤ u c' := by
  refine w039455 hw hu hc' ?_
  have e : algebraMap L K c / algebraMap L K c' = algebraMap L K c / y * (y / algebraMap L K c') := by
    field_simp
  rw [e]
  exact mul_mem hc.2.2 h

theorem w964394 (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (hu : ∀ c, u c ≤ 1 ↔ w.valuation L c ≤ 1) {y : K} (hy : y ≠ 0) {c c' : L} (hc : w300071 O y c)
    (hc' : w300071 O y c') : u c = u c' :=
  le_antisymm (w929461 hw hu hy hc hc'.1 hc'.2.1) (w929461 hw hu hy hc' hc.1 hc.2.1)

theorem w554329 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {c c' : L} (hc : w300071 O x c)
    (hc' : w300071 O y c') : w300071 O (x * y) (c * c') := by
  refine ⟨mul_ne_zero hc.1 hc'.1, ?_, ?_⟩
  · have e : x * y / algebraMap L K (c * c') = x / algebraMap L K c * (y / algebraMap L K c') := by
      rw [map_mul, mul_div_mul_comm]
    exact e ▸ mul_mem hc.2.1 hc'.2.1
  · have e : algebraMap L K (c * c') / (x * y) = algebraMap L K c / x * (algebraMap L K c' / y) := by
      rw [map_mul, mul_div_mul_comm]
    exact e ▸ mul_mem hc.2.2 hc'.2.2

theorem w926917 (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (hu : ∀ c, u c ≤ 1 ↔ w.valuation L c ≤ 1) {x y : K} (hs : x + y ≠ 0)
    {c c' d : L} (hc : w300071 O x c) (hc' : w300071 O y c') (hd : w300071 O (x + y) d)
    (h : u c ≤ u c') : u d ≤ u c' := by
  refine w929461 hw hu hs hd hc'.1 ?_
  have hcc := w902257 hw hu hc'.1 h
  have e : x / algebraMap L K c' = x / algebraMap L K c * (algebraMap L K c / algebraMap L K c') := by
    have : algebraMap L K c ≠ 0 := (map_ne_zero _).mpr hc.1
    field_simp
  rw [add_div]
  exact add_mem (e ▸ mul_mem hc.2.1 hcc) hc'.2.1

end w644333

open w644333 in
public theorem w287241 : w644333 := by
  intro L K _ _ _ _ w O u hO hw hu
  classical
  have ex : ∀ y : K, y ≠ 0 → ∃ c : L, w300071 O y c := fun y hy =>
    w439130.w611278.w681870.w901816.w621368 L K w O hO hw y hy
  let f : K → ℝ≥0 := fun y => if hy : y = 0 then 0 else u (ex y hy).choose
  have hf : ∀ {y : K} {c : L}, y ≠ 0 → w300071 O y c → f y = u c := fun {y c} hy hc => by
    simp only [f, dif_neg hy]
    exact w964394 hw hu hy (ex y hy).choose_spec hc
  have sz : ∀ {y : K} (hy : y ≠ 0), w300071 O y (ex y hy).choose := fun hy => (ex _ hy).choose_spec
  have w085608 : f 0 = 0 := by simp [f]
  have one : w300071 O (1 : K) 1 := ⟨one_ne_zero, by simp, by simp⟩
  let v : Valuation K ℝ≥0 :=
    { toFun := f
      map_zero' := w085608
      map_one' := by rw [hf one_ne_zero one, map_one]
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx, w085608]
        by_cases hy : y = 0
        · simp [hy, w085608]
        rw [hf (mul_ne_zero hx hy) (w554329 hx hy (sz hx) (sz hy)), map_mul, hf hx (sz hx),
          hf hy (sz hy)]
      map_add_le_max' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        by_cases hs : x + y = 0
        · simp [hs, w085608]
        rw [hf hx (sz hx), hf hy (sz hy), hf hs (sz hs)]
        rcases le_total (u (ex x hx).choose) (u (ex y hy).choose) with h | h
        · exact (w926917 hw hu hs (sz hx) (sz hy) (sz hs) h).trans (le_max_right _ _)
        · have hs' : y + x ≠ 0 := by rwa [add_comm]
          have hd : w300071 O (y + x) (ex (x + y) hs).choose := by rw [add_comm]; exact sz hs
          exact (w926917 hw hu hs' (sz hy) (sz hx) hd h).trans (le_max_left _ _) }
  refine ⟨v, fun x => ?_, fun c => ?_⟩
  · show f x ≤ 1 ↔ x ∈ O
    by_cases hx : x = 0
    · simp [hx, w085608, zero_mem]
    obtain ⟨hc0, h1, h2⟩ := sz hx
    rw [hf hx (sz hx), hu, ← hw]
    have hc : algebraMap L K (ex x hx).choose ≠ 0 := (map_ne_zero _).mpr hc0
    constructor
    · intro h
      have e : x = x / algebraMap L K (ex x hx).choose * algebraMap L K (ex x hx).choose := by
        field_simp
      exact e ▸ mul_mem h1 h
    · intro h
      have e : algebraMap L K (ex x hx).choose =
          algebraMap L K (ex x hx).choose / x * x := by field_simp
      exact e ▸ mul_mem h2 h
  · show f (algebraMap L K c) = u c
    by_cases hc : c = 0
    · simp [hc, w085608]
    have hc' : algebraMap L K c ≠ 0 := (map_ne_zero _).mpr hc
    exact hf hc' ⟨hc, by simp [hc'], by simp [hc']⟩

end w439130.w611278.Dual.w897831
