module
public import P.M37276

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

private theorem w485044 {T : Type} [Fintype T] {S : Set ℝ} (hS : MeasurableSet S) (g : T → ℝ → ℝ)
    (hg : ∀ t, Measurable (g t)) (hB : ∀ t, ∃ B : ℝ, ∀ μ ∈ S, |g t μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), (∀ i, MeasurableSet (U i)) ∧
      Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = S ∧ ∀ t i, ∃ z : ℤ, ∀ μ ∈ U i, ⌊g t μ⌋ = z := by
  classical
  choose B hB using hB
  let K : T → ℕ := fun t => ⌈B t⌉₊ + 1
  refine ⟨(t : T) → Fin (2 * K t), inferInstance,
    fun σ => S ∩ ⋂ t, (fun μ => ⌊g t μ⌋) ⁻¹' {((σ t : ℕ) : ℤ) - K t}, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact hS.inter (MeasurableSet.iInter fun t => (Int.measurable_floor.comp (hg t)) (measurableSet_singleton _))
  · intro σ τ w713276
    rw [Function.onFun, Set.disjoint_left]
    intro μ h1 h2
    apply w713276
    funext t
    have e1 := Set.mem_iInter.1 h1.2 t
    have e2 := Set.mem_iInter.1 h2.2 t
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at e1 e2
    apply Fin.ext
    omega
  · ext μ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨σ, h⟩
      exact h.1
    · intro hμ
      have hlo : ∀ t, 0 ≤ ⌊g t μ⌋ + (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).1
        have h2 := Int.lt_floor_add_one (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (-(K t : ℝ)) < ⌊g t μ⌋ := by simp only [K]; push_cast; linarith
        have : -(K t : ℤ) < ⌊g t μ⌋ := by exact_mod_cast this
        omega
      have hhi : ∀ t, ⌊g t μ⌋ < (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).2
        have h2 := Int.floor_le (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (⌊g t μ⌋ : ℝ) < K t := by simp only [K]; push_cast; linarith
        exact_mod_cast this
      refine ⟨fun t => ⟨(⌊g t μ⌋ + K t).toNat, by have := hlo t; have := hhi t; omega⟩, hμ, ?_⟩
      refine Set.mem_iInter.2 fun t => ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have := hlo t
      omega
  · intro t σ
    refine ⟨((σ t : ℕ) : ℤ) - K t, fun μ hμ => ?_⟩
    have e := Set.mem_iInter.1 hμ.2 t
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using e

theorem w119063 (hW : w356041) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, w849085 n (a v))
    (hc : ∀ v, w849085 n (c v)) (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    {δ : ℝ} (hδ : 0 < δ) {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = v383305 p ∧
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
      (∀ v, w849085 n (a' v) ∧ w849085 n (c' v)) ∧
      (∀ v i, ∀ μ ∈ v383305 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) ∧
      (∀ v m, ∀ μ ∈ v383305 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) ∧
      (∀ v m, ∀ μ ∈ v383305 p, a' v m μ - c' v m μ ≤ a v m μ - c v m μ) ∧
      (∀ v m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a' v m μ - c' v m μ = ω * μ.toNNReal) ∧
      ∀ k i, ∀ μ ∈ U i, ∀ μ' ∈ U i, |f k μ - f k μ'| ≤ δ := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have w743437 : MeasurableSet (v383305 p) := measurableSet_Ioo
  have hmem : ∀ μ ∈ v383305 p, 1 < μ ∧ μ < p := fun μ h => by rw [hW.1 p] at h; exact h
  set η : ℝ := δ / p with w978582
  have hη : 0 < η := div_pos hδ (by linarith)
  have w679658 : ∀ μ ∈ v383305 p, η * μ < δ := by
    intro μ hμ
    have h1 : η * μ < η * p := mul_lt_mul_of_pos_left (hmem μ hμ).2 hη
    have h2 : η * p = δ := by rw [w978582]; field_simp
    linarith
  let d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ => a v m μ - c v m μ
  let r : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ =>
    (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ≥0) * (η * μ).toNNReal
  let a' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ =>
    if μ ∈ v383305 p then c v m μ + r v m μ else a v m μ
  have hdm : ∀ v m, Measurable (d v m) := fun v m => ((ha v).1 m).sub ((hc v).1 m)
  have hrm : ∀ v m, Measurable (r v m) := fun v m =>
    (measurable_from_nat.comp (((hdm v m).coe_nnreal_real.div
      (measurable_const.mul measurable_id)).nat_floor)).mul
      ((measurable_const.mul measurable_id).real_toNNReal)
  have w036682 : ∀ v m, ∀ μ ∈ v383305 p, c v m μ + r v m μ ≤ a v m μ ∧
      (a v m μ : ℝ) - ((c v m μ + r v m μ : ℝ≥0) : ℝ) < η * μ := by
    intro v m μ hμ
    have hca := (hac v m μ hμ).1
    have ht : 0 < η * μ := mul_pos hη (by linarith [(hmem μ hμ).1])
    have hd : (d v m μ : ℝ) = a v m μ - c v m μ := NNReal.coe_sub hca
    have hr : (r v m μ : ℝ) = (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) * (η * μ) := by
      simp only [r, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ ht.le]
    have hx : 0 ≤ (d v m μ : ℝ) / (η * μ) := div_nonneg (NNReal.coe_nonneg _) ht.le
    have h1 := Nat.floor_le hx
    have h2 := Nat.lt_floor_add_one ((d v m μ : ℝ) / (η * μ))
    have w860464 : (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) * (η * μ) ≤ d v m μ := by
      have := mul_le_mul_of_nonneg_right h1 ht.le
      rwa [div_mul_cancel₀ _ ht.ne'] at this
    have h2' : (d v m μ : ℝ) < ((⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) + 1) * (η * μ) := by
      have := mul_lt_mul_of_pos_right h2 ht
      rwa [div_mul_cancel₀ _ ht.ne'] at this
    constructor
    · rw [← NNReal.coe_le_coe, NNReal.coe_add]
      linarith
    · rw [NNReal.coe_add]
      linarith
  have w579418 : ∀ v m, n ≤ m → ∀ μ, a v m μ = 0 ∧ c v m μ = 0 ∧ r v m μ = 0 := by
    intro v m hm μ
    have h1 := congrFun ((ha v).2.2.2 m hm) μ
    have h2 := congrFun ((hc v).2.2.2 m hm) μ
    simp only [Pi.zero_apply] at h1 h2
    refine ⟨h1, h2, ?_⟩
    simp [r, d, h1, h2]
  have w556396 : ∀ v m μ, a' v m μ ≤ a v m μ := by
    intro v m μ
    simp only [a']
    split_ifs with h
    · exact (w036682 v m μ h).1
    · exact le_rfl
  obtain ⟨ι, hι, U, w262958, w563258, w079495, w510741⟩ := w485044 (S := v383305 p) w743437
    (T := Option ((OnePoint (ZMod p) × Fin n) ⊕ κ))
    (fun t μ => t.elim ((μ - 1) / δ)
      (Sum.elim (fun w => (d w.1 w.2 μ : ℝ) / (η * μ)) (fun k => f k μ / δ)))
    (by
      rintro (_ | (⟨v, m⟩ | k))
      · exact (measurable_id.sub_const 1).div_const δ
      · exact (hdm v m).coe_nnreal_real.div (measurable_const.mul measurable_id)
      · exact (hf k).1.div_const δ)
    (by
      rintro (_ | (⟨v, m⟩ | k))
      · refine ⟨p / δ, fun μ hμ => ?_⟩
        have h := hmem μ hμ
        show |(μ - 1) / δ| ≤ p / δ
        rw [abs_of_nonneg (div_nonneg (by linarith) hδ.le)]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      · obtain ⟨B, hB⟩ := (ha v).2.1
        refine ⟨B / (η * 1), fun μ hμ => ?_⟩
        have h := hmem μ hμ
        show |(d v m μ : ℝ) / (η * μ)| ≤ B / (η * 1)
        have w600512 : (d v m μ : ℝ) ≤ B := by
          have : d v m μ ≤ B := (tsub_le_self).trans (hB m μ)
          exact_mod_cast this
        have w483756 : 0 < η * μ := mul_pos hη (by linarith [h.1])
        rw [abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) w483756.le)]
        have hB0 : (0 : ℝ) ≤ B := B.2
        calc (d v m μ : ℝ) / (η * μ) ≤ B / (η * μ) := div_le_div_of_nonneg_right w600512 w483756.le
          _ ≤ B / (η * 1) := div_le_div_of_nonneg_left hB0 (by positivity)
              (mul_le_mul_of_nonneg_left h.1.le hη.le)
      · obtain ⟨B, hB⟩ := (hf k).2
        refine ⟨B / δ, fun μ _ => ?_⟩
        show |f k μ / δ| ≤ B / δ
        rw [abs_div, abs_of_pos hδ]
        exact div_le_div_of_nonneg_right (hB μ) hδ.le)
  have hUI : ∀ i, U i ⊆ v383305 p := fun i => w079495 ▸ Set.subset_iUnion U i
  refine ⟨ι, hι, U, a', c, w262958, w563258, w079495, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := w510741 none i
    by_cases w333658 : 0 ≤ z
    · have w353545 : (0 : ℝ) ≤ z := by exact_mod_cast w333658
      refine ⟨1 + δ * z, by positivity, fun μ hμ => ?_⟩
      have h : ⌊(μ - 1) / δ⌋ = z := hz  μ hμ
      rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ] at h
      have w035517 : 0 ≤ δ * z := mul_nonneg hδ.le w353545
      constructor <;> nlinarith
    · refine ⟨1, one_pos, fun μ hμ => ?_⟩
      exfalso
      have h : ⌊(μ - 1) / δ⌋ = z := hz μ hμ
      have h2 := (hmem μ (hUI i hμ)).1
      have : 0 ≤ ⌊(μ - 1) / δ⌋ := Int.floor_nonneg.2 (div_nonneg (by linarith) hδ.le)
      omega
  · intro v
    refine ⟨⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩, hc v⟩
    · exact Measurable.ite w743437 (((hc v).1 m).add (hrm v m)) ((ha v).1 m)
    · obtain ⟨B, hB⟩ := (ha v).2.1
      exact ⟨B, fun m μ => (w556396 v m μ).trans (hB m μ)⟩
    · simp only [a']
      split_ifs with h
      · exact (w036682 v (m + 1) μ h).1.trans ((hac v m μ h).2.trans le_self_add)
      · exact (ha v).2.2.1 m μ
    · funext μ
      obtain ⟨h1, h2, h3⟩ := w579418 v m hm μ
      simp only [a', h1, h2, h3, Pi.zero_apply]
      split_ifs <;> simp
  · intro v i μ hμ
    simp only [a', hμ, ↓reduceIte]
    exact ⟨le_self_add, (w036682 v (i + 1) μ hμ).1.trans (hac v i μ hμ).2⟩
  · intro v m μ hμ
    refine ⟨?_, by simp [hδ.le]⟩
    simp only [a', hμ, ↓reduceIte]
    have h := w036682 v m μ hμ
    have h1 : ((c v m μ + r v m μ : ℝ≥0) : ℝ) ≤ a v m μ := by exact_mod_cast h.1
    rw [abs_of_nonneg (by linarith)]
    linarith [w679658 μ hμ, h.2]
  · intro v m μ _
    exact tsub_le_tsub_right (w556396 v m μ) _
  · intro v m i
    by_cases hm : m < n
    · obtain ⟨z, hz⟩ := w510741 (some (.inl (v, ⟨m, hm⟩))) i
      refine ⟨(z.toNat : ℝ≥0) * η.toNNReal, fun μ hμ => ?_⟩
      have h : ⌊(d v m μ : ℝ) / (η * μ)⌋ = z := hz μ hμ
      simp only [a', hUI i hμ, ↓reduceIte, add_tsub_cancel_left, r]
      rw [← Int.floor_toNat, h, Real.toNNReal_mul hη.le]
      ring
    · refine ⟨0, fun μ _ => ?_⟩
      obtain ⟨h1, h2, h3⟩ := w579418 v m (not_lt.1 hm) μ
      simp only [a', h1, h2, h3]
      split_ifs <;> simp
  · intro k i μ hμ μ' hμ'
    obtain ⟨z, hz⟩ := w510741 (some (.inr k)) i
    have h1 : ⌊f k μ / δ⌋ = z := hz μ hμ
    have h2 : ⌊f k μ' / δ⌋ = z := hz μ' hμ'
    have h := Int.abs_sub_lt_one_of_floor_eq_floor (h1.trans h2.symm)
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h
    exact h.le

end w883580.Cone
