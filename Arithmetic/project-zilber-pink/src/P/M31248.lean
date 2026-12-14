module

public import P.M07993

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w699014
open w903466 v767560 v287062

section w552853
variable {p : ℕ}
open Classical in
theorem w302888 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : w354910 (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2; obtain ⟨C', hC'⟩ := δ.2.2
  refine ⟨Measurable.piecewise hA γ.2.1 δ.2.1, max C C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]; exact (hC ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; exact (hC' ⟨μ, hμ, rfl⟩).trans (le_max_right _ _)

def w392675 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : w354910 (p := p)) : w354910 (p := p) :=
  ⟨_, w302888 hA γ δ⟩

theorem w741152 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : w354910 (p := p)) {μ} (h : μ ∈ A) :
    (w392675 hA γ δ).1 μ = γ.1 μ :=
  ite_eq_left h

theorem w166009 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : w354910 (p := p)) {μ} (h : μ ∉ A) :
    (w392675 hA γ δ).1 μ = δ.1 μ :=
  ite_eq_right h

theorem v001901 (t : ℝ≥0) (γ : w354910 (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem v700665 (γ δ : w354910 (p := p)) (μ) : (γ.v412161 δ).1 μ = γ.1 μ - δ.1 μ := rfl

theorem v983619 (γ : w354910 (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  ⟨_, fun μ hμ => Set.Nonempty.some_mem γ.2.2 ⟨μ, hμ, rfl⟩⟩

theorem w766448 (γ : w354910 (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real

private theorem w080642 (w652736 c : w354910 (p := p)) (ε : ℝ) :
    MeasurableSet {μ | (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε} :=
  (measurableSet_le (w766448 w652736) ((w766448 c).add_const ε)).union
    (measurableSet_le ((w766448 c).const_mul _) ((w766448 w652736).add_const ε))

end w552853

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} (B : w882689 X)

theorem w891040 : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.w499718

theorem v154376 (γ δ : w354910 (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m :=
  B.v154376 γ δ

theorem w292791 {w652736 ψ₁ ψ : w354910 (p := p)}
    (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = w652736.1 μ + ψ₁.1 μ) :
    w499469 (B.w740982 w652736) (B.w740982 ψ₁) (B.w740982 ψ) :=
  B.w107974 h

theorem w192371 {ψ ψ' : w354910 (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε)
    (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  have hle : ∫ μ, ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ∂B.m ≤ ∫ μ, A.indicator (fun _ => ε ^ 2) μ ∂B.m := by
    refine integral_mono_ae (((B.v554432 ψ).sub (B.v554432 ψ')).integrable_sq)
      ((integrable_const _).indicator hA) (B.w499718.mono fun μ hμ => ?_)
    show ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ≤ A.indicator (fun _ => ε ^ 2) μ
    by_cases hμA : μ ∈ A
    · rw [indicator_of_mem hμA]
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2)
    · rw [indicator_of_notMem hμA, h' μ hμ hμA, sub_self]; norm_num
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, ← (B.w375710 ψ ψ').1] at hle
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem w921500 {A : Set ℝ} (hA : MeasurableSet A) (c : w354910 (p := p)) :
    w225675 ((B.w740982 (w392675 hA (c.smul p) c)).f 0) ^ 2 + p * w225675 ((B.w740982 c).f 0) ^ 2 =
      (p + 1) * w087324 (B.w740982 (w392675 hA (c.smul p) c)) (B.w740982 c) := by
  have e : ∀ γ : w354910 (p := p), w225675 ((B.w740982 γ).f 0) ^ 2 = ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂B.m :=
    fun γ => (w206583 _).symm.trans (B.w360990 γ γ)
  set u := w392675 hA (c.smul p) c
  rw [e, e, B.w360990, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (B.v154376 u u) ((B.v154376 c c).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ A
  · simp only [u, w741152 hA _ _ hμ, v001901]; push_cast; ring
  · simp only [u, w166009 hA _ _ hμ]; ring

def w730013 (z : OnePoint (ZMod p) → M.F) (c : w354910 (p := p)) : ℝ :=
  ((p + 1) * ∑ s, w225675 (z s) ^ 2 - w980156 z ^ 2) / 2 - p * w225675 ((B.w740982 c).f 0) ^ 2
def w002555 (c : w354910 (p := p)) : Prop :=
  ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.v296260 = 1) {z : OnePoint (ZMod p) → M.F} (hz : w199009 B z)
  {c : w354910 (p := p)} (hc : w002555 c)
include hM hz hc

theorem w535269 {A : Set ℝ} (hA : MeasurableSet A) :
    v475981 B z c (w392675 hA (c.smul p) c) (w730013 B z c) := by
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne'
  have hu : (B.w740982 (w392675 hA (c.smul p) c)).w775541 := B.w325923 hM _ fun μ hμ => by
    by_cases hμA : μ ∈ A
    · rw [w741152 hA _ _ hμA, v001901]
      rcases hc μ hμ with h | ⟨n, hn⟩
      · simp [h]
      · exact .inr ⟨n + 1, by push_cast [hn]; rw [zpow_add_one₀ hp]; ring⟩
    · rw [w166009 hA _ _ hμA]; exact hc μ hμ
  intro σ
  simp only [w119097, w730013]
  linarith [hz.w370156 hM σ hu, w921500 B hA c]

theorem w147767 : ∃ D : ℝ, ∀ (n : ℕ) (ψ : w354910 (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      v475981 B z c ψ ((n + 1) * w730013 B z c + D) := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  obtain ⟨R, hR⟩ := v983619 c
  refine ⟨w994276 B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have w752278 : ∀ μ ∈ Ico (1 : ℝ) p,
        |(ψ.1 μ : ℝ) - (w392675 MeasurableSet.empty (c.smul p) c).1 μ| ≤ p * R := fun μ hμ => by
      have h := hψ μ hμ
      simp only [Nat.cast_zero, zero_add, one_mul] at h
      have h2 : ψ.1 μ ≤ p * R := h.2.trans (mul_le_mul_of_nonneg_left (hR μ hμ) (by positivity))
      rw [w166009 _ _ _ (notMem_empty μ)]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast h2) (by positivity)
        (by exact_mod_cast h.1.trans h2)
    have hd := w192371 B MeasurableSet.univ (by positivity) w752278
      fun μ _ h => absurd (mem_univ μ) h
    have hb := (w535269 hM hz hc MeasurableSet.empty).w586441 hd
    exact fun σ => (hb σ).trans (le_of_eq (by push_cast; ring))
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    set u := w392675 hA (c.smul p) c
    have key : ∀ μ ∈ Ico (1 : ℝ) p, u.1 μ ≤ ψ.1 μ ∧ ((n : ℝ≥0) + 1) * c.1 μ ≤ ψ.1 μ - u.1 μ ∧
        ψ.1 μ - u.1 μ ≤ ((n : ℝ≥0) + 1) * (p * c.1 μ) := fun μ hμ => by
      have ha : 0 ≤ (c.1 μ : ℝ) := (c.1 μ).2
      have h1 : ((n : ℝ) + 1 + 1) * c.1 μ ≤ ψ.1 μ := by exact_mod_cast (hψ μ hμ).1
      have h2 : (ψ.1 μ : ℝ) ≤ ((n : ℝ) + 1 + 1) * (p * c.1 μ) := by exact_mod_cast (hψ μ hμ).2
      have w869464 : ((u.1 μ : ℝ) = p * c.1 μ ∧ ((n : ℝ) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ) ∨
          ((u.1 μ : ℝ) = c.1 μ ∧ (ψ.1 μ : ℝ) < ((n : ℝ) + 1) * c.1 μ + p * c.1 μ) := by
        by_cases hμA : μ ∈ {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
        · exact .inl ⟨by simp [u, w741152 hA _ _ hμA, v001901], by exact_mod_cast hμA⟩
        · exact .inr ⟨by simp [u, w166009 hA _ _ hμA], by exact_mod_cast not_le.1 hμA⟩
      have h4 := mul_nonneg (sub_nonneg.2 hp1) ha
      have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
      have w911673 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h4
      rcases w869464 with ⟨hu, hx⟩ | ⟨hu, hx⟩ <;>
      · have w960908 : u.1 μ ≤ ψ.1 μ := by rw [← NNReal.coe_le_coe, hu]; nlinarith
        refine ⟨w960908, ?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, NNReal.coe_sub w960908] <;> push_cast <;>
          rw [hu] <;> nlinarith
    have hB := (w535269 hM hz hc hA).add (ih (ψ.v412161 u) fun μ hμ => (key μ hμ).2)
      (w292791 B fun μ hμ => (add_tsub_cancel_of_le (key μ hμ).1).symm)
    exact fun σ => (hB σ).trans (le_of_eq (by push_cast; ring))

theorem w627062 {ψ : w354910 (p := p)}
    (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    v475981 B z c ψ (w730013 B z c) := by
  obtain ⟨D, hD⟩ := w147767 hM hz hc
  intro σ
  have key : ∀ n : ℕ, w119097 z c σ ψ ≤ w730013 B z c + D * (1 / ((n : ℝ) + 1)) := fun n => by
    have h' := hD n (ψ.smul ((n : ℝ≥0) + 1)) (fun μ hμ =>
      ⟨mul_le_mul_of_nonneg_left (hψ μ hμ).1 (by positivity),
        mul_le_mul_of_nonneg_left (hψ μ hμ).2 (by positivity)⟩) σ
    rw [w872124] at h'; push_cast at h'
    rw [mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D).const_add (w730013 B z c)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

omit [IsAlgClosed K] hM hz hc in
theorem w481277 {w652736 : w354910 (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < w652736.1 μ ∧ w652736.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  set S := fun ε : ℝ => {μ | (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε}
  have h₁ : Tendsto (B.m ∘ S) (𝓝[>] 0) (𝓝 (B.m (⋂ r > 0, S r))) := by
    refine tendsto_measure_biInter_gt (fun r _ => (w080642 w652736 c r).nullMeasurableSet)
      (fun i j _ hij μ hμ => ?_) ⟨1, one_pos, measure_ne_top _ _⟩
    exact Or.imp (fun h => by linarith) (fun h => by linarith) hμ
  have h₂ : B.m (⋂ r > 0, S r) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro μ hμ ⟨hlo, hhi⟩
    have l1 : (c.1 μ : ℝ) < w652736.1 μ := by exact_mod_cast hlo
    have w079641 : (w652736.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hhi
    have m1 := min_le_left ((w652736.1 μ : ℝ) - c.1 μ) (p * c.1 μ - w652736.1 μ)
    have w066881 := min_le_right ((w652736.1 μ : ℝ) - c.1 μ) (p * c.1 μ - w652736.1 μ)
    rcases mem_iInter₂.1 hμ _ (half_pos (lt_min (sub_pos.2 l1) (sub_pos.2 w079641))) with h | h <;>
      linarith
  rw [h₂] at h₁
  have h₃ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h₃; exact h₃

theorem w577270 {w652736 : w354910 (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ w652736.1 μ ∧ w652736.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < w652736.1 μ ∧ w652736.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : w354910 (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - w652736.1 μ| ≤ ε) →
      v475981 B z c ψ (w730013 B z c + η * ε) := by
  have hlim := (w481277 h).const_mul (w994276 B z c)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε hlt hε ψ hψ
  have hε0 : 0 < ε := hε
  have hm := w080642 w652736 c ε
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ (w392675 hm w652736 ψ).1 μ ∧ (w392675 hm w652736 ψ).1 μ ≤ p * c.1 μ) ∧
      |(ψ.1 μ : ℝ) - (w392675 hm w652736 ψ).1 μ| ≤ ε := fun μ hμ => by
    by_cases hμA : (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε
    · rw [w741152 hm _ _ hμA]; exact ⟨h₀ μ hμ, hψ μ hμ⟩
    · rw [w166009 hm _ _ hμA, sub_self, abs_zero]
      simp only [not_or, not_le] at hμA
      have := abs_le.1 (hψ μ hμ)
      refine ⟨⟨?_, ?_⟩, hε0.le⟩ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith
  have hd := w192371 B hm hε0.le (fun μ hμ => (key μ hμ).2)
    fun μ _ hμA => (w166009 hm _ _ hμA).symm
  have hb := (w627062 hM hz hc fun μ hμ => (key μ hμ).1).w586441 hd
  exact fun σ => (hb σ).trans (by linarith [mul_le_mul_of_nonneg_left hlt.le hε0.le])

end w357961.w080701.w699014
