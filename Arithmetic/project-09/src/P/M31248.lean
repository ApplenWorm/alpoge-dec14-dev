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
  refine ⟨γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · exact .inl ⟨μ, hμ, (piecewise_eq_of_mem _ _ _ h).symm⟩
  · exact .inr ⟨μ, hμ, (piecewise_eq_of_notMem _ _ _ h).symm⟩
def w392675 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : w354910 (p := p)) : w354910 (p := p) := ⟨_, w302888 hA γ δ⟩
theorem w741152 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : w354910 (p := p)) {μ} (h : μ ∈ A) :
    (w392675 hA γ δ).1 μ = γ.1 μ := by classical exact piecewise_eq_of_mem _ _ _ h
theorem w166009 {A : Set ℝ} (hA : MeasurableSet A) (γ δ : w354910 (p := p)) {μ} (h : μ ∉ A) :
    (w392675 hA γ δ).1 μ = δ.1 μ := by classical exact piecewise_eq_of_notMem _ _ _ h
theorem v001901 (t : ℝ≥0) (γ : w354910 (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl
theorem v700665 (γ δ : w354910 (p := p)) (μ) : (γ.v412161 δ).1 μ = γ.1 μ - δ.1 μ := rfl
theorem v983619 (γ : w354910 (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  let ⟨R, hR⟩ := γ.2.2; ⟨R, fun μ hμ => hR ⟨μ, hμ, rfl⟩⟩
theorem w766448 (γ : w354910 (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
end w552853

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} (B : w882689 X)
theorem w891040 : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.supp
theorem v154376 (γ δ : w354910 (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m := by
  have := B.fin
  obtain ⟨R, hR⟩ := v983619 γ
  obtain ⟨R', hR'⟩ := v983619 δ
  refine Integrable.of_bound ((w766448 γ).mul (w766448 δ)).aestronglyMeasurable (R * R') ?_
  filter_upwards [w891040 B] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hR μ hμ) (hR' μ hμ)
theorem w292791 {w652736 ψ₁ ψ : w354910 (p := p)} (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = w652736.1 μ + ψ₁.1 μ) :
    w499469 (B.w740982 w652736) (B.w740982 ψ₁) (B.w740982 ψ) := by
  have h₁ := B.add w652736 ψ₁ (w652736.add ψ₁) fun _ => rfl
  have h₂ : Eqv (B.w740982 ψ) (B.w740982 (w652736.add ψ₁)) := B.w023928 ((w891040 B).mono h)
  exact ⟨h₁.1, h₂.1.trans h₁.2.1, h₂.2.trans h₁.2.2⟩
theorem w192371 {ψ ψ' : w354910 (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε) (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [(B.w375710 ψ ψ').1, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).indicator hA) ?_
  filter_upwards [w891040 B] with μ hμ
  by_cases hμA : μ ∈ A
  · rw [indicator_of_mem hμA]
    exact sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  · simp [indicator_of_notMem hμA, h' μ hμ hμA]

theorem w921500 {A : Set ℝ} (hA : MeasurableSet A) (c : w354910 (p := p)) :
    w225675 ((B.w740982 (w392675 hA (c.smul p) c)).f 0) ^ 2 + p * w225675 ((B.w740982 c).f 0) ^ 2 =
      (p + 1) * w087324 (B.w740982 (w392675 hA (c.smul p) c)) (B.w740982 c) := by
  rw [← w206583, ← w206583]
  change w087324 _ _ + p * w087324 _ _ = _
  rw [B.w360990, B.w360990, B.w360990, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (v154376 B _ _) ((v154376 B _ _).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases h : μ ∈ A
  · simp only [w741152 hA _ _ h, v001901]; push_cast; ring
  · simp only [w166009 hA _ _ h]; ring

def w730013 (z : OnePoint (ZMod p) → M.F) (c : w354910 (p := p)) : ℝ :=
  ((p + 1) * ∑ s, w225675 (z s) ^ 2 - w980156 z ^ 2) / 2 - p * w225675 ((B.w740982 c).f 0) ^ 2
def w002555 (c : w354910 (p := p)) : Prop := ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.v296260 = 1) {z : OnePoint (ZMod p) → M.F} (hz : w199009 B z) {c : w354910 (p := p)}
  (hc : w002555 c)
include hM hz hc
theorem w535269 {A : Set ℝ} (hA : MeasurableSet A) : v475981 B z c (w392675 hA (c.smul p) c) (w730013 B z c) := fun σ => by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (B.w740982 (w392675 hA (c.smul p) c)).w775541 := B.w325923 hM _ fun μ hμ => by
    by_cases h : μ ∈ A
    · rw [w741152 hA _ _ h, v001901]
      rcases hc μ hμ with h0 | ⟨n, hn⟩
      · exact .inl (by rw [h0, mul_zero])
      · exact .inr ⟨n + 1, by rw [NNReal.coe_mul, hn, zpow_add_one₀ hp, NNReal.coe_natCast]; ring⟩
    · rw [w166009 hA _ _ h]; exact hc μ hμ
  have h₁ := hz.w370156 hM σ hu
  have h₂ := w921500 B hA c
  rw [w119097, w730013]
  linarith

theorem w147767 : ∃ D : ℝ, ∀ (n : ℕ) (ψ : w354910 (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      v475981 B z c ψ ((n + 1) * w730013 B z c + D) := by
  obtain ⟨R, hR⟩ := v983619 c
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine ⟨w994276 B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h := (w535269 hM hz hc MeasurableSet.empty).w586441 (ψ := ψ)
      (w192371 B MeasurableSet.univ (ε := p * R) (by positivity) (fun μ hμ => ?_) fun _ _ h => (h trivial).elim)
    · simpa using h
    · have h₁ : (c.1 μ : ℝ) ≤ ψ.1 μ := by simpa using (hψ μ hμ).1
      have h₂ : ψ.1 μ ≤ p * R := le_trans (by simpa using (hψ μ hμ).2) (mul_le_mul_right (hR μ hμ) _)
      have h₃ : (ψ.1 μ : ℝ) ≤ p * R := by exact_mod_cast h₂
      rw [w166009 _ _ _ (notMem_empty μ),  abs_of_nonneg (by linarith)]
      linarith [(c.1 μ).2]
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    have key : ∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ + (w392675 hA (c.smul p) c).1 μ ≤ ψ.1 μ ∧
        ψ.1 μ ≤ (n + 1) * (p * c.1 μ) + (w392675 hA (c.smul p) c).1 μ := fun μ hμ => by
      obtain ⟨h₁, h₂⟩ := hψ μ hμ
      push_cast at h₁ h₂
      by_cases h : μ ∈ {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
      · rw [w741152 hA _ _ h, v001901]
        exact ⟨h, h₂.trans_eq (by ring)⟩
      · rw [w166009 hA _ _ h]
        refine ⟨le_trans (le_of_eq (by ring)) h₁, (not_le.1 h).le.trans ?_⟩
        calc (n + 1) * c.1 μ + p * c.1 μ = n * (1 * c.1 μ) + (p * c.1 μ + c.1 μ) := by ring
          _ ≤ n * (p * c.1 μ) + (p * c.1 μ + c.1 μ) := by gcongr
          _ = _ := by ring
    have h := (ih (ψ.v412161 (w392675 hA (c.smul p) c)) fun μ hμ =>
      ⟨le_tsub_of_add_le_right (key μ hμ).1, tsub_le_iff_right.2 (key μ hμ).2⟩).add (w535269 hM hz hc hA)
      (w292791 B (ψ := ψ) fun μ hμ => (tsub_add_cancel_of_le (le_add_self.trans (key μ hμ).1)).symm)
    convert h using 1
    push_cast
    ring

theorem w627062 {ψ : w354910 (p := p)} (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    v475981 B z c ψ (w730013 B z c) := fun σ => by
  obtain ⟨D, hD⟩ := w147767 hM hz hc
  have h : ∀ n : ℕ, w119097 z c σ ψ ≤ w730013 B z c + D * (1 / (n + 1)) := fun n => by
    have h₁ := hD n (ψ.smul (n + 1)) (fun μ hμ => ⟨by rw [v001901]; gcongr; exact (hψ μ hμ).1,
      by rw [v001901]; gcongr; exact (hψ μ hμ).2⟩) σ
    rw [w872124] at h₁
    push_cast at h₁
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ hn]
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul D).const_add (w730013 B z c)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h

omit [IsAlgClosed K] hM hz hc in
theorem w481277 {w652736 : w354910 (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < w652736.1 μ ∧ w652736.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  have lim := tendsto_measure_biInter_gt (μ := B.m) (a := (0 : ℝ))
    (s := fun ε => {μ | (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε})
    (fun ε _ => ((measurableSet_le (w766448 w652736) ((w766448 c).add_const _)).union
      (measurableSet_le ((w766448 c).const_mul _) ((w766448 w652736).add_const _))).nullMeasurableSet)
    (fun i j _ hij μ hμ => hμ.imp (fun h => by linarith) fun h => by linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have null : B.m (⋂ ε > (0 : ℝ), {μ | (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε}) = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 h)
    intro hμ'
    have h₁ : (c.1 μ : ℝ) < w652736.1 μ := hμ'.1
    have h₂ : (w652736.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hμ'.2
    have h₃ := mem_iInter₂.1 hμ (min ((w652736.1 μ : ℝ) - c.1 μ) (p * c.1 μ - w652736.1 μ) / 2)
      (half_pos (lt_min (by linarith) (by linarith)))
    rcases h₃ with h₃ | h₃
    · linarith [min_le_left ((w652736.1 μ : ℝ) - c.1 μ) (p * c.1 μ - w652736.1 μ)]
    · linarith [min_le_right ((w652736.1 μ : ℝ) - c.1 μ) (p * c.1 μ - w652736.1 μ)]
  rw [null] at lim
  simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).sqrt

theorem w577270 {w652736 : w354910 (p := p)} (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ w652736.1 μ ∧ w652736.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < w652736.1 μ ∧ w652736.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ ψ : w354910 (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - w652736.1 μ| ≤ ε) → v475981 B z c ψ (w730013 B z c + η * ε) := by
  have lim := (w481277 h).const_mul (w994276 B z c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, self_mem_nhdsWithin] with ε hε hε₀ ψ hψ σ
  have hlo : MeasurableSet {μ | ψ.1 μ ≤ c.1 μ} := measurableSet_le ψ.2.1 c.2.1
  have hhi : MeasurableSet {μ | p * c.1 μ ≤ ψ.1 μ} := measurableSet_le (c.2.1.const_mul _) ψ.2.1
  have hA : MeasurableSet {μ | (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε} :=
    (measurableSet_le (w766448 w652736) ((w766448 c).add_const _)).union
      (measurableSet_le ((w766448 c).const_mul _) ((w766448 w652736).add_const _))
  set χ := w392675 hhi (c.smul p) (w392675 hlo c ψ) with hχ
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ χ.1 μ ∧ χ.1 μ ≤ p * c.1 μ) ∧ |(ψ.1 μ : ℝ) - χ.1 μ| ≤ ε ∧
      (μ ∉ {μ | (w652736.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ w652736.1 μ + ε} → ψ.1 μ = χ.1 μ) := fun μ hμ => by
    obtain ⟨h₁, h₂⟩ := h₀ μ hμ
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hψ μ hμ)
    have h₁' : (c.1 μ : ℝ) ≤ w652736.1 μ := h₁
    have h₂' : (w652736.1 μ : ℝ) ≤ p * c.1 μ := by exact_mod_cast h₂
    by_cases hh : μ ∈ {μ | p * c.1 μ ≤ ψ.1 μ}
    · have hh' : (p * c.1 μ : ℝ) ≤ ψ.1 μ := by exact_mod_cast hh
      rw [hχ, w741152 hhi _ _ hh, v001901]
      refine ⟨⟨h₁.trans h₂, le_rfl⟩, ?_, fun hn => (hn (.inr (by linarith))).elim⟩
      push_cast
      exact abs_le.2 ⟨by linarith [mem_Ioi.1 hε₀], by linarith⟩
    · rw [hχ, w166009 hhi _ _ hh]
      by_cases hl : μ ∈ {μ | ψ.1 μ ≤ c.1 μ}
      · have hl' : (ψ.1 μ : ℝ) ≤ c.1 μ := hl
        rw [w741152 hlo _ _ hl]
        exact ⟨⟨le_rfl, h₁.trans h₂⟩, abs_le.2 ⟨by linarith, by linarith [mem_Ioi.1 hε₀]⟩,
          fun hn => (hn (.inl (by linarith))).elim⟩
      · rw [w166009 hlo _ _ hl]
        exact ⟨⟨(not_le.1 hl).le, (not_le.1 hh).le⟩, by simpa using (mem_Ioi.1 hε₀).le, fun _ => rfl⟩
  have h₁ := (w627062 hM hz hc fun μ hμ => (key μ hμ).1).w586441
    (w192371 B hA (mem_Ioi.1 hε₀).le (fun μ hμ => (key μ hμ).2.1) fun μ hμ => (key μ hμ).2.2) σ
  linarith [mul_le_mul_of_nonneg_right hε (mem_Ioi.1 hε₀).le]

end w357961.w080701.w699014
