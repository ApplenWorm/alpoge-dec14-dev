module

public import P.M06631
public import P.M82173

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w714229
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def w344779 (γ : ℝ → ℝ≥0) : M.F := field B (hom (v929462 N) γ) fun t => hom (w938749 N s t) γ
def v680926 (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := v054334 N (γ μ / μ.toNNReal) s

theorem w773889 (hγ : w485894 p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    w077896 (v680926 N s γ') (hom (v929462 N) γ) fun t => hom (w938749 N s t) γ where
  base := (w225868 N).w477045 hγ
  w938749 t := (w247593 N s t).w477045 hγ
  supp t μ h0 := by rw [v680926, ← h μ (w247180 N s t h0).1, (w247180 N s t h0).2]
theorem w117456 (hγ : w485894 p γ) : w077896 (v680926 N s γ) (hom (v929462 N) γ) fun t => hom (w938749 N s t) γ :=
  w773889 N s hγ fun _ _ => rfl
theorem w156030 (hγ : w485894 p γ) (hγ' : w485894 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    w077896 (v680926 N s (γ + γ')) (hom (v929462 N) γ) (fun t => hom (w938749 N s t) γ) ∧
      w077896 (v680926 N s (γ + γ')) (hom (v929462 N) γ') fun t => hom (w938749 N s t) γ' :=
  ⟨w773889 N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    w773889 N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem w436866 (hγ : w485894 p γ) (hγ' : w485894 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    w344779 B N s (γ + γ') = w344779 B N s γ ⊞₂ w344779 B N s γ' := by
  have parts := w156030 N s hγ hγ' h0
  simp only [w344779, (w225868 N).w787299 h0, (w247593 N s _).w787299 h0]
  exact parts.1.w861004 B parts.2
theorem w762913 {I : Set ℝ} (hγ : w485894 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    w344779 B N s (ω • γ) = v929462 N ω • V B γ ⊞₂ w964486 N ω • v957874 B γ (v054334 N ω s) := by
  have w832067 : ∀ t, hom (w938749 N s t) (ω • γ) = w938749 N s t ω • γ := fun t => hI ▸ w174010 _ (w247593 N s t).zero ω I
  have w068554 : hom (v929462 N) (ω • γ) = v929462 N ω • γ := hI ▸ w174010 _ (w225868 N).zero ω I
  rw [w344779, (w117456 N s (hγ.smul ω)).w950804 B (s := v054334 N ω s) fun u hu μ _ => by simp [w832067, w938749, hu.symm],
    w068554, w832067, w849428 B hγ, v957874, B.w306921 hγ _ (w888454 _)]
  simp [w938749]
theorem w620530 (hγ : w485894 p γ) (hγ' : w485894 p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (w344779 B N s γ) (w344779 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have w994276 : ∀ f, w492607 N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.w974248 (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (w117456 N s hγ).w088170 B (w117456 N s hγ') (by positivity) (w994276 _ (w225868 N))
    fun t => w994276 _ (w247593 N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.w543273 (y v))
def v175688 (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  v812354 p N (fun v => v957874 B γ v ⊞₂ y v) s = w344779 B N s γ ⊞₂ v812354 p N y s

theorem w114042 : v175688 B N s y 0 := by
  have h0 : w485894 p 0 := .const 0
  have w173384 := w762913 B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (w225868 N).zero, w497277, w903466.v720974, w903466.v720974, w360789] at w173384
  rw [v175688, w173384, w305512]
  exact w996528 N s fun v _ => by rw [v957874, w505569 B h0 (w888454 v) fun _ _ => rfl, w305512]
include hy
theorem v175688.w312124 {I : Set ℝ} (hγ : w485894 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : w485894 p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : v175688 B N s y γ') : v175688 B N s y (ω • γ + γ') := by
  have w918091 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have w351979 : ∀ v ∈ N, v957874 B (ω • γ + γ') v ⊞₂ y v = ω • v957874 B γ v ⊞₂ (v957874 B γ' v ⊞₂ y v) := fun v w573381 => by
    have mem : ∀ β, w485894 p β → v957874 B β v ∈ w615998 (w387106 B fun _ => v) := fun β hβ =>
      (v612185 B _).v509008 (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [v957874, B.w793539 (hγ.smul ω) hγ' (w888454 v), ← B.w306921 hγ ω (w888454 v)]
    exact w615998.v084743 (mem _ (hγ.smul ω)) (w615998.w403448 (mem _ hγ')) (w868300 (hy v w573381) _)
  have parts := w156030 N s (hγ.smul ω) hγ' w918091
  rw [v175688, w996528 N s w351979,
    w465666 hγ hI ω N fun v w573381 => (w437200 hγ' hγ h0 v).box (w535379 hγ (hy v w573381)), h,
    w436866 B N s (hγ.smul ω) hγ' w918091, ← v929462, ← w762913 B N s hγ hI]
  exact (w615998.v084743 (parts.1.v509008 B) (w615998.w403448 (parts.2.v509008 B))
    (w868300 (B.w338977.fib N y s hy) _)).symm
theorem w207826 {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    w485894 p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      v175688 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, w114042 B N s⟩
  | succ n ih =>
    have w173384 : w485894 p ((κ ⁻¹' {n}).indicator Real.toNNReal) := w485894.v011996.v371112 (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(w173384.smul _).add ih.1, v175688.w312124 B N s hy w173384 rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem w715958 (hγ : w485894 p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have w472162 : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right w472162.le hμ.1
  · have pos : 0 < δ * μ := mul_pos w472162 (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le w472162.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem v428142 (hγ : w485894 p γ) : v175688 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have w305471 : ∀ δ : ℝ≥0, 0 < δ →
      dist (v812354 p N (fun v => v957874 B γ v ⊞₂ y v) s) (w344779 B N s γ ⊞₂ v812354 p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := w715958 hγ hδ
    obtain ⟨hγ', e⟩ := w207826 B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (v812354 p N (fun v => v957874 B γ v ⊞₂ y v) s) (v812354 p N (fun v => v957874 B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (w928192 N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (w933315 _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact w153329 B hγ hγ' (w888454 v) (by positivity) close
    have h₂ := (w933315 (w344779 B N s γ) (v812354 p N y s) (w344779 B N s γ') (v812354 p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := w620530 B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall w305471))

omit hy in
theorem w704595 (hγ : w485894 p γ) : v812354 p N (v957874 B γ) s = w344779 B N s γ := by
  have := v428142 B N s (y := fun _ => 0) (fun _ _ => B.w338977.cone.zero) hγ
  simpa only [v175688, w360789, w971349] using this

omit hy in
theorem w126647 {d d' : v954643 p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : w052702 p M, B'.m = B.m ∧
    (∀ y, B.w543273 y → B'.w543273 y) ∧ ∀ γ, w485894 p γ → ∀ v, B.F γ (w990774 p d d' v) = v957874 B' γ v := by
  obtain ⟨φ, fin, dual⟩ := w871280 _ hd
  obtain ⟨g, hg⟩ := w921064.w911203 _ φ fin dual
  let B' : w052702 p M :=
    { B with φ := B.φ.comp (B.a.hom g), w553964 := fun ι _ S => (B.w553964 ι _).trans (B.a.w553964 g ι S) }
  have hF : ∀ γ, w485894 p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v w573381 => by
    rw [w753883 B' hγ, w753883 B hγ, ← v287062.w062493 _ g v w573381]; rfl
  have hH : ∀ γ, w485894 p γ → ∀ ψ, w736061 p ψ → B'.H γ ψ = B.H γ (w246182 g ψ) := fun γ hγ ψ hψ => by
    rw [w634693 B' hγ, w634693 B hγ, ← v287062.w985462 _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ w573381 => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => w573381 (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.w246182 g) (by simpa using w573381)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [v957874, hF γ hγ _ (w888454 v)]
    induction v <;> simp [w990774, w924615, h₀, h₁]

end w357961.w080701.w714229
