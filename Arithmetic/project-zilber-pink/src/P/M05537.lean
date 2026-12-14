module

public import P.M31248

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w699014
open w903466 v767560 v287062
section w420059
variable {p : ℕ} [Fact p.Prime]
theorem w162161 {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ w354910.w747087 p t μ ∧ w354910.w747087 p t μ < p * t := by
  have hq : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_intCast, e] at h₁
  rw [Real.rpow_intCast, Real.rpow_add_one (by linarith), e] at h₂
  simp only [w354910.w747087, ht.ne', ↓reduceIte]
  have h₃ : μ * ((t / μ) * p) = p * t := by field_simp
  exact ⟨(div_le_iff₀' hμ).1 h₁, by nlinarith⟩
theorem w417478 (γ : w354910 (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.v365686.1 μ : ℝ) = w354910.w747087 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  unfold w354910.w747087; split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [hμ.1]) (zpow_nonneg (Nat.cast_nonneg _) _)]
theorem w901206 (γ : w354910 (p := p)) : w002555 γ.v365686 := fun μ hμ => by
  have h := w417478 γ hμ
  unfold w354910.w747087 at h; split_ifs at h
  exacts [.inl (by exact_mod_cast h), .inr ⟨_, h⟩]
theorem w432833 (γ : w354910 (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.v365686.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.v365686.1 μ := by
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, v001901, NNReal.coe_mul, NNReal.coe_mul,
    w417478 γ hμ, NNReal.coe_natCast]
  rcases (γ.1 μ).coe_nonneg.eq_or_lt with h0 | h0
  · simp [← h0, w354910.w747087]
  · have h := w162161 (p := p) h0 (one_pos.trans_le hμ.1)
    exact ⟨by linarith, mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg p)⟩
end w420059
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} {B : w882689 X}
theorem w077848 {l : ℝ≥0} (hl : w030636 p B.m l) : ∀ᵐ μ ∂B.m,
    (w354910.const (p := p) l).v365686.1 μ < ((w354910.const (p := p) l).smul p).1 μ ∧
      ((w354910.const (p := p) l).smul p).1 μ < p * (w354910.const (p := p) l).v365686.1 μ := by
  filter_upwards [w891040 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ w713276
  have h := w162161 (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have hne' : w354910.w747087 p l μ ≠ l := w713276
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, v001901, NNReal.coe_mul, NNReal.coe_mul,
    w417478 _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne'.symm)
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)⟩
def v718188 (a : w696799 (w921064 p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.w392085 (w164690 s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w936142 (W : v287062 a) (s) : w530770 (v718188 a z₀ s) (W.F (w924615 s)) = w530770 z₀ (W.f 0) ∧
    w530770 (v718188 a z₀ s) (W.F (w613539 s)) = w530770 z₀ (W.f 1) ∧
      w530770 (v718188 a z₀ s) (W.H (w953457 s)) = w530770 z₀ (W.h 1) := by
  have hF : ∀ i, W.F ((w164690 s).1 (e p i)) = a.w392085 (w164690 s) (W.f i) := fun i =>
    (W.w062493 _ _ (v107074 i)).symm
  have hH : W.H (w953457 s) = a.w392085 (w164690 s) (W.h 1) := by
    rw [W.w985462 _ _ (w689043 1), ← w308675 s]
  simp only [v718188, ← w971043 s, ← w037964 s, hF, hH, w696799.w392085, w314965, and_self]
def v010282 (B : w882689 X) (z₀ : M.F) : Prop :=
  ∀ δ, w530770 z₀ ((B.w740982 δ).f 1) = 0 ∧ w530770 z₀ ((B.w740982 δ).h 1) = 0
theorem v010282.w351979 (h : v010282 B z₀) : w199009 B (v718188 a z₀) := fun δ s =>
  ⟨(w936142 _ s).2.1.trans (h δ).1, (w936142 _ s).2.2.trans (h δ).2⟩
theorem v010282.w034045 (h : v010282 B z₀) (c ψ) : w119097 (v718188 a z₀) c (v750023.init (w627566 B)) ψ =
    (p + 1) * (w530770 z₀ ((B.w740982 ψ).f 0) - w087324 (B.w740982 ψ) (B.w740982 c)) := by
  have hs : ∀ s, w530770 ((v750023.init (w627566 B)).d.w392085 (v718188 a z₀ s))
      ((v750023.init (w627566 B)).d.w392085 (B.w740982 ψ).V) = w530770 z₀ ((B.w740982 ψ).f 0) := fun s =>
    (h.w351979.w554839 _ ψ s).trans (w936142 _ s).1
  rw [w119097, w211167, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, w612760, mul_sub]
theorem w014519 (c) : w730013 B (v718188 a z₀) c =
    ((p + 1) ^ 2 * w225675 z₀ ^ 2 - w980156 (v718188 a z₀) ^ 2) / 2 - p * w225675 ((B.w740982 c).f 0) ^ 2 := by
  rw [w730013, Finset.sum_congr rfl fun s _ => by rw [v718188, w696799.w392085, w438667], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, w612760]
  ring
variable [IsAlgClosed K] (hM : M.v296260 = 1) (h : v010282 B z₀)
include hM h
theorem v010282.w452053 (γ : w354910 (p := p)) : p * ((p + 1) * (w530770 z₀ ((B.w740982 γ).f 0) -
    w087324 (B.w740982 γ) (B.w740982 γ.v365686))) ≤ w730013 B (v718188 a z₀) γ.v365686 := by
  have hb := w627062 hM h.w351979 (w901206 γ) (ψ := γ.smul p) (fun μ hμ => w432833 γ μ hμ)
    (v750023.init (w627566 B))
  rwa [w872124, h.w034045, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : w030636 p B.m l) {E : ℝ}
  (hE : E ≤ w530770 z₀ ((B.w740982 (.const l)).f 0) - w087324 (B.w740982 (.const l)) (B.w740982 (w354910.const l).v365686))
  (hcap : w730013 B (v718188 a z₀) (w354910.const l).v365686 ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem v010282.w305471 {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε < p * l ∧ ∀ ψ : w354910 (p := p),
    (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ ε) → v475981 B (v718188 a z₀) (w354910.const l).v365686 ψ
      (p * ((p + 1) * E) + η * ε) := by
  have w000881 := w577270 hM h.w351979 (w901206 _) (w652736 := (w354910.const l).smul p)
    (fun μ hμ => w432833 _ μ hμ) (w077848 hl) hη
  obtain ⟨ε, hε, hε₀⟩ := (w000881.and (Ioo_mem_nhdsGT (show (0 : ℝ) < p * l by
    have := (Fact.out : p.Prime).pos; have := hl.1; positivity))).exists
  exact ⟨ε, hε₀.1, hε₀.2, fun ψ hψ σ => ((hε ψ fun μ hμ => by
    rw [v001901, NNReal.coe_mul, NNReal.coe_natCast]; exact hψ μ hμ) σ).trans (by linarith)⟩
private theorem v010282.v500185 : E = 0 := by
  by_contra w076856
  have w308160 : (0 : ℝ) < l := hl.1
  have hA : 0 < (p + 1) * |E| := by have := abs_pos.2 w076856; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.w305471 hM hl hcap (η := (p + 1) * |E| / (2 * l)) (by positivity)
  set τ : ℝ≥0 := ⟨ε / l, by positivity⟩
  have hτ : (τ : ℝ) * l = ε := div_mul_cancel₀ _ w308160.ne'
  have w546120 : τ ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact (div_le_iff₀ w308160).2 hεp.le
  have key : ∀ s : ℝ≥0, |(s : ℝ) - p| ≤ τ →
      s * ((p + 1) * E) ≤ p * ((p + 1) * E) + (p + 1) * |E| * τ / 2 :=
    fun s hs => by
    have h₁ := hb ((w354910.const l).smul s) (fun μ _ => by
      simp only [v001901, NNReal.coe_mul]
      change |(s : ℝ) * l - p * l| ≤ ε
      rw [← hτ, show (s : ℝ) * l - p * l = (s - p) * l by ring, abs_mul, abs_of_pos w308160]
      exact mul_le_mul_of_nonneg_right hs w308160.le) (v750023.init (w627566 B))
    rw [w872124, h.w034045, ← hτ] at h₁
    have e : (p + 1) * |E| / (2 * l) * (τ * l) = (p + 1) * |E| * τ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
      s.coe_nonneg]
  have h₁ := key (p + τ) (by simp)
  have h₂ := key (p - τ) (by rw [NNReal.coe_sub w546120]; simp)
  rw [NNReal.coe_sub w546120] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_pos hA (show (0 : ℝ) < τ from div_pos hε w308160)
  rcases abs_cases E with ⟨w745764, -⟩ | ⟨w745764, -⟩ <;> rw [w745764] at h₁ h₂ h₃ <;> nlinarith
theorem v010282.v700095 : E ≤ 0 := (h.v500185 hM hl hE hcap).le
theorem v010282.w542818 :
    0 ≤ w119097 (v718188 a z₀) (w354910.const l).v365686 (v750023.init (w627566 B)) (w354910.const l).v365686 := by
  set c := (w354910.const (p := p) l).v365686
  set N := w119097 (v718188 a z₀) c (v750023.init (w627566 B)) c
  by_contra! hN
  have w618899 : (0 : ℝ) < p * l := by have := (Fact.out : p.Prime).pos; have := hl.1; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.w305471 hM hl hcap (η := -N / (2 * (p * l)))
    (by have := neg_pos.2 hN; positivity)
  set τ : ℝ≥0 := ⟨ε / (p * l), by positivity⟩
  have hτ : (τ : ℝ) * (p * l) = ε := div_mul_cancel₀ _ w618899.ne'
  have hcle : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ : ℝ) ≤ p * l := fun μ hμ => by
    have h₁ := NNReal.coe_le_coe.2 (w432833 (w354910.const l) μ hμ).1
    rwa [v001901, NNReal.coe_mul, NNReal.coe_natCast] at h₁
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul τ).1 μ ≤ ((w354910.const (p := p) l).smul p).1 μ :=
    fun μ hμ => by
    have h₁ : (τ : ℝ) * c.1 μ ≤ p * l := by
      nlinarith [mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg]
    rwa [← NNReal.coe_le_coe, v001901, v001901, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
  have hs := w292791 B (w652736 := ((w354910.const l).smul p).v412161 (c.smul τ)) (ψ₁ := c.smul τ)
    (ψ := (w354910.const l).smul p) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm
  have h₁ := (hb (((w354910.const l).smul p).v412161 (c.smul τ)) fun μ hμ => by
    rw [v700665, NNReal.coe_sub (hle μ hμ), v001901, v001901, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change |(p : ℝ) * l - τ * c.1 μ - p * l| ≤ ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), ← hτ]
    exact mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg).v637389 hs
    (v750023.init (w627566 B))
  rw [w872124, w872124, h.w034045 c (w354910.const l), NNReal.coe_natCast, ← hτ] at h₁
  change _ ≤ _ + _ + τ * N at h₁
  have e : -N / (2 * (p * l)) * (τ * (p * l)) = -N * τ / 2 := by
    rw [div_mul_eq_mul_div, show -N * (τ * (p * l)) = -N * τ * (p * l) by ring,
      mul_div_mul_right _ _ w618899.ne']
  nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
    (Nat.cast_nonneg (α := ℝ) p), mul_pos (neg_pos.2 hN) (show (0 : ℝ) < τ from div_pos hε w618899)]
theorem v010282.w523586 : w225675 ((B.w740982 (w354910.const l).v365686).f 0) ^ 2 ≤
    w530770 z₀ ((B.w740982 (w354910.const l).v365686).f 0) ∧ E = 0 := by
  have hN := h.w542818 hM hl hE hcap
  rw [h.w034045, w087324, w206583] at hN
  exact ⟨by nlinarith [show (0 : ℝ) < p + 1 by positivity], h.v500185 hM hl hE hcap⟩
end w357961.w080701.w699014
