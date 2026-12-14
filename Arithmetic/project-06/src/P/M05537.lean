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
theorem w162161 {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ w354910.w747087 p t μ ∧ w354910.w747087 p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [w354910.w747087, ite_eq_right ht.ne']
  constructor <;> linarith
theorem w417478 (γ : w354910 (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.v365686.1 μ : ℝ) = w354910.w747087 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [w354910.w747087]
  split_ifs <;> positivity
theorem w901206 (γ : w354910 (p := p)) : w002555 γ.v365686 := fun μ hμ => by
  have h := w417478 γ hμ
  rw [w354910.w747087] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem w432833 (γ : w354910 (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.v365686.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.v365686.1 μ := by
  rw [v001901]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.v365686.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [w417478 γ hμ, h, w354910.w747087]; simp)
    simp [h, h₀]
  · have h₁ := w162161 (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← w417478 γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end w420059

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} {B : w882689 X}
theorem w077848 {l : ℝ≥0} (hl : w030636 p B.m l) : ∀ᵐ μ ∂B.m,
    (w354910.const (p := p) l).v365686.1 μ < ((w354910.const (p := p) l).smul p).1 μ ∧
      ((w354910.const (p := p) l).smul p).1 μ < p * (w354910.const (p := p) l).v365686.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [w891040 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ w713276
  have h₁ := w162161 (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := w417478 (w354910.const (p := p) l) hμ
  change _ = w354910.w747087 p l μ at h₂
  have h₃ : (l : ℝ) < (w354910.const (p := p) l).v365686.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm w713276)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def v718188 (a : w696799 (w921064 p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.w392085 (w164690 s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w936142 (W : v287062 a) (s) : w530770 (v718188 a z₀ s) (W.F (w924615 s)) = w530770 z₀ (W.f 0) ∧
    w530770 (v718188 a z₀ s) (W.F (w613539 s)) = w530770 z₀ (W.f 1) ∧ w530770 (v718188 a z₀ s) (W.H (w953457 s)) = w530770 z₀ (W.h 1) := by
  rw [← w971043, ← w037964, ← w308675, ← W.w062493 _ _ (v107074 0), ← W.w062493 _ _ (v107074 1),
    ← W.w985462 _ _ (w689043 1)]
  exact ⟨w314965 _ _ _ _, w314965 _ _ _ _, w314965 _ _ _ _⟩
def v010282 (B : w882689 X) (z₀ : M.F) : Prop := ∀ δ, w530770 z₀ ((B.w740982 δ).f 1) = 0 ∧ w530770 z₀ ((B.w740982 δ).h 1) = 0
theorem v010282.w351979 (h : v010282 B z₀) : w199009 B (v718188 a z₀) := fun δ s =>
  ⟨(w936142 _ s).2.1.trans (h δ).1, (w936142 _ s).2.2.trans (h δ).2⟩
theorem v010282.w034045 (h : v010282 B z₀) (c ψ) : w119097 (v718188 a z₀) c (v750023.init (w627566 B)) ψ =
    (p + 1) * (w530770 z₀ ((B.w740982 ψ).f 0) - w087324 (B.w740982 ψ) (B.w740982 c)) := by
  have h₁ := fun s => h.w351979.w554839 (v750023.init (w627566 B)) ψ s
  have h₂ : ∀ s, w530770 ((v750023.init (w627566 B)).d.w392085 (v718188 a z₀ s))
      ((v750023.init (w627566 B)).d.w392085 ((B.w740982 ψ).F (w924615 s))) = w530770 z₀ ((B.w740982 ψ).f 0) := fun s => by
    rw [v750023.w288473, v750023.w288473]
    exact (w936142 (B.w740982 ψ) s).1
  rw [w119097, w211167, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, w612760, mul_sub]
theorem w014519 (c) : w730013 B (v718188 a z₀) c =
    ((p + 1) ^ 2 * w225675 z₀ ^ 2 - w980156 (v718188 a z₀) ^ 2) / 2 - p * w225675 ((B.w740982 c).f 0) ^ 2 := by
  have h : ∀ s, w225675 (v718188 a z₀ s) = w225675 z₀ := fun s => w438667 _ (a.w553964 _ Unit) _
  simp only [w730013, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w612760]
  ring

variable [IsAlgClosed K] (hM : M.v296260 = 1) (h : v010282 B z₀)
include hM h
theorem v010282.w452053 (γ : w354910 (p := p)) :
    p * ((p + 1) * (w530770 z₀ ((B.w740982 γ).f 0) - w087324 (B.w740982 γ) (B.w740982 γ.v365686))) ≤ w730013 B (v718188 a z₀) γ.v365686 := by
  have h₁ := w627062 hM h.w351979 (w901206 γ) (w432833 γ) (v750023.init (w627566 B))
  rwa [w872124, h.w034045, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : w030636 p B.m l) {E : ℝ}
  (hE : E ≤ w530770 z₀ ((B.w740982 (.const l)).f 0) - w087324 (B.w740982 (.const l)) (B.w740982 (w354910.const l).v365686))
  (hcap : w730013 B (v718188 a z₀) (w354910.const l).v365686 ≤ p * ((p + 1) * E))
include hl hE hcap
theorem v010282.v700095 : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((w577270 hM h.w351979 (w901206 _) (w432833 (.const l)) (w077848 hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have w326185 : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((w354910.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [w326185]; ring, abs_of_pos hε₀]) (v750023.init (w627566 B))
  rw [w872124, h.w034045, show η / l * ε = t * η by rw [w326185]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem v010282.w542818 :
    0 ≤ w119097 (v718188 a z₀) (w354910.const l).v365686 (v750023.init (w627566 B)) (w354910.const l).v365686 := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((w577270 hM h.w351979 (w901206 _) (w432833 (.const l)) (w077848 hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have w326185 : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (w354910.const (p := p) l).v365686 with hc
  set w652736 := (w354910.const (p := p) l).smul p with w807459
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ w652736.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (w432833 _ μ hμ).1
  have h₁ := (hε (w652736.v412161 (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (w432833 _ μ hμ).1
    rw [v700665, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, v001901, NNReal.coe_mul,
      abs_of_nonneg (by positivity), w326185]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).v637389
    (w292791 B (ψ := w652736) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (v750023.init (w627566 B))
  rw [w807459, w872124, w872124, h.w034045 _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [w326185, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem v010282.w523586 :
    w225675 ((B.w740982 (w354910.const l).v365686).f 0) ^ 2 ≤ w530770 z₀ ((B.w740982 (w354910.const l).v365686).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.w542818 hM hl hE hcap
  have h₂ := w627062 hM h.w351979 (w901206 (.const l)) (ψ := (w354910.const l).v365686)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (v750023.init (w627566 B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.w034045, w087324, w206583] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.v700095 hM hl hE hcap) h₃⟩

end w357961.w080701.w699014
