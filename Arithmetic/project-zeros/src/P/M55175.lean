module

public import P.M44995
public import P.M56694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 v287062 w856741
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem w354910.v554432 (γ : w354910 (p := p)) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have on : ∀ᵐ μ ∂m, μ ∈ Set.Ico (1 : ℝ) p := h
  exact .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C
    (on.mono fun μ hμ => by rw [Real.norm_eq_abs, NNReal.abs_eq]; exact hC ⟨μ, hμ, rfl⟩)

variable {M : w322504.{0} K} {a : w696799 (w921064 p) M}
theorem v287062.v874542.w387022 {X Y : v287062 a} (h : v874542 X Y) (s) :
    dist (X.w803705 s) (Y.w803705 s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  simp only [v758105, w220196, h.w236224]; ring

namespace w882689
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : v287062 a}
  (B : w882689 X)
def w164234 (γ γ' : w354910 (p := p)) (s t : OnePoint (ZMod p)) : M.F :=
  (B.w740982 γ).w803705 s ⊞₂ (B.w740982 γ').w803705 t
variable {s t u : OnePoint (ZMod p)}
theorem w506379 (γ δ : w354910) (s) :
    (B.w740982 (γ.add δ)).w803705 s = (B.w740982 γ).w803705 s ⊞₂ (B.w740982 δ).w803705 s :=
  (B.add γ δ (γ.add δ) fun _ => rfl).w803705 s
theorem w789660 (c : ℝ≥0) (γ : w354910) (s) : (B.w740982 (γ.smul c)).w803705 s = c • (B.w740982 γ).w803705 s :=
  ((B.smul c γ (γ.smul c) fun _ => rfl).w803705 s).trans (v287062.w789660 c _ s)
theorem w879030 (γ : w354910) (s t) : B.w164234 γ (.const 0) s t = (B.w740982 γ).w803705 s := by
  simp only [w164234, (B.w721083 0).w803705 t, v287062.w789660, w903466.v720974, w360789]
theorem w268092 (γ γ' : w354910) (s t) : B.w164234 γ' γ s t = B.w164234 γ γ' t s := w661912 _ _
theorem w074981 (c : ℝ≥0) (γ γ' : w354910) (s t) :
    B.w164234 (γ.smul c) (γ'.smul c) s t = c • B.w164234 γ γ' s t := by
  simp only [w164234, w789660, w658576]
theorem w266905 (h : s ≠ t) (γ γ' δ δ' : w354910) :
    B.w164234 (γ.add δ) (γ'.add δ') s t = B.w164234 γ γ' s t ⊞₂ B.w164234 δ δ' s t := by
  have c := B.v670676
  simp only [w164234, w506379]
  exact w478944.w593003 ((B.w740982 δ).w447189 h) ((B.w740982 δ').w447189 h.symm) (w623530 (c γ δ) h)
    (w901073 (c γ' δ) h) (w901073 (c γ δ') h.symm) (w623530 (c γ' δ') h.symm)
    (w901073 (c δ δ') h.symm)
private theorem w280681 (h : s ≠ t) (γ γ' δ' : w354910) :
    B.w164234 γ γ' s t ⊞₂ ((B.w740982 δ').w803705 s ⊞₂ (B.w740982 γ').w803705 s) = (B.w740982 (γ.add δ')).w803705 s := by
  have c := B.v670676
  rw [w506379, w164234]
  exact w478944.w865593 ((B.w740982 γ').w447189 h.symm) (w901073 (c γ γ') h.symm)
    (w901073 (c δ' γ') h.symm)
theorem w549603 (h : s ≠ t) (γ γ' δ δ' : w354910) : dist (B.w164234 γ γ' s t) (B.w164234 δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  set N := B.w740982 (δ'.add γ')
  have w224517 := N.w447189 h
  have par : ∀ η η', w478944 (N.w803705 s) (N.w803705 t) (B.w164234 η η' s t) := fun η η' =>
    w478944.box w224517 (w623530 (B.v670676 _ _) h) (w901073 (B.v670676 _ _) h)
  have e := w478944.w933315 w224517 (par γ γ') (par δ δ')
  rw [w506379, B.w280681 h, w661912 ((B.w740982 δ').w803705 s), B.w280681 h] at e
  rw [← e, (B.v670676 _ _).w387022, (B.w375710 _ _).1]
  congr 2 with μ
  simp only [w354910.add, NNReal.coe_add]
  ring
theorem w929681 (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m) {γ γ' δ δ' : w354910} {ε : ℝ} (hε : 0 < ε)
    (w305471 : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.w164234 γ γ' s t) (B.w164234 δ δ' s t) < ε := by
  have int := (((γ.v554432 hm).sub (γ'.v554432 hm)).sub ((δ.v554432 hm).sub (δ'.v554432 hm))).integrable_sq
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _) int
  simp only [Pi.sub_apply] at mono
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1
    (by rw [B.w549603 h]; linarith [sq_nonneg ε])
theorem w989869 (h : s ≠ t) {γ γ' δ δ' : w354910} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.w164234 γ γ' s t = B.w164234 δ δ' s t := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, B.w549603 h, div_eq_zero_iff]
  refine .inl (integral_eq_zero_of_ae (.of_forall fun μ => ?_))
  have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero]
  linarith
theorem w631221 (hst : s ≠ t) (w905690 : s ≠ u) (htu : t ≠ u) (γ γ' : w354910) :
    B.w164234 γ γ' s t ⊞₂ B.w164234 γ γ' s u = (2 : ℝ≥0) • (B.w740982 (γ.v412161 γ')).w803705 s := by
  set P := B.w740982 (γ.v412161 γ')
  set N := B.w740982 (γ'.v412161 γ)
  have e : ∀ μ, γ.1 μ + (γ'.v412161 γ).1 μ = (γ.v412161 γ').1 μ + γ'.1 μ := fun μ =>
    add_tsub_eq_max.trans tsub_add_eq_max.symm
  have w775305 : w087324 P N = 0 := by
    rw [B.w360990]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : w478944 (N.w803705 t) (N.w803705 u) (P.w803705 s) := by
    show w530770 _ _ + w530770 _ _ = 0
    rw [(B.v670676 _ _).w069370 w775305, (B.v670676 _ _).w069370 w775305, add_zero]
  rw [B.w989869 hst e, B.w989869 w905690 e, w164234, w164234,
    w478944.w865593 (N.w447189 htu) par par, ← one_add_one_eq_two, ← w224828,
    _root_.one_smul]
end w882689

end w357961.w080701
