module
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field.w696189.w098341.w486722.w431407
open w357961

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w289911 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.v968609 S) :
    (∀ q : v921748 L, (h.w683382 q).v918804 t S ≠ ∞) ∧ ∀ s : Finset (v921748 L),
      ∑ q ∈ s, ((h.w683382 q).v918804 t S).toReal * h.w866283 q ≤ h.A.v918804 (v675756 h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.v968609 (h.e κ S) := h.w918207 S hS
  have w667136 : h.A.w752167 (v675756 h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have w045833 : ∀ P : Nat.Primes, h.A.w546686 P (v675756 h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    v746865.w892656 P w667136
  have w713276 : ∀ q : v921748 L, (h.w683382 q).v918804 t S ≠ ∞ := by
    intro q
    have hs := h.w981906 q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (w045833 _) hs
  refine ⟨w713276, fun s => ?_⟩
  set T := s.image fun p : v921748 L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.w683382 q).v918804 t S).toReal ≤
      h.A.w884184 P (v675756 h.ω t) (h.e κ S) := by
    intro P
    have hs := h.w981906 P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [v746865.w868590, ← ENNReal.toReal_sum (fun q _ => w713276 q)]
    exact ENNReal.toReal_mono (w045833 P) hs
  have w463900 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have w423081 : ∑ q ∈ s, ((h.w683382 q).v918804 t S).toReal * h.w866283 q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.w683382 q).v918804 t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : v921748 L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have w681560 := (Finset.mem_filter.1 hq).2
    simp only [Ext.w866283, w681560]
    ring
  rw [w423081]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.w683382 q).v918804 t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.w884184 P (v675756 h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (w463900 P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.w884184 P (v675756 h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (w463900 P)
          (by rw [v746865.w868590]; exact ENNReal.toReal_nonneg)) (v746865.w337974 w667136)
    _ = h.A.v918804 (v675756 h.ω t) (h.e κ S) := rfl

end w883580.Field.w696189.w098341.w486722.w431407
