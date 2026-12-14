module
public import P.M01450

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w751630

theorem w535097 {K : Type*} [Field K] {g : K[X]} (hg : g.Separable) (c : K) :
    (g.comp (X + C c)).Separable := by
  obtain ⟨a, b, h⟩ := (separable_def' g).1 hg
  refine (separable_def' _).2 ⟨a.comp (X + C c), b.comp (X + C c), ?_⟩
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  have h' := congrArg (fun p => p.comp (X + C c)) h
  simpa [add_comp, mul_comp] using h'

theorem w256537 (f : ℤ[X]) (S : Finset ℤ) :
    (w503104 f S).map (Int.castRingHom ℚ) =
      ∏ s ∈ S, (f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)) := by
  simp [w503104, Polynomial.map_prod, Polynomial.map_comp]

theorem w823773 {g : ℚ[X]} (hg : g ≠ 0) {c : ℚ} {z : ℂ}
    (hz : aeval z (g.comp (X + C c)) = 0) : z + (c : ℂ) ∈ (g.map (algebraMap ℚ ℂ)).roots := by
  rw [mem_roots_map hg, ← aeval_def]
  simpa [aeval_comp] using hz

def w801192 (g : ℚ[X]) : ℝ :=
  ∑ α ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ∑ β ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β - α‖

theorem w342966 {g : ℚ[X]} {α β : ℂ} (hα : α ∈ (g.map (algebraMap ℚ ℂ)).roots)
    (hβ : β ∈ (g.map (algebraMap ℚ ℂ)).roots) : ‖β - α‖ ≤ w801192 g := by
  classical
  unfold w801192
  calc ‖β - α‖ ≤ ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α‖ :=
        Finset.single_le_sum (f := fun β' => ‖β' - α‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.2 hβ)
    _ ≤ _ := Finset.single_le_sum
        (f := fun α' => ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.2 hα)

theorem w373044 {g : ℚ[X]} (hg : g ≠ 0) {s t : ℤ} (hst : w801192 g < |(s : ℝ) - t|) :
    IsCoprime (g.comp (X + C (s : ℚ))) (g.comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  have hle := w342966 (w823773 hg h.1) (w823773 hg h.2)
  have e : (z + (((t : ℚ)) : ℂ)) - (z + (((s : ℚ)) : ℂ)) = ((t - s : ℤ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_intCast, Int.cast_sub, abs_sub_comm] at hle
  linarith

end w751630

theorem w890294 : w751630 := by
  unfold w751630
  intro f hf
  refine ⟨⌈w751630.w801192 (f.map (Int.castRingHom ℚ))⌉₊, fun S hS => ?_⟩
  rw [w751630.w256537]
  refine separable_prod' (fun s hs t ht w713276 => ?_)
    (fun s _ => w751630.w535097 hf _)
  refine w751630.w373044 hf.ne_zero ?_
  have h := hS s hs t ht w713276
  have h' : ((⌈w751630.w801192 (f.map (Int.castRingHom ℚ))⌉₊ : ℕ) : ℝ) < |(s : ℝ) - t| := by
    exact_mod_cast h
  exact (Nat.le_ceil _).trans_lt h'

end w439130.w859866
