import P.M88854

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w575336 : w251847 := by
  intro _ w222759 w302158 k K _ _ _ _ X s b hb z w r f hf
  have lin (J : ℕ × ℕ × ℕ) (w513829 : (J.1 : k) ∉ Set.range b) (f : Fin r → K) (hf : v359387 X w f) (a : Fin r → k) :
      w664351 X z J (∑ i, a i • f i) = ∑ i, a i * w664351 X z J (f i) := by
    obtain ⟨μ, hμ⟩ := w222759 k K X s b hb z J w w513829
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v359387.v509008 hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (v359387.v509008 hf i), smul_eq_mul]
  refine ⟨fun hz => ?_, fun J w513829 hd => ⟨?_, fun f' hf' h => hd ?_, fun φ hφ ψ hψ h => ?_⟩⟩
  · let C : Set (Fin r → k) := {c | ∃ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b ∧ c = fun i => w664351 X z J (f i)}
    have top : Submodule.span k C = ⊤ := by
      by_contra h
      obtain ⟨l, w702372, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
      have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
        (w302158 k K X s b hb z w hz _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v359387.v509008 hf i))
          fun J w513829 => by
            have := hl (Submodule.subset_span ⟨J, w513829, rfl⟩)
            rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
            rw [lin J w513829 f hf]
            exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
      exact w702372 (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
    have ex := Submodule.exists_fun_fin_finrank_span_eq k C
    rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
    obtain ⟨g, g1, -, g2⟩ := ex
    choose J w513829 hg using g1
    refine ⟨J, w513829, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
    convert g2 using 1
    exact funext fun j => (hg j).symm
  · refine ⟨_, v359387.mul hf (c := (Matrix.of fun i j => w664351 X z (J j) (f i))⁻¹) ?_, fun i j => ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hd
    · rw [lin _ (w513829 j) f hf, ← Matrix.one_apply, ← Matrix.nonsing_inv_mul _ hd.isUnit]
      rfl
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (hf'.2 ▸ v359387.v509008 hf i)
    have : (Matrix.of fun i j => w664351 X z (J j) (f i)) = Matrix.of g * Matrix.of fun i j => w664351 X z (J j) (f' i) := by
      ext i j
      rw [Matrix.of_apply, ← hg, lin _ (w513829 j) f' hf']
      rfl
    rw [this, Matrix.det_mul, h, mul_zero]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hφ)
    obtain ⟨a', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hψ)
    have : a - a' = 0 := Matrix.eq_zero_of_vecMul_eq_zero hd (by
      rw [Matrix.sub_vecMul, sub_eq_zero]
      exact funext fun j => (lin _ (w513829 j) f hf a).symm.trans ((h j).trans (lin _ (w513829 j) f hf a')))
    rw [sub_eq_zero.mp this]

end w439130.w893729.v999155
