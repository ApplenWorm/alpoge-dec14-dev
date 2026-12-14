import P.M82975
import P.M98716
set_option autoImplicit false

namespace w341306
open NumberField Module w341306.w693945

theorem w533254 : w625984 → w945519 → w187995 → w510727 → v633830 := by
  intro w281353 w271599 w627172 ta n r
  obtain ⟨c, hc⟩ := w271599 n r
  refine ⟨2 * c * r * r, fun K L _ _ _ _ _ w670872 g b N B hr w277002 w314287 co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨γ, hγ⟩ := hc K L g hr
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [w932147, w707494, Algebra.trace_trace] at k
  have w287158 : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j, (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := w405995 fun m => (w281353.1 L N (g.val l m) w314287).1 fun O o => (hO O o l m).1
    have a := w042574 (algebraMap K L) (w627172 K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [w979631 (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (w042574 _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans (w979631 (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (w281353.1 L N _ w314287).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := w443571 (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b)) (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos w314287).ne')
    (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 w277002.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L), mul_assoc (discr K : L)]
  refine ⟨(w627172 L _ fun z hz => ?_).2 N w670872 fun O o => ?_, fun e => size e _ hr (ta L _ _ (fun z A hz => ?_) e)⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun σ _ => w042574 (σ : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (w526726 _)).mul (co σ.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (w287158 O o l j)
  · exact ((k z i j).2 _ fun e m => v447657 hr hz (fun σ => (co σ.symm i m).2) e).trans_eq (by ring)
end w341306
