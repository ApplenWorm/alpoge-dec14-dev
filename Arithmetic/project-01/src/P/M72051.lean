import P.M32477
import P.M78914
import P.M66352

open MvPolynomial Set IsLocalRing

namespace w675311.D

theorem w863928 : w591775 → w992467 → w255632 := by
  intro o w592866 N n d a b K _ _ O I w097175 _ q D G hG e
  have hI := ((o.w727006 N n K I).1 d a b w097175).2.1
  have le : gen G ≤ I.comap (map O.subtype) := Ideal.span_le.2 (range_subset_iff.2 fun j => (hG j).1)
  have w237090 : v609327 I = I := by
    have e : I = v609327 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext w097175.cut
    exact (congrArg v609327 e).trans ((o.sat N K _).2.1.trans e.symm)
  obtain ⟨t, ht⟩ := v191352.w865349 ((o.gen N _ _ (w910061 (residue O) G)).2.1 (fun _ => D) fun j => (hG j).2.map _).1
  refine le_antisymm (fun f hf => Ideal.mem_comap.2 (w237090.le fun l => ?_)) fun f hf l => ⟨t, ?_⟩
  · obtain ⟨r, hr⟩ := hf l
    exact ⟨r, by simpa using Ideal.mem_comap.1 (le hr)⟩
  rw [← sum_homogeneousComponent f, Finset.mul_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨⟨W, hW⟩, -⟩ := w592866 N (t + i) K O I
  refine w456837.w920518 (Submodule.fg_span (finite_range W)) hW (fun g m => ⟨le m, ((o.gen N _ _ G).2.1 (fun _ => D) fun j => (hG j).2).1 g m _⟩) (fun g m => hI g m _)
    (fun g m => ((o.gen N _ _ G).2.2.2 _ (residue O)).1.le (ht _ (Nat.le_add_right t i) _ (e.ge ((o.sat N _ _).1 (Ideal.mem_map_of_mem _ ((hW g).1 m).1))) (((hW g).1 m).2.map _))) _
    ((hW _).2 ⟨?_, (isHomogeneous_X_pow l t).mul (homogeneousComponent_isHomogeneous i f)⟩)
  rw [map_mul, w456837.v926915]
  exact I.mul_mem_left _ (hI _ hf i)

end w675311.D
