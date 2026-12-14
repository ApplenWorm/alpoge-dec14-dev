import P.M32477
import P.M66281
import P.M49583

set_option autoImplicit false
open MvPolynomial w341306 w675311.B w675311.B.w222120

namespace w675311.D

theorem v511044.up {N D : ℕ} {K J : Type} [Field K] [Fintype J] {O : ValuationSubring K} {I : Ideal (v288669 N K)} {G : J → v288669 N O}
    (h : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous D) : w699860 D I (w910061 O.subtype G) := fun f => by
  have a := fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨fun m => (Submodule.span_le (p := I.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K D)).2
    (Set.range_subset_iff.2 fun j => ⟨(a j).1, (a j).2.map _⟩) m, fun m => ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) f.coeffs
  obtain ⟨f₀, e⟩ := w675311.E.w047685.lift O.subtype (p := C (b.1 : K) * f) fun α => by
    rw [coeff_C_mul]
    by_cases z : f.coeff α = 0
    · exact ⟨0, by rw [z, mul_zero, map_zero]⟩
    · exact hb _ (coeff_mem_coeffs α z)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 ((h f₀).2 ⟨by rw [e]; exact I.mul_mem_left _ m.1,
    .of_map O.subtype_injective (by rw [e]; exact m.2.C_mul _)⟩)
  rw [← Submodule.smul_mem_iff _ (show (b.1 : K) ≠ 0 from fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)), smul_eq_C_mul, ← e, ← hc, map_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem w255165 : w211197 → w992467 → w533473 → w556502 := by
  intro o w592866 ⟨w673381, _, w293067⟩ N n d
  have k := o.tov119115.tow566127.tow696729
  obtain ⟨w577489, w293067⟩ := w293067 (N + d)
  generalize w673381 (N + d) = D at w577489 w293067
  refine ⟨D, (w276638 N D).card, fun K _ _ T I ⟨w942729, cut, gt, red⟩ => ?_⟩
  have m₀ : w887255 n d 0 0 I := ⟨cut, w942729.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (w942729.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.w727006 N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans w577489)
  refine ⟨fun g G h => ?_, fun O t => ?_⟩
  · obtain ⟨e, -, f, pr⟩ := w047973 k o.w891976 ((k.w298628 N n 0 0 K I g).2 D m₁) (G := G) (fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩))
      fun f p => w395834 ((h f).2 p)
    obtain ⟨R, _, _, x, w583643, w627172, ge⟩ := o.w181810 N n D K _ _ f (pr _)
    exact ⟨e, f, R, _, _, x, w583643, w627172, ge, gt R _ (w511031 k e w583643)⟩
  · obtain ⟨g, h⟩ := red O t
    obtain ⟨G, e⟩ := (w592866 N D K O (move g I)).1
    exact ⟨g, _, v511044.up e, G, rfl, (w293067 N n d 0 0 K O _ le_rfl ((k.w298628 N n 0 0 K I g).2 d m₀) h _ G e).1⟩

end w675311.D
