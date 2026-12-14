import P.M82316
import P.M33241
import P.M32220

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w830022 (hC : w325526) (x : w877358 k F) {u : F} (h : x.v494659 1 u) (n : ℕ) : x.v494659 n (u ^ n) := by
  induction n with
  | zero => simpa using x.w133803 hC.w041664 1
  | succ n ih => simpa [pow_succ] using x.w058150 hC.w633397 ih h

theorem w020894 (hC : w325526) (x : w877358 k F) {u : F} (hu : u ≠ 0) : ¬x.v494659 0 u⁻¹ ↔ x.v494659 1 u := by
  rw [x.w428718 (inv_ne_zero hu), x.w428718 hu, x.w926864 hC.w633397 hu]
  omega

theorem w050846 (hC : w325526) {u a : F} (hu : u ≠ 0) (ha : ∀ x : w877358 k F, x.v494659 0 u⁻¹ → x.v494659 0 a) :
    ∃ n : ℕ, ∀ x : w877358 k F, x.v494659 0 u → x.v494659 0 (a * u ^ n) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun x _ => Or.inl (by simp [a0])⟩
  refine ⟨(hC.w907986 k F a a0).toFinset.sup fun x => (-x.v121985 a).toNat, fun x hx => ?_⟩
  by_cases h : x.v494659 0 a
  · simpa using x.w058150 hC.w633397 h (x.w433400 hC hx _)
  · have h1 := Finset.le_sup (f := fun x : w877358 k F => (-x.v121985 a).toNat)
      ((hC.w907986 k F a a0).mem_toFinset.2 fun h0 => h (Or.inr h0.ge))
    refine x.w826404 ?_ (x.w058150 hC.w633397 (Or.inr le_rfl)
      (w830022 hC x ((w020894 hC x hu).1 fun hh => h (ha x hh)) _))
    omega

theorem w263539 (hC : w325526) (x : w877358 k F) (f : F) (l : k) :
    x.v494659 1 (f - algebraMap k F l) ↔ x.v494659 0 f ∧ x.val f = l := by
  refine ⟨fun h1 => ?_, fun h => h.2 ▸ x.w424189 hC h.1⟩
  have h2 : x.v494659 0 f := by
    simpa using hC.w252861 _ _ x 0 _ _ (x.w826404 (by norm_num) h1) (x.w133803 hC.w041664 l)
  have h3 := (x.v089108 hC (x.w826404 (by norm_num) h1)).2 h1
  rw [x.v701206 hC h2 (x.w133803 hC.w041664 l), x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526] at h3
  exact ⟨h2, sub_eq_zero.1 h3⟩

theorem w052087 (hC : w325526) (x : w877358 k F) (f : F) (l : k) : x.v494659 0 (f - algebraMap k F l) ↔ x.v494659 0 f :=
  ⟨fun h => by simpa using hC.w252861 _ _ x 0 _ _ h (x.w133803 hC.w041664 l),
    fun h => x.w305260 hC.w633397 hC.w252861 h (x.w133803 hC.w041664 l)⟩

theorem w746812 (hC : w325526) (x : w877358 k F) {f g : F} (hf : f ≠ 0) (n : ℕ) (h1 : x.v494659 0 f → x.v494659 0 g)
    (h2 : x.v494659 0 f⁻¹ → x.v494659 0 (g * f⁻¹ ^ n)) : x.v494659 0 (f ^ (n + 1) + g) ↔ x.v494659 0 f := by
  refine ⟨fun h => by_contra fun hn => hn ?_, fun h => hC.w252861 _ _ x 0 _ _ (x.w433400 hC h _) (h1 h)⟩
  have h3 : x.v494659 0 f⁻¹ := x.w826404 (by norm_num) ((w020894 hC x (inv_ne_zero hf)).1 (by rwa [inv_inv]))
  have := x.w305260 hC.w633397 hC.w252861 (x.w058150 hC.w633397 h (x.w433400 hC h3 n)) (h2 h3)
  rw [add_zero] at this
  convert this using 1
  rw [inv_pow]
  field_simp
  ring

end w439130.w902588.w984841
