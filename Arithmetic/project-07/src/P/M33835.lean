module
public import P.M29572

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial

namespace w905655

theorem w499287 (G : ℚ[X][X]) (s t : ℚ) :
    G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ) s) t = G.evalEval s t := by
  rw [show G.evalEval s t = evalRingHom s (G.eval₂ (RingHom.id _) (C t)) from rfl, hom_eval₂, coe_evalRingHom,
    eval_C]
  congr 1

theorem w947935 {G : ℚ[X][X]} (hG : w480661 G) : G ≠ 0 := by
  rintro rfl
  exact hG.ne_zero (Polynomial.map_zero _)

def w828854 (a b : ℤ) (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1 - a, p.2 - b]

theorem w132761 (a b : ℤ) : Function.Injective (w828854 a b) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [w828854, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

end w905655

open w905655 in
theorem w797276 : w905655 := by
  intro V bound w377421 w339635 w097043 w625391 w428578 w420818 w815428 w005524 r g w840286
    hg G a b N hG w795580 ⟨e, he, w675291⟩ hN
  have hrhs : (0 : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  by_cases hfin : (w337788 G a b N).Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hrhs
  set G₁ := shift G (a : ℚ) (b : ℚ) with hG₁
  have w358740 : w480661 G₁ := w097043 G a b hG
  have w562432 : w782387 G₁ e := w625391 G a b e w675291
  have w505780 : w384671 G₁ r := w339635 G a b r w795580
  have w646684 := hfin.image (w828854 a b)
  have hcard : (w337788 G a b N).ncard = w646684.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ w646684, Set.ncard_image_of_injective _ (w132761 a b)]
  rw [hcard]
  refine bound g 2 hg N hN {w987627 G₁} w646684.toFinset ?_ ?_ ?_
  · intro F hF
    rw [Set.mem_singleton_iff.mp hF]
    exact (w420818 G₁ r w505780).trans w840286
  · exact w815428 G₁ (w947935 w358740)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p, ⟨hpa, w308790, hpb, w014478, hp0⟩, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · show |((p.1 - a : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.1 - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpa
        rw [abs_of_nonneg this]
        exact w308790
      · show |((p.2 - b : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.2 - b : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpb
        rw [abs_of_nonneg this]
        exact w014478
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF]
      have w167635 : (fun i => ((w828854 a b p i : ℤ) : ℚ)) = ![((p.1 - a : ℤ) : ℚ), ((p.2 - b : ℤ) : ℚ)] := by
        funext i
        fin_cases i <;> rfl
      rw [w167635, w428578 ℚ G₁, w499287, hG₁, w377421]
      push_cast
      simpa using hp0
    · rintro ⟨q, ⟨i, hi⟩, -, hq⟩
      have w190203 : MvPolynomial.aeval q (w987627 G₁) = 0 := hq _ (Set.mem_singleton _)
      have hqv : q = ![q 0, q 1] := by
        funext j
        fin_cases j <;> rfl
      rw [hqv, w428578 ℚ[X] G₁] at w190203
      obtain ⟨h0, h1⟩ := w005524 G₁ e (q 0) (q 1) w358740 w562432 he w190203
      fin_cases i
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp hi)
      · exact absurd h1 (Nat.pos_iff_ne_zero.mp hi)

end w439130.w979832.w569116
