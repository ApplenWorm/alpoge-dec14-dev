import P.M43977
import P.M53432
import P.M43201
import P.M43784

set_option autoImplicit false
namespace w803620.w953447
open MvPolynomial

theorem v957874 {k ι : Type} [Field k] [Fintype ι] (g : ι → k) : (∑ i, C (g i) * X i : MvPolynomial ι k).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

theorem v957260 : w803620.w969794 := by
  classical
  intro k _ _ _ N δ
  choose c hc using fun n => w180686.w373349 (k := k) (ι := Fin N) (σ := Empty) (κ := Fin n) (w056723.w911246.w375114 w056723.w583571.w245612) (δ + 1)
  refine ⟨(Finset.range (N + 1)).sup c + 1, ?_⟩
  rintro _ ⟨T, hT, rfl⟩ L _ _ ξ hξ n y hy dep
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hy i)
  by_cases l : n ≤ N
  · let f : Fin n → MvPolynomial (Fin N) k := fun i => ∑ j, C (a i j) * X j
    have e1 : ∀ P : MvPolynomial (Fin n) k, aeval y P = aeval ξ (aeval f P) := fun P => by
      refine Eq.trans ?_ (comp_aeval_apply f (aeval ξ : MvPolynomial (Fin N) k →ₐ[k] L) P).symm
      refine congrArg (fun u => aeval u P) (_root_.funext fun i => ?_)
      rw [← ha i]
      simp only [f, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
    have e2 : ∀ (x : Fin N → k) (s : Empty → k) i, eval (Sum.elim x s) (rename Sum.inl (f i)) = eval x (f i) := fun x s i => eval_rename _ _ _
    have b := hc n {x | ∀ A ∈ T, eval x A = 0} 1 (fun i => rename Sum.inl (f i))
      (fun x hx A m => hx A ((hT A m).trans (Nat.le_succ δ)) fun z q => q A m) (by simp)
      fun i => (totalDegree_rename_le _ _).trans ((v957874 _).trans (Nat.le_add_left 1 δ))
    have w694113 : ∀ P : MvPolynomial (Fin n) k, aeval y P = 0 ↔ ∀ z ∈ {z | ∃ x ∈ {x | ∀ A ∈ T, eval x A = 0}, ∃ s : Empty → k,
        eval (Sum.elim x s) (1 : MvPolynomial (Fin N ⊕ Empty) k) ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (rename Sum.inl (f j))}, eval z P = 0 := fun P => by
      rw [e1, hξ]
      simp only [w180686.ev, e2]
      refine ⟨?_, fun h x m => h _ ⟨x, m, 0, by simp, rfl⟩⟩
      rintro h _ ⟨x, m, s, -, rfl⟩
      exact h x m
    by_contra no
    refine dep (algebraicIndependent_iff.2 fun P hP => MvPolynomial.funext fun z => ?_)
    rw [map_zero]
    refine b z (fun Q w087246 w105579 => ?_) P ((w694113 P).1 hP)
    have q : Q = 0 := not_not.1 fun q0 => no ⟨Q, q0, w087246.trans ((Finset.le_sup (f := c) (Finset.mem_range.2 (Nat.lt_succ_of_le l))).trans (Nat.le_succ _)), (w694113 Q).2 w105579⟩
    rw [q, map_zero]
  · obtain ⟨g, g1, i, g2⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent k a => l (by simpa using h.fintype_card_le_finrank)
    refine ⟨∑ i, C (g i) * X i, fun z => g2 ?_, (v957874 g).trans (Nat.le_add_left 1 _), ?_⟩
    · have := congrArg (eval (Pi.single i (1 : k))) z
      simpa [Pi.single_apply] using this
    · have e : ∀ j, ∑ i, g i * a i j = 0 := fun j => by simpa using congrFun g1 j
      simp only [map_sum, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, ← ha, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, e, zero_smul, Finset.sum_const_zero]

end w803620.w953447
