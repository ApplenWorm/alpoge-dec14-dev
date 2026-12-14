import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w641329 : w079896 := by
  intro hC w315744 hN hL hK w962639 k F _ _ _ _ X hg Q E i hE s hs hs0 P' P hP
  obtain ⟨hs1, w344415⟩ := Submodule.mem_inf.1 hs
  obtain ⟨r, u, q, hu, hq, w281942, w880555, rfl⟩ := hN k F F (w169090 k E) (w169090 k E) _ hs1
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hs0
    · exact h
  have w190203 : ∀ l, q l ≠ 0 := fun l => hq.ne_zero l
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.exists_min_image Finset.univ (fun l => P.v121985 (q l)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set e := P.v121985 (q l₀) with he
  have w159613 : ∀ l, e ≤ P.v121985 (q l) := fun l => hl₀ l (Finset.mem_univ _)
  obtain ⟨-, -, w136233⟩ := (hK k F X hg Q).1 P' P hP
  have hM := hC.w633397
  have w578119 : ∀ f, P.v494659 0 f → P'.v494659 0 (Q.j f) := by
    intro f hf
    by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [hP f]; exact (P.w428718 h0).1 hf
  have w717114 : ∀ f, f ≠ 0 → Q.j f ≠ 0 := fun f h0 h => h0 (Q.j.toRingHom.injective (by simpa using h))
  set t := P.v901826 with w709570
  have ht : P.v121985 t = 1 := P.w768506 hC.w477299
  have w846707 : t ≠ 0 := P.w211839 hC.w477299
  set q' : Fin r → F := fun l => q l * t ^ (-e) with w067381
  have w944487 : ∀ l, q' l ≠ 0 := fun l => mul_ne_zero (w190203 l) (zpow_ne_zero _ w846707)
  have w459231 : ∀ l, P.v121985 (q' l) = P.v121985 (q l) - e := fun l => by
    show P.v121985 (q l * t ^ (-e)) = _
    rw [hM k F P _ _ (w190203 l) (zpow_ne_zero _ w846707), P.w674486 hM w846707, ht]; ring
  have w532912 : ∀ l, P.v494659 0 (q' l) := fun l => (P.w428718 (w944487 l)).2 (by rw [w459231]; linarith [w159613 l])
  have w985840 : ∀ l, q l = q' l * t ^ e := fun l => by
    rw [w067381, mul_assoc, ← zpow_add₀ w846707, neg_add_cancel, zpow_zero, mul_one]
  set c : Fin r → k := fun l => P.val (q' l) with w839225
  have hc0 : c l₀ ≠ 0 := by
    intro h
    have := P.w086193 hC.w701526 (w532912 l₀)
    rw [show P.val (q' l₀) = 0 from h, map_zero, sub_zero, P.w428718 (w944487 l₀), w459231] at this
    omega
  set w : Q.G := ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) * Q.j (q' l) with w381514
  have w867660 : Q.ι (∑ l, u l ⊗ₜ[k] q l) = Q.j t ^ e * w := by
    rw [w381514, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [v398232.w457691, w985840 l, map_mul, map_zpow₀]
    ring
  have w416062 : P'.v494659 0 w := P'.w479887 hC.w252861 _ 0 _ fun l _ => by
    simpa using P'.w058150 hM (P'.w133803 hC.w041664 _) (w578119 _ (w532912 l))
  have w559861 : P'.val w = Q.i (∑ l, c l • u l) := by
    rw [map_sum]
    apply P'.v994837 hM hC.w252861 hC.w041664 hC.w701526
    have e1 : w - algebraMap Q.Φ Q.G (∑ l, Q.i (c l • u l)) = ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) *
        (Q.j (q' l) - algebraMap Q.Φ Q.G (P'.val (Q.j (q' l)))) := by
      rw [w381514, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [w136233 _ (w532912 l), map_smul, Algebra.smul_def, w839225]
      simp only [map_mul, mul_sub]
      ring
    rw [e1]
    refine P'.w479887 hC.w252861 _ 1 _ fun l _ => ?_
    simpa using P'.w058150 hM (P'.w133803 hC.w041664 _) (P'.w086193 hC.w701526 (w578119 _ (w532912 l)))
  have w961853 : P'.val w ≠ 0 := by
    rw [w559861]
    intro h
    have h2 : ∑ l, c l • u l = 0 := Q.i.toRingHom.injective (by simpa using h)
    exact hc0 (Fintype.linearIndependent_iff.1 hu c h2 l₀)
  have hw0 : w ≠ 0 := fun h => w961853 (by
    rw [h]; exact P'.v994837 hM hC.w252861 hC.w041664 hC.w701526 (c := 0) (Or.inl (by simp)))
  have w601594 : P'.v121985 w = 0 := by
    have h0 := (P'.w428718 hw0).1 w416062
    by_contra w713276
    apply w961853
    exact P'.v994837 hM hC.w252861 hC.w041664 hC.w701526 (c := 0) (Or.inr (by rw [map_zero, sub_zero]; omega))
  have w314428 : Q.j t ^ e ≠ 0 := zpow_ne_zero _ (w717114 t w846707)
  have w608837 : P'.v121985 (Q.ι (∑ l, u l ⊗ₜ[k] q l)) = e := by
    rw [w867660, hM Q.Φ Q.G P' _ _ w314428 hw0, P'.w674486 hM (w717114 t w846707), hP t, ht, w601594]
    ring
  have w886568 : Q.ι (∑ l, u l ⊗ₜ[k] q l) ≠ 0 := by rw [w867660]; exact mul_ne_zero w314428 hw0
  have w203611 : -E P ≤ e := (P.w428718 (w190203 l₀)).1 ((hC.w335429 k F _ _).1 (w880555 l₀) P)
  set E₁ : v211053 k F := E + Finsupp.single P (-e - E P) with w371426
  have w134630 : ∀ l, q l ∈ w169090 k E₁ := by
    intro l
    refine (hC.w335429 k F _ _).2 fun P'' => ?_
    by_cases w717890 : P'' = P
    · rw [w717890, w371426, Finsupp.add_apply, Finsupp.single_eq_same]
      exact (P.w428718 (w190203 l)).2 (by have := w159613 l; omega)
    · rw [w371426, Finsupp.add_apply, Finsupp.single_eq_of_ne w717890, add_zero]
      exact (hC.w335429 k F _ _).1 (w880555 l) P''
  set D₀ : v211053 k F := (12 : ℤ) • X.K - E with w341762
  set D₁ : v211053 k F := (12 : ℤ) • X.K - E₁ with w731726
  have w101753 : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
  have w041014 := hC.w350606 k F X
  have w842001 : D₀.v957260 = 12 * (2 * w236986 k F - 2) - E.v957260 := by rw [w341762, w670036, w706039, w041014]
  have w717103 : D₁.v957260 = 12 * (2 * w236986 k F - 2) - (E.v957260 - e - E P) := by
    rw [w731726, w371426, w670036, w706039, w041014, w763942, w221478]; ring
  obtain ⟨-, -, -, w742603, -, -, -⟩ := (w315744 k F X).2 D₀
  obtain ⟨η, hη, w458178⟩ := w742603 (by rw [w842001]; linarith)
  obtain ⟨-, -, -, -, w239113, -, -⟩ := (w315744 k F X).2 D₁
  obtain ⟨η', w018422, w731433, w143083⟩ := w239113 (by rw [w717103]; linarith) P
  have w627258 : D₁ P = 12 * X.K P + e := by
    rw [w731726, w371426]
    simp [Finsupp.single_eq_same]
  refine ⟨η ⊗ₜ[k] η' * ∑ l, u l ⊗ₜ[k] q l, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine w343672 ?_ ?_
    · have := ((w315744 k F X).2 D₀).2.1 E η hη (u l) (w281942 l)
      rwa [w341762, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
    · have := ((w315744 k F X).2 D₁).2.1 E₁ η' w018422 (q l) (w134630 l)
      rwa [w731726, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
  · have := (hL k F X.D 1 η η' i _ w344415).1
    rwa [one_smul] at this
  · have w482245 : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]
      exact fun h => w458178 (Q.i.toRingHom.injective (by simpa using h))
    intro h
    have := congrArg Q.ι h
    rw [map_mul, v398232.w457691, map_zero] at this
    exact mul_ne_zero (mul_ne_zero w482245 (w717114 η' w731433)) w886568 this
  · have w482245 : Q.i η ≠ 0 := fun h => w458178 (Q.i.toRingHom.injective (by simpa using h))
    have hc : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]; exact w482245
    rw [map_mul, v398232.w457691, hM Q.Φ Q.G P' _ _ (mul_ne_zero hc (w717114 η' w731433)) w886568,
      hM Q.Φ Q.G P' _ _ hc (w717114 η' w731433), hC.w041664 Q.Φ Q.G P' _ w482245, hP η', w608837]
    rw [w627258] at w143083
    linarith

end w439130.w902588.v878938
