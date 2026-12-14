import P.M58105
import P.M71495

noncomputable section
namespace w439130.w893729.w052580
namespace w680604
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem w609506 (k : ℕ) : ∀ {n : ℕ} (s : Fin n → K) (M0 M : Submodule (𝓞 E) K), M0 ≤ M →
    M0.toAddSubgroup.relIndex M.toAddSubgroup = k → k ≠ 0 →
    ∀ w564077 : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, w767388 v M0 s (w564077 v)) →
    {v : FinitePlace E | v (w564077 v).det ≠ 1}.Finite →
    ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, w767388 v M s (β v)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) =
        ∑ᶠ v : FinitePlace E, Real.log (v (w564077 v).det) + Real.log k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n s M0 M hle hk w532320 w564077 w814361 w494229
  by_cases w432643 : M ≤ M0
  · have w214820 : M0 = M := le_antisymm hle w432643
    subst w214820
    refine ⟨w564077, w814361, w494229, ?_⟩
    have h1 : k = 1 := by rw [← hk]; exact AddSubgroup.relIndex_self _
    rw [h1, Nat.cast_one, Real.log_one, add_zero]
  · obtain ⟨m, hmM, hm, P, hP⟩ := w162000 M0 M (by rw [hk]; exact w532320) w432643
    set w064955 := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
    have w399561 : M0 ≤ w064955 := le_sup_left
    have w400025 : w064955 ≤ M := sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hmM)
    have hidx1 := w374634 P M0 m hm hP
    have hmul := AddSubgroup.relIndex_mul_relIndex M0.toAddSubgroup w064955.toAddSubgroup M.toAddSubgroup
      w399561 w400025
    set k' := w064955.toAddSubgroup.relIndex M.toAddSubgroup with hk'
    rw [hidx1, hk] at hmul
    have hN1 : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
    have w799821 : k' ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact w532320 hmul.symm
    have w270609 : k' < k := by
      rw [← hmul]; exact lt_mul_left (Nat.pos_of_ne_zero w799821) hN1
    have loc : ∀ v : FinitePlace E, ∃ B, w767388 v w064955 s B ∧ v B.det = v (w564077 v).det *
        (if v.maximalIdeal = P then (Ideal.absNorm P.asIdeal : ℝ) else 1) := by
      intro v
      by_cases w573381 : v.maximalIdeal = P
      · have w940719 : v = FinitePlace.mk P := by rw [← w573381, FinitePlace.mk_maximalIdeal]
        subst w940719
        obtain ⟨B, hB, w500740⟩ := w688934 P s M0 m hm hP (w564077 _) (w814361 _)
        refine ⟨B, hB, ?_⟩
        rw [if_pos w573381]; exact w500740
      · refine ⟨w564077 v, ⟨(w814361 v).1, ?_⟩, by rw [if_neg w573381, mul_one]⟩
        rw [(w814361 v).2, w606652 v P w573381 M0 m hP]
    choose w704652 w195375 w639776 using loc
    have w090100 : ∀ v : FinitePlace E, v (w564077 v).det ≠ 0 := fun v =>
      (FinitePlace.pos_iff.mpr (w814361 v).1).ne'
    have w403388 : ∀ v : FinitePlace E, v.maximalIdeal = P → v = FinitePlace.mk P := fun v h => by
      rw [← h, FinitePlace.mk_maximalIdeal]
    have w179759 : {v : FinitePlace E | v (w704652 v).det ≠ 1}.Finite := by
      apply (w494229.union (Set.finite_singleton (FinitePlace.mk P))).subset
      intro v w573381
      by_contra hno
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_not] at hno
      apply w573381
      rw [w639776, hno.1, one_mul, if_neg]
      intro h; exact hno.2 (w403388 v h)
    obtain ⟨β, hβ, hfin, hsum⟩ := ih k' w270609 s w064955 M w400025 rfl w799821 w704652 w195375 w179759
    refine ⟨β, hβ, hfin, ?_⟩
    rw [hsum]
    have w128625 : (0 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast (zero_lt_one.trans hN1)
    have hsplit : ∀ v : FinitePlace E, Real.log (v (w704652 v).det) = Real.log (v (w564077 v).det) +
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0) := by
      intro v
      rw [w639776]
      split_ifs
      · rw [Real.log_mul (w090100 v) w128625.ne']
      · rw [mul_one, add_zero]
    have w385079 : (Function.support fun v : FinitePlace E => Real.log (v (w564077 v).det)).Finite := by
      apply w494229.subset
      intro v w573381
      simp only [Function.mem_support] at w573381
      show v (w564077 v).det ≠ 1
      intro h1
      exact w573381 (by rw [h1, Real.log_one])
    have w450268 : (Function.support fun v : FinitePlace E =>
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0)).Finite := by
      apply (Set.finite_singleton (FinitePlace.mk P)).subset
      intro v w573381
      simp only [Function.mem_support] at w573381
      rw [Set.mem_singleton_iff]
      by_contra hno
      exact w573381 (if_neg (fun h => hno (w403388 v h)))
    rw [finsum_congr hsplit, finsum_add_distrib w385079 w450268,
      finsum_eq_single _ (FinitePlace.mk P) (fun v w573381 => if_neg (fun h => w573381 (w403388 v h))),
      if_pos (FinitePlace.maximalIdeal_mk P), ← hmul, Nat.cast_mul,
      Real.log_mul w128625.ne' (by exact_mod_cast w799821), add_assoc]

end w680604

open NumberField in
theorem w680604 : w140933 := by
  intro _ E K _ _ _ _ M n s hfg hli w630804 hMs
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  have hle : N ≤ M := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact w630804 j)
  have hfin := w680604.v941511 s M hfg hMs
  have w926297 : ∀ v : FinitePlace E, w680604.w767388 v N s 1 := by
    intro v
    refine ⟨by simp, ?_⟩
    have hrows : w680604.w581994 (1 : Matrix (Fin n) (Fin n) E) s = s := by
      funext i; simp [w680604.w581994, Matrix.one_apply]
    rw [hrows]
    apply le_antisymm
    · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
    · rw [Submodule.span_le]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [w680604.w313192]; exact w680604.w738408 (w680604.w091256 v r) hx
  have w494229 : {v : FinitePlace E | v (1 : Matrix (Fin n) (Fin n) E).det ≠ 1}.Finite := by
    simp
  obtain ⟨β, hβ, w310884, hsum⟩ := w680604.w609506 _ s N M hle rfl hfin (fun _ => 1) w926297 w494229
  refine ⟨hfin, β, fun v => hβ v, w310884, ?_⟩
  rw [hsum]
  simp only [Matrix.det_one, map_one, Real.log_one, finsum_zero, zero_add]
  rfl

end w439130.w893729.w052580
