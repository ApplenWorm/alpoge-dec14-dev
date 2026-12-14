import P.M09808
import P.M32220

noncomputable section

namespace w439130.w902588.Pair

open Module

namespace w804757

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

omit [w030724 k F] in
theorem w073840 {D : v211053 k F} (h : 0 ≤ D) : 0 ≤ D.v957260 := by
  unfold v211053.v957260 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => Finsupp.le_def.mp h P

omit [w030724 k F] in
theorem w221478 (P : w877358 k F) : v211053.v957260 (Finsupp.single P (1 : ℤ) : v211053 k F) = 1 := by
  unfold v211053.v957260
  exact Finsupp.sum_single_index rfl

theorem w869576 {D : v211053 k F} (hD : 0 ≤ D) :
    ∀ n : ℕ, (n : ℤ) ≤ D.v957260 → ∃ D' : v211053 k F, 0 ≤ D' ∧ D' ≤ D ∧ D'.v957260 = n := by
  classical
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, le_rfl, hD, by simp [v211053.v957260]⟩
  | succ n ih =>
    intro hn
    push_cast at hn
    obtain ⟨D', h0, hle, w795580⟩ := ih (by omega)
    obtain ⟨P, hP⟩ : ∃ P, D' P < D P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have w214820 : D' = D := le_antisymm hle (Finsupp.le_def.mpr hc)
      rw [w214820] at w795580
      omega
    refine ⟨D' + Finsupp.single P 1, ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp h0 Q
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp hle Q
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    · rw [v211053.w763942, w795580, w221478]
      push_cast
      ring

end w804757

open w804757 in
theorem w310424 : w560689 := by
  intro hL k F _ _ _ _ X U c hU hdim hc
  have : FiniteDimensional k (X.R 2 0) := hL.w581873 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hpos : 0 < finrank k U := by omega
  let b : Fin (finrank k U) → F := fun i => (Module.finBasis k U i : F)
  have w055743 : ∀ i, b i ≠ 0 := fun i h =>
    (Module.finBasis k U).ne_zero i (Subtype.ext (by simpa [b] using h))
  have w105713 : ∀ i, b i ∈ U := fun i => (Module.finBasis k U i).2
  have w713276 : (Finset.univ : Finset (Fin (finrank k U))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let φ : w877358 k F → ℤ := fun P => Finset.univ.sup' w713276 fun i => -P.v121985 (b i)
  have hφ : (Function.support φ).Finite := by
    refine (Set.finite_iUnion fun i => hL.w907986 k F (b i) (w055743 i)).subset ?_
    intro P hP
    simp only [Set.mem_iUnion]
    by_contra w264725
    have w896373 : ∀ i, P.v121985 (b i) = 0 := fun i => by
      by_contra h
      exact w264725 ⟨i, h⟩
    apply hP
    simp only [φ, w896373, neg_zero, Finset.sup'_const]
  let E : v211053 k F := v211053.v588356 φ
  have hE : ∀ P, E P = φ P := v211053.w436091 φ hφ
  have w112245 : ∀ P i, -P.v121985 (b i) ≤ E P := fun P i => by
    rw [hE]
    exact Finset.le_sup' (fun i => -P.v121985 (b i)) (Finset.mem_univ i)
  have w342299 : ∀ P, ∃ i, E P = -P.v121985 (b i) := fun P => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' w713276 fun i => -P.v121985 (b i)
    exact ⟨i, (hE P).trans hi⟩
  have w262677 : ∀ i, b i ∈ w169090 k E := fun i => by
    rw [hL.w335429]
    intro P
    exact Or.inr (by have := w112245 P i; omega)
  have w269326 : U ≤ w169090 k E := by
    intro u hu
    have h' := congrArg Subtype.val ((Module.finBasis k U).sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w262677 i)
  have w587722 : E ≤ (2 : ℤ) • X.K := by
    rw [Finsupp.le_def]
    intro P
    obtain ⟨i, hi⟩ := w342299 P
    have hm : b i ∈ w169090 k ((2 : ℤ) • X.K + 0) := hU (w105713 i)
    have h1 := (((hL.w335429 k F _ _).mp hm) P).resolve_left (w055743 i)
    simp only [add_zero] at h1
    omega
  have w187450 : ((2 : ℤ) • X.K).v957260 = 4 * (w236986 k F : ℤ) - 4 := by
    rw [v211053.w276862, hL.w350606 k F X]
    ring
  have hD0 : 0 ≤ (2 : ℤ) • X.K - E := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp w587722 P
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have w549245 : E.v957260 ≤ 4 * (w236986 k F : ℤ) - 4 := by
    have := w073840 hD0
    rw [v211053.w670036, w187450] at this
    omega
  refine ⟨E, ⟨w269326, fun P => ?_⟩, ?_, w549245⟩
  · obtain ⟨i, hi⟩ := w342299 P
    exact ⟨b i, w105713 i, w055743 i, by omega⟩
  by_contra hlt
  obtain ⟨D, h0, hle, w795580⟩ := w869576 hD0 (c + 1) (by
    rw [v211053.w670036, w187450]
    push_cast
    omega)
  have w936943 : E ≤ (2 : ℤ) • X.K - D := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hle P
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
    omega
  have w983949 : U ≤ w169090 k ((2 : ℤ) • X.K - D) := w269326.trans (w916034 hL.w335429 w936943)
  have w096494 : ((2 : ℤ) • X.K - D).v957260 = 4 * (w236986 k F : ℤ) - 4 - (c + 1) := by
    rw [v211053.w670036, w187450, w795580]
    push_cast
    ring
  have w114902 := hL.w556807 k F ((2 : ℤ) • X.K - D) (by rw [w096494]; omega)
  have : FiniteDimensional k (w169090 k ((2 : ℤ) • X.K - D)) := hL.w581873 k F _
  have hmono := Submodule.finrank_mono w983949
  rw [w096494] at w114902
  have : (finrank k U : ℤ) ≤ finrank k (w169090 k ((2 : ℤ) • X.K - D)) := by exact_mod_cast hmono
  omega

end w439130.w902588.Pair
