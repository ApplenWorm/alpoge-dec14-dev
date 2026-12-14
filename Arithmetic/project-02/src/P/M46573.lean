import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w531047 (hI : w312677) (hM : w458836) (hP : w478370)
    {A : v211053 k F} {P : w877358 k F} {f : F} (hf : f ∈ w169090 k (A + Finsupp.single P 1)) :
    P.v494659 0 (f * P.v901826 ^ (A P + 1)) := by
  have h := (hI k F _ f).mp hf P
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h
  by_cases w029106 : f = 0
  · exact Or.inl (by simp [w029106])
  have ht := P.w211839 hP
  right
  rw [hM k F P _ _ w029106 (zpow_ne_zero _ ht), P.w674486 hM ht, P.w768506 hP]
  rcases h with h | h
  · exact absurd h w029106
  · linarith

private theorem w582413 (hI : w312677) (hM : w458836) (hP : w478370)
    {A : v211053 k F} {P : w877358 k F} {f : F} (hf : f ∈ w169090 k (A + Finsupp.single P 1))
    (w313712 : P.v494659 1 (f * P.v901826 ^ (A P + 1))) : f ∈ w169090 k A := by
  by_cases w029106 : f = 0
  · rw [w029106]
    exact Submodule.zero_mem _
  rw [hI k F]
  intro Q
  by_cases hQ : Q = P
  · subst hQ
    have ht := Q.w211839 hP
    right
    rcases w313712 with h | h
    · exact absurd h (mul_ne_zero w029106 (zpow_ne_zero _ ht))
    rw [hM k F Q _ _ w029106 (zpow_ne_zero _ ht), Q.w674486 hM ht, Q.w768506 hP] at h
    linarith
  · have h := (hI k F _ f).mp hf Q
    simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
      add_zero] using h

private theorem w671462 (hI : w312677) (hM : w458836) (hA : w290944)
    (hC : w620385) (hP : w478370) (hV : w424825) (A : v211053 k F) (P : w877358 k F) :
    ∃ g : F, w169090 k (A + Finsupp.single P 1) ≤ w169090 k A ⊔ Submodule.span k {g} := by
  by_cases hg : ∃ g ∈ w169090 k (A + Finsupp.single P 1), g ∉ w169090 k A
  · obtain ⟨g, w977443, hgA⟩ := hg
    refine ⟨g, fun f hf => ?_⟩
    have hb : P.val (g * P.v901826 ^ (A P + 1)) ≠ 0 := by
      intro h0
      apply hgA
      apply w582413 hI hM hP w977443
      simpa [h0] using P.w086193 hV (w531047 hI hM hP w977443)
    set c := P.val (f * P.v901826 ^ (A P + 1)) / P.val (g * P.v901826 ^ (A P + 1)) with hc
    have hfc : f - c • g ∈ w169090 k A := by
      apply w582413 hI hM hP (Submodule.sub_mem _ hf (Submodule.smul_mem _ c w977443))
      have hcb : c * P.val (g * P.v901826 ^ (A P + 1)) = P.val (f * P.v901826 ^ (A P + 1)) :=
        div_mul_cancel₀ _ hb
      have e : (f - c • g) * P.v901826 ^ (A P + 1) =
          (f * P.v901826 ^ (A P + 1) - algebraMap k F (P.val (f * P.v901826 ^ (A P + 1)))) -
            algebraMap k F c * (g * P.v901826 ^ (A P + 1) -
              algebraMap k F (P.val (g * P.v901826 ^ (A P + 1)))) := by
        rw [Algebra.smul_def, ← hcb, map_mul]
        ring
      rw [e]
      refine P.w305260 hM hA (P.w086193 hV (w531047 hI hM hP hf)) ?_
      have h := P.w058150 hM (P.w133803 hC c) (P.w086193 hV (w531047 hI hM hP w977443))
      rwa [zero_add] at h
    have hsplit : f = (f - c • g) + c • g := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hfc (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · simp only [not_exists, not_and, not_not] at hg
    exact ⟨0, fun f hf => Submodule.mem_sup_left (hg f hf)⟩

private theorem w573125 (hI : w312677) (hM : w458836) (hA : w290944) (hC : w620385)
    (hP : w478370) (hV : w424825) (A : v211053 k F) (P : w877358 k F)
    [FiniteDimensional k (w169090 k A)] :
    FiniteDimensional k (w169090 k (A + Finsupp.single P 1)) ∧
      Module.finrank k (w169090 k (A + Finsupp.single P 1)) ≤ Module.finrank k (w169090 k A) + 1 := by
  obtain ⟨g, hg⟩ := w671462 hI hM hA hC hP hV A P
  refine ⟨Submodule.finiteDimensional_of_le hg, ?_⟩
  have w477261 : Module.finrank k (Submodule.span k ({g} : Set F)) ≤ 1 := by
    simpa using finrank_span_le_card (R := k) ({g} : Set F)
  calc Module.finrank k (w169090 k (A + Finsupp.single P 1))
      ≤ Module.finrank k (w169090 k A ⊔ Submodule.span k {g} : Submodule k F) :=
        Submodule.finrank_mono hg
    _ ≤ Module.finrank k (w169090 k A) + Module.finrank k (Submodule.span k ({g} : Set F)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank k (w169090 k A) + 1 := by omega

omit [w030724 k F] in
private theorem w701330 {D : v211053 k F} (hD : 0 ≤ D) : 0 ≤ D.v957260 := by
  unfold v211053.v957260 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp hD P

omit [w030724 k F] in
private theorem w642438 {D : v211053 k F} (hD : 0 ≤ D)
    (w795580 : D.v957260 = 0) : D = 0 := by
  unfold v211053.v957260 Finsupp.sum at w795580
  have w579418 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ =>
    (by simpa using Finsupp.le_def.mp hD P : (0 : ℤ) ≤ D P)).mp w795580
  ext P
  by_cases hP : P ∈ D.support
  · simpa using w579418 P hP
  · simpa using hP

omit [w030724 k F] in
private theorem w957474 (P : w877358 k F) :
    v211053.v957260 (Finsupp.single P (1 : ℤ) : v211053 k F) = 1 := by
  unfold v211053.v957260
  rw [Finsupp.sum_single_index rfl]

omit [w030724 k F] in
private theorem v472358 {A B : v211053 k F} (hAB : A ≤ B) : 0 ≤ B - A :=
  Finsupp.le_def.mpr fun P => by
    have h := Finsupp.le_def.mp hAB P
    simp only [Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply]
    omega

private theorem w966100 (hI : w312677) (hM : w458836) (hA : w290944) (hC : w620385)
    (hP : w478370) (hV : w424825) (n : ℕ) :
    ∀ A B : v211053 k F, A ≤ B → (B - A).v957260 = n → FiniteDimensional k (w169090 k A) →
      FiniteDimensional k (w169090 k B) ∧
        (Module.finrank k (w169090 k B) : ℤ) ≤ Module.finrank k (w169090 k A) + n := by
  induction n with
  | zero =>
    intro A B hAB w795580 hfin
    have hBA : B - A = 0 :=
      w642438 (v472358 hAB) (by simpa using w795580)
    rw [sub_eq_zero.mp hBA]
    exact ⟨hfin, by simp⟩
  | succ n ih =>
    intro A B hAB w795580 hfin
    by_cases hBA : B = A
    · subst hBA
      exact ⟨hfin, by omega⟩
    obtain ⟨P, hlt⟩ : ∃ P, A P < B P := by
      by_contra w713276
      simp only [not_exists, not_lt] at w713276
      exact hBA (le_antisymm (Finsupp.le_def.mpr w713276) hAB)
    have hnext : A + Finsupp.single P 1 ≤ B := by
      rw [Finsupp.le_def]
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
          add_zero]
        exact Finsupp.le_def.mp hAB Q
    have w237745 : (B - (A + Finsupp.single P 1)).v957260 = (n : ℤ) := by
      rw [sub_add_eq_sub_sub, v211053.w670036, w795580, w957474]
      push_cast
      ring
    obtain ⟨w539228, hrank⟩ := w573125 hI hM hA hC hP hV A P
    obtain ⟨w351264, w591396⟩ := ih _ B hnext w237745 w539228
    exact ⟨w351264, by push_cast; omega⟩

theorem w694991 : w511576 := by
  intro hI hM hA hC w377546 hP hV hN
  have hchain : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
      (A B : v211053 k F), A ≤ B → FiniteDimensional k (w169090 k A) →
        FiniteDimensional k (w169090 k B) ∧
          (Module.finrank k (w169090 k B) : ℤ) ≤ Module.finrank k (w169090 k A) + (B - A).v957260 := by
    intro k F _ _ _ _ A B hAB hfin
    have h0 : 0 ≤ (B - A).v957260 := w701330 (v472358 hAB)
    have h := w966100 hI hM hA hC hP hV (B - A).v957260.toNat A B hAB (by omega) hfin
    rwa [Int.toNat_of_nonneg h0] at h
  have hfinite : w246001 := by
    intro k F _ _ _ _ E
    let D : v211053 k F := Finsupp.mapRange (fun n : ℤ => |n|) abs_zero E
    have hD : 0 ≤ D := Finsupp.le_def.mpr fun P => by simp [D]
    have w193190 : E ≤ D := Finsupp.le_def.mpr fun P => by simp [D, le_abs_self]
    have hconst : w169090 k (0 : v211053 k F) ≤ Submodule.span k {(1 : F)} := by
      intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f fun P => by simpa using hf P
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have : FiniteDimensional k (w169090 k (0 : v211053 k F)) :=
      Submodule.finiteDimensional_of_le hconst
    have := (hchain k F 0 D (by simpa using hD) inferInstance).1
    exact Submodule.finiteDimensional_of_le (w916034 hI w193190)
  exact ⟨hfinite, fun k F _ _ _ _ A B hAB => (hchain k F A B hAB (hfinite k F A)).2⟩

end w439130.w902588
