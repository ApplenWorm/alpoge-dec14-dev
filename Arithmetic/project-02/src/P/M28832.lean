import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w387232 (w512847 : w660009) {x : F} (hx : x ≠ 0) :
    (w838224 k x).v957260 = (v964276 k x).w438562 := by
  have hfin : (Function.support fun P : w877358 k F => max 0 (-(P.v121985 x))).Finite := by
    refine (w512847 k F x hx).subset fun P hP => ?_
    intro h0
    apply hP
    simp only [h0, neg_zero, max_self]
  have happ : ∀ P : w877358 k F, w838224 k x P = max 0 (-(P.v121985 x)) := fun P =>
    v211053.w436091 _ hfin P
  have hsub : (w838224 k x).support ⊆ (v964276 k x).support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    rw [v432712 w512847 hx]
    intro h0
    apply hP
    rw [happ, h0, neg_zero, max_self]
  unfold v211053.v957260 v211053.w438562
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [happ, v432712 w512847 hx]

private theorem w398201 (hM : w458836) (w512847 : w660009) (hF : w246001)
    (hI : w312677) (A : v211053 k F) {z : F} (hz : z ≠ 0) :
    Module.finrank k (w169090 k (A - v964276 k z)) ≤ Module.finrank k (w169090 k A) := by
  have := hF k F A
  have w428092 : ∀ f ∈ w169090 k (A - v964276 k z), LinearMap.mulLeft k z⁻¹ f ∈ w169090 k A := by
    intro f hf
    rw [hI k F] at hf ⊢
    intro P
    have hf' := hf P
    rw [Finsupp.sub_apply, v432712 w512847 hz] at hf'
    have hzi : P.v494659 (-(P.v121985 z)) z⁻¹ :=
      (P.w428718 (inv_ne_zero hz)).mpr (le_of_eq (P.w926864 hM hz).symm)
    have h := P.w058150 hM hzi hf'
    rw [show -P.v121985 z + -(A P - P.v121985 z) = -(A P) by ring] at h
    exact h
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k z⁻¹).restrict w428092) ?_
  intro f g hfg
  apply Subtype.ext
  have h := congrArg Subtype.val hfg
  simp only [LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply] at h
  exact mul_left_cancel₀ (inv_ne_zero hz) h

theorem w737594 : w218570 := by
  intro hPL w883164 w065424 hF hS hI w512847 hM _ _ _ _ k F _ _ _ _
  obtain ⟨x, hxt, -⟩ := w030724.w059386 (k := k) (F := F)
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    rintro c rfl
    exact hxt (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := by simpa using hnc 0
  obtain ⟨c, hc⟩ := hPL k F x hnc
  obtain ⟨hfd, hpd⟩ := w883164 k F x hnc
  set n := Module.finrank (IntermediateField.adjoin k {x}) F with hn
  have hnpos : 0 < n := Module.finrank_pos
  have w391557 : (w838224 k x).v957260 = n := by rw [w387232 w512847 hx0, hpd]
  refine ⟨c + 1, fun E => ?_⟩
  set B := w838224 k x
  set A := E ⊔ 0
  have w129952 : E ≤ A := le_sup_left
  have w671926 : 0 ≤ A := le_sup_right
  set r : ℕ := (c + A.v957260 + 1).toNat
  have hr : c + A.v957260 + 1 ≤ (r : ℤ) * n := by
    have h1 : c + A.v957260 + 1 ≤ (r : ℤ) := Int.self_le_toNat _
    have h2 : (r : ℤ) ≤ (r : ℤ) * n := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast hnpos
      nlinarith [Int.natCast_nonneg r]
    linarith
  have w294697 : ((r : ℤ) • B).v957260 = (r : ℤ) * n := by rw [v211053.w276862, w391557]
  have hsub : (r : ℤ) • B - A ≤ (r : ℤ) • B := sub_le_self _ w671926
  have h2 := hS k F _ _ hsub
  rw [sub_sub_cancel] at h2
  have hpos : 0 < Module.finrank k (w169090 k ((r : ℤ) • B - A)) := by
    have := hc r
    have : (0 : ℤ) < Module.finrank k (w169090 k ((r : ℤ) • B - A)) := by linarith
    exact_mod_cast this
  obtain ⟨z, w811480, w333658⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := w169090 k ((r : ℤ) • B - A))
    (by intro h; rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos)
  have hle : A - v964276 k z ≤ (r : ℤ) • B := by
    intro P
    rw [hI k F] at w811480
    have h := (P.w428718 w333658).mp (w811480 P)
    rw [Finsupp.sub_apply, v432712 w512847 w333658]
    rw [Finsupp.sub_apply] at h
    linarith
  have h3 := hS k F _ _ hle
  have h1 := hS k F _ _ w129952
  have h4 := w398201 hM w512847 hF hI A w333658
  rw [v211053.w670036, v211053.w670036, w065424 k F z w333658, w294697] at h3
  rw [v211053.w670036] at h1
  have := hc r
  have w110434 : (Module.finrank k (w169090 k (A - v964276 k z)) : ℤ) ≤ Module.finrank k (w169090 k A) := by
    exact_mod_cast h4
  linarith

end w439130.w902588
