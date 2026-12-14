module
public import P.M37826

@[expose] public section

namespace w387988

variable {L L' : PeriodPair} {s : Finset ℂ}

open scoped Classical in
private lemma w711784 {g : ℂ → ℂ} {a t : ℂ} (hle : L.lattice ≤ L'.lattice)
    (ht : t ∈ L'.lattice) (h : HasSum (fun l : L.lattice ↦ g (l + t)) a) :
    HasSum (fun w : L'.lattice ↦ if (w : ℂ) - t ∈ L.lattice then g w else 0) a := by
  let φ : L.lattice → L'.lattice := fun l ↦ ⟨l + t, L'.lattice.add_mem (hle l.2) ht⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    have h : (a : ℂ) + t = b + t := congrArg Subtype.val hab
    exact Subtype.ext (add_right_cancel h)
  have w579418 : ∀ w ∉ Set.range φ, (if (w : ℂ) - t ∈ L.lattice then g w else 0) = 0 := by
    intro w hw
    rw [ite_eq_right_iff]
    intro hmem
    exact absurd ⟨⟨_, hmem⟩, Subtype.ext (by simp [φ])⟩ hw
  rw [← hφ.hasSum_iff w579418]
  convert h using 1
  funext l
  simp [φ]

private lemma w034488 (hs : w464293 L L' s) {g : ℂ → ℂ} {a : ℂ}
    {b : ℂ → ℂ} (h0 : HasSum (fun l : L.lattice ↦ g l) a)
    (hb : ∀ t ∈ s, HasSum (fun l : L.lattice ↦ g (l + t)) (b t)) :
    HasSum (fun w : L'.lattice ↦ g w) (a + ∑ t ∈ s, b t) := by
  classical
  obtain ⟨hle, hsL, w265636, hcov⟩ := hs
  have w918091 := w711784 hle L'.lattice.zero_mem (g := g) (a := a) (by simpa using h0)
  have hsum := w918091.add (hasSum_sum fun t ht ↦ w711784 hle (hsL t ht).1 (hb t ht))
  convert hsum using 1
  funext w
  by_cases hw : (w : ℂ) ∈ L.lattice
  · rw [Finset.sum_eq_zero, add_zero]
    · simp only [sub_zero, hw, ↓reduceIte]
    intro t ht
    rw [ite_eq_right_iff]
    intro hwt
    exfalso
    apply (hsL t ht).2
    simpa using L.lattice.sub_mem hw hwt
  · obtain hw' | ⟨t, ht, hwt⟩ := hcov w w.2
    · exact absurd hw' hw
    rw [Finset.sum_eq_single_of_mem t ht]
    · simp only [sub_zero, hw, hwt, ↓reduceIte, zero_add]
    intro t' ht' w713276
    rw [ite_eq_right_iff]
    intro w122475
    exfalso
    apply w713276
    refine w265636 t' ht' t ht ?_
    simpa using L.lattice.sub_mem hwt w122475

theorem w164766 (hs : w464293 L L' s) (z : ℂ) :
    L'.weierstrassP z =
      L.weierstrassP z + ∑ t ∈ s, (L.weierstrassP (z - t) - L.weierstrassP t) := by
  have hb : ∀ t ∈ s, HasSum (fun l : L.lattice ↦ 1 / (z - (l + t)) ^ 2 - 1 / ((l : ℂ) + t) ^ 2)
      (L.weierstrassP (z - t) - L.weierstrassP t) := by
    intro t _
    have h := (L.hasSum_weierstrassP (z - t)).sub (L.hasSum_weierstrassP (-t))
    rw [PeriodPair.weierstrassP_neg] at h
    convert h using 1
    funext l
    have e1 : z - (l + t) = z - t - l := by ring
    have e2 : ((l : ℂ) + t) ^ 2 = (-t - l) ^ 2 := by ring
    rw [e1, e2]
    ring
  exact (L'.hasSum_weierstrassP z).unique
    (w034488 hs (g := fun w ↦ 1 / (z - w) ^ 2 - 1 / w ^ 2)
      (L.hasSum_weierstrassP z) hb)

theorem w265998 (hs : w464293 L L' s) (z : ℂ) :
    L'.derivWeierstrassP z = L.derivWeierstrassP z + ∑ t ∈ s, L.derivWeierstrassP (z - t) := by
  have hb : ∀ t ∈ s, HasSum (fun l : L.lattice ↦ -2 / (z - (l + t)) ^ 3)
      (L.derivWeierstrassP (z - t)) := by
    intro t _
    convert L.hasSum_derivWeierstrassP (z - t) using 1
    funext l
    rw [show z - ((l : ℂ) + t) = z - t - l by ring]
  exact (L'.hasSum_derivWeierstrassP z).unique
    (w034488 hs (g := fun w ↦ -2 / (z - w) ^ 3)
      (L.hasSum_derivWeierstrassP z) hb)

end w387988
