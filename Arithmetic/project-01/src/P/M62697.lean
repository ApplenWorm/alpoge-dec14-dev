import P.M38878

noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial w548559

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def w675610 (N : ℤ) : Set (v174850 (fun _ : w056039 ι φ s => n)) :=
  {a | (w544844 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = w568198 ∧ 0 < v.1.2}

def w305267 : w560912 (v129527 K (fun _ : w056039 ι φ s => n)) where
  F N := (restrictSupport K (w675610 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [w544844], fun v w573381 => absurd rfl w573381⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := w367133 hc
    obtain ⟨w110546, w469865⟩ := ha hd
    obtain ⟨he1, w441559⟩ := hb he
    refine ⟨?_, fun v w573381 => ?_⟩
    · have : w544844 p n k τ (d + e) = w544844 p n k τ d + w544844 p n k τ e := by
        unfold w544844; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add w110546 he1
    · rw [Finsupp.add_apply] at w573381
      by_cases h : d v = 0
      · exact w441559 v (by rw [h, zero_add] at w573381; exact w573381)
      · exact w469865 v h

variable {p K n k τ}

theorem w104247 {N : ℤ} {x : v129527 K (fun _ : w056039 ι φ s => n)} :
    x ∈ (w305267 p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ w675610 (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem w705405 : Monotone (w305267 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [w104247] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem w947774 (m : ℕ) (c : ℤ) :
    w265716 (w305267 (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c : WittVector p (v129527 K (fun _ : w056039 ι φ s => n))) := by
  have e : (c : WittVector p (v129527 K (fun _ : w056039 ι φ s => n))) = w220534 p ℤ _ (c : WittVector p ℤ) := by
    rw [w548559.w220534, map_intCast]
  classical
  rw [e]
  refine w265716.w220534 (fun d => ?_) _
  rw [w104247]
  intro a ha
  have hC : algebraMap ℤ (v129527 K (fun _ : w056039 ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* v129527 K (fun _ : w056039 ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [w544844], fun v w573381 => absurd rfl w573381⟩

theorem w326002 (m : ℕ) : w265716 (w305267 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (w714695 p K n) := by
  classical
  intro j _
  rw [w714695, WittVector.coeff_mk]
  split_ifs with h
  · rw [w104247]
    intro a ha
    have ha' : Finsupp.single (⟨(w568198, j), h.2⟩ : v973332 (fun _ : w056039 ι φ s => n)) 1 = a := by
      by_contra w713276
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg w713276])
    subst ha'
    refine ⟨?_, fun v w573381 => ?_⟩
    · unfold w544844
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [w562748, w568198]
    · erw [Finsupp.single_apply] at w573381
      split_ifs at w573381 with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl w573381
  · exact zero_mem _

theorem w857594 (m w219224 : ℕ) :
    w265716 (w305267 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (w892533 p K n w219224) := by
  unfold w892533
  refine w265716.v078602 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have w462571 := ((w326002 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    w705405 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((w947774 m _).mul w462571).v712382 (zero_add _)

end

theorem w080436 : w161995 := by
  intro ι φ _ _ n s k τ p _ K _ w219224 j hj
  have h := w857594 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) j w219224 j le_rfl
  rw [w104247] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold w713174
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show w544844 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end w439130.E.w735106
