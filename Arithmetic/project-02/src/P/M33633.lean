import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w395238 : w022969 := by
  intro cl hm w513829 L _ S n m t hsum
  obtain ⟨w672845, hcusp, hgen, -, -, w114966, -⟩ := hm.skel L S
  let E : ∀ v, v211053 L (S.K v) := fun v => n • (S.X v).K + (n - 1) • S.w426872 v
  let T : ∀ v, Finset (w877358 L (S.K v)) := fun v =>
    (S.w076362.filter fun β => β.1 = v).preimage (fun P : w877358 L (S.K v) => (⟨v, P⟩ : S.w931005))
      (fun a _ b _ h => by simpa using h)
  have hT : ∀ v P, P ∈ T v ↔ (⟨v, P⟩ : S.w931005) ∈ S.w076362 := by
    intro v P
    exact ⟨fun h => (Finset.mem_filter.1 (Finset.mem_preimage.1 h)).1,
      fun h => Finset.mem_preimage.2 (Finset.mem_filter.2 ⟨h, rfl⟩)⟩
  have w223094 : ∀ v P, P ∈ T v → (⟨v, P⟩ : S.w931005) ∈ S.v259673 := fun v P h =>
    (Finset.mem_filter.1 ((hT v P).1 h)).1
  have hE : ∀ v (P : w877358 L (S.K v)), (⟨v, P⟩ : S.w931005) ∈ S.v259673 → E v P + 1 = n * ((S.X v).K P + 1) := by
    intro v P hP
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, if_pos hP]
    ring
  have w709803 : ∀ β : S.w931005, β ∈ S.v259673 → β.2.v121985 (S.gen β ^ n) = n * ((S.X β.1).K β.2 + 1) := by
    intro β hβ
    rw [β.2.w674486 cl.w633397 (hgen β).1, (hgen β).2, hcusp, if_pos hβ]
  have w353089 : ∀ v, 0 < S.d v → ∃ f ∈ w169090 L (E v), ∀ P ∈ T v, ∀ N ∈ Finset.Icc 1 (m ⟨v, P⟩),
      P.v010477 P.v901826 N (f * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N := by
    intro v w573381
    refine w513829 L (S.K v) (S.X v) (E v) (T v) (fun P => m ⟨v, P⟩) (fun P => S.gen ⟨v, P⟩ ^ n)
      (fun P N => t ⟨v, P⟩ N) ?_ ?_
    · intro P hP
      have w925635 := w223094 v P hP
      refine ⟨zpow_ne_zero _ (hgen ⟨v, P⟩).1, ?_⟩
      show P.v121985 (S.gen ⟨v, P⟩ ^ n) = E v P + 1
      rw [w709803 ⟨v, P⟩ w925635, hE v P w925635]
    · have w795580 : (E v).v957260 = 2 * (w236986 L (S.K v) : ℤ) - 2 + (n - 1) * S.d v := by
        have hd : S.d v = ((S.X v).K + S.w426872 v).v957260 := rfl
        rw [w763942, cl.w350606] at hd
        show (n • (S.X v).K + (n - 1) • S.w426872 v).v957260 = _
        rw [w763942, w706039, w706039, cl.w350606, hd]
        ring
      have hs : ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) = ∑ β ∈ S.w076362 with β.1 = v, (m β : ℤ) := by
        refine Finset.sum_preimage (fun P : w877358 L (S.K v) => (⟨v, P⟩ : S.w931005)) _ _ (fun β => (m β : ℤ)) fun β hβ hr => absurd ?_ hr
        obtain ⟨w, P⟩ := β
        have hw : w = v := (Finset.mem_filter.1 hβ).2
        subst hw
        exact ⟨P, rfl⟩
      have key : 2 * (w236986 L (S.K v) : ℤ) - 2 < (E v).v957260 - ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) := by
        rw [w795580, hs]
        linarith [hsum v w573381]
      exact_mod_cast key
  choose f w035850 hfc using w353089
  let y : ∀ i, S.K i := fun v => if h : 0 < S.d v then f v h else 0
  have w135205 : ∀ β ∈ S.v259673, β.2.val (y β.1 * S.gen β ^ n) = 0 := by
    intro β hβ
    apply β.2.v994837 cl.w633397 cl.w252861 cl.w041664 cl.w701526
    rw [map_zero, sub_zero]
    by_cases h : 0 < S.d β.1
    · have hy : y β.1 = f β.1 h := dif_pos h
      rw [hy]
      have hf := w035850 β.1 h
      rw [cl.w335429] at hf
      have hg : β.2.v494659 (n * ((S.X β.1).K β.2 + 1)) (S.gen β ^ n) := Or.inr (w709803 β hβ).ge
      have h1 := β.2.w058150 cl.w633397 (hf β.2) hg
      refine β.2.w826404 (le_of_eq ?_) h1
      have := hE β.1 β.2 hβ
      linarith
    · have hy : y β.1 = 0 := dif_neg h
      rw [hy, zero_mul]
      exact β.2.w919951 1
  refine ⟨y, (w114966 n 0 y (fun β _ => by simp)).2 ⟨fun v => ?_, fun β hβ => ?_⟩, fun β hβ N hN => ?_⟩
  · by_cases h : 0 < S.d v
    · have hy : y v = f v h := dif_pos h
      rw [hy]
      have hle : E v ≤ n • (S.X v).K + (n • S.w426872 v + (0 : ∀ i, v211053 L (S.K i)) v) := fun P => by
        simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, Pi.zero_apply,
          add_zero]
        split_ifs <;> linarith
      exact w916034 cl.w335429 hle (w035850 v h)
    · have hy : y v = 0 := dif_neg h
      rw [hy]
      exact Submodule.zero_mem _
  · rw [w135205 β hβ, w135205 (S.w224517 β) (S.w093545.2 hβ), mul_zero]
  · obtain ⟨v, P⟩ := β
    have w573381 : 0 < S.d v := (Finset.mem_filter.1 hβ).2
    have w790002 : P ∈ T v := (hT v P).2 hβ
    have hy : y v = f v w573381 := dif_pos w573381
    show P.v010477 P.v901826 N (y v * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N
    rw [hy]
    exact hfc v w573381 P w790002 N hN

end w439130.w902588.v878938
