module
public import P.M74803
public import P.M55523
public import P.M92800
public import P.M31528
public import P.M28695
public import P.M94804

@[expose] public section

namespace w387988

open WeierstrassCurve

open Classical in
private theorem w241942 {F : Type} [Field F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hT : addOrderOf T = p) (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    ∃ (e s : F) (h : W.toAffine.Nonsingular e s), k • T = .some e s h ∧ s ≠ 0 := by
  obtain ⟨w578897, hkp⟩ := Finset.mem_Ico.mp hk
  have w713276 : ∀ m : ℕ, 0 < m → m < 2 * p → m ≠ p → m • T ≠ 0 := by
    intro m hm0 hm hmp h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    obtain ⟨c, hc⟩ := hd
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  have w532320 : k • T ≠ 0 := w713276 k (by omega) (by omega) (by omega)
  match hQ : k • T with
  | .zero => exact absurd hQ w532320
  | .some e s h =>
    refine ⟨e, s, h, rfl, fun hs => ?_⟩
    have hneg : -(k • T) = k • T := by
      rw [hQ, Affine.Point.neg_some]
      congr 1
      simp [Affine.negY, h₁, h₃, hs]
    have h2 : (2 * k) • T = 0 := by
      rw [mul_comm, mul_nsmul, two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    refine w713276 (2 * k) (by omega) (by omega) (fun h2p => ?_) h2
    have w682118 := hp.eq_one_or_self_of_dvd 2 ⟨k, h2p.symm⟩
    omega

open Classical in
theorem w406911 : w192437 := by
  intro F _ _ W p T h₁ h₂ h₃ hΔ hp h5 hT
  rw [w276481]
  refine w824584 _ _ _ _ (fun k hk => ?_) (w223172 _ _ _ _)
  obtain ⟨e, s, h, hQ, hs⟩ := w241942 W p T h₁ h₃ hp h5 hT k hk
  have hx : (k • T).xRep 0 = e := by simp [hQ, Affine.Point.xRep_some]
  have w459568 : s ^ 2 = e ^ 3 + W.a₄ * e + W.a₆ := by
    have h0 := h.1
    rw [Affine.equation_iff] at h0
    rw [h₁, h₂, h₃] at h0
    linear_combination h0
  rw [hx]
  exact w583943 F W.a₄ W.a₆ e s _ _ w459568 hs (RatFunc.isCoprime_num_denom _)
    (w223172 _ _ _ _)
    (w116815 W p T h₁ h₂ h₃ hT k hk e s h hQ)

end w387988
