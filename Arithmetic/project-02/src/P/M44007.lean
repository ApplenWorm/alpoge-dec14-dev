import P.M26994
import P.M85140

namespace w439130.w902588.w880667

open Module
open scoped Classical NNReal

theorem w422084 : w305950 := by
  intro cl sk ev L _ S ε E γ T hε hγ hT h1 h2
  obtain ⟨t, ht, ho, hp, hc⟩ := w939607 S.w224517 S.v259673 (fun β h => S.w093545.2 h) (fun β _ => S.w460929 β)
    (fun β h => S.w842525.1 h) (fun β => β.1 ∉ T) fun β h => (em (β.1 ∈ T)).symm.imp_right (hT β h)
  have reg : ∀ β ∈ S.v259673, ∀ q : w169090 L (E β.1), β.2.v494659 0 (q.1 * γ β) := fun β h q => by
    simpa using β.2.w058150 cl.w633397 ((cl.w335429 _ _ _ _).1 q.2 β.2) (Or.inr (hγ β h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (∀ i, w169090 L (E i)) →ₗ[L] t → L, ∀ q β,
      Φ q β = β.1.2.val (q β.1.1 * γ β) - ε * (S.w224517 β).2.val (q (S.w224517 β).1 * γ (S.w224517 β)) := ⟨
    { toFun := fun q β => β.1.2.val (q β.1.1 * γ β) - ε * (S.w224517 β).2.val (q (S.w224517 β).1 * γ (S.w224517 β))
      map_add' := fun q q' => funext fun β => by
        have a := fun δ h => w877358.v854966 _ cl.w633397 cl.w252861 cl.w041664 cl.w701526 (reg δ h (q _)) (reg δ h (q' _))
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, a _ (ht β.2), a _ (S.w093545.2 (ht β.2))]
        ring
      map_smul' := fun c q => funext fun β => by
        have a := fun δ h => w877358.v210575 _ cl c (reg δ h (q _))
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, a _ (ht β.2), a _ (S.w093545.2 (ht β.2)),
          RingHom.id_apply, smul_eq_mul]
        ring }, fun _ _ => rfl⟩
  let ι : (∀ i, w169090 L (E i)) →ₗ[L] ∀ i, S.K i := .pi fun i => (w169090 L (E i)).subtype ∘ₗ .proj i
  have inj : Function.Injective ι := fun q q' h => funext fun i => Subtype.ext (congrFun h i)
  have ker : S.w993481 ε E γ = (LinearMap.ker Φ).map ι := by
    ext q
    refine ⟨fun h => ⟨fun i => ⟨q i, h.1 i⟩, funext fun β => (hΦ _ _).trans (sub_eq_zero.2 (h.2 β (ht β.2))), rfl⟩,
      ?_⟩
    rintro ⟨q, hq, rfl⟩
    have h0 : ∀ β ∈ t, β.2.val (q β.1 * γ β) = ε * (S.w224517 β).2.val (q (S.w224517 β).1 * γ (S.w224517 β)) := fun β c =>
      sub_eq_zero.1 ((hΦ q ⟨β, c⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
    refine ⟨fun i => (q i).2, fun β hβ => ?_⟩
    change β.2.val (q β.1 * γ β) = ε * (S.w224517 β).2.val (q (S.w224517 β).1 * γ (S.w224517 β))
    by_cases c : β ∈ t
    · exact h0 β c
    · rw [h0 (S.w224517 β) (by simpa [c] using ho β hβ), S.w460929, ← mul_assoc, hε, one_mul]
  have on : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun c => by
    have : ∀ i, ∃ q ∈ w169090 L (E i), ∀ P, ⟨i, P⟩ ∈ S.v259673 →
        P.val (q * γ ⟨i, P⟩) = if h : (⟨i, P⟩ : S.w931005) ∈ t then c ⟨_, h⟩ else 0 := fun i => by
      by_cases hi : i ∈ T
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [dif_neg fun h => hp _ h hi, zero_mul, P.v089108 cl (P.w919951 0)]
        exact P.w919951 1
      · obtain ⟨Z, w512847, cd⟩ : ∃ Z : Finset (w877358 L (S.K i)), (∀ P, P ∈ Z ↔ ⟨i, P⟩ ∈ S.v259673) ∧ Z.card = S.val i := by
          refine ⟨S.v259673.preimage (@Sigma.mk _ (fun i => w877358 L (S.K i)) i) sigma_mk_injective.injOn,
            fun P => Finset.mem_preimage, ?_⟩
          rw [Finset.card_preimage, w753444.val]
          exact congrArg Finset.card (Finset.ext fun β => by simp [Set.range_sigmaMk])
        have w694113 := (sk L S).1 i
        have w033666 := h2 i hi
        obtain ⟨q, hq, h⟩ := ev L _ (E i) Z (fun P => γ ⟨i, P⟩)
          (fun P => if h : (⟨i, P⟩ : S.w931005) ∈ t then c ⟨_, h⟩ else 0) (fun P h => hγ ⟨i, P⟩ ((w512847 P).1 h)) (by omega)
        exact ⟨q, hq, fun P hP => h P ((w512847 P).2 hP)⟩
    choose q hq h using this
    refine ⟨fun i => ⟨q i, hq i⟩, funext fun β => ?_⟩
    rw [hΦ, h _ _ (ht β.2), h _ _ (S.w093545.2 (ht β.2)), dif_pos β.2, dif_neg ((ho _ (ht β.2)).1 β.2), mul_zero,
      sub_zero]
  have := fun i => cl.w581873 L _ (E i)
  have e1 := Φ.finrank_range_add_finrank_ker
  rw [on, finrank_top, finrank_pi, Fintype.card_coe, finrank_pi_fintype] at e1
  rw [ker, Submodule.span_eq, ← (Submodule.equivMapOfInjective ι inj _).finrank_eq]
  have e2 : ∀ i, 2 * (E i).v957260 - S.d i = 2 * finrank L (w169090 L (E i)) - S.val i := fun i => by
    have w694113 := (sk L S).1 i
    rw [cl.w556807 L _ (E i) ((em (i ∈ T)).elim (h1 i) fun h => by have := h2 i h; omega)]
    omega
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    S.v659030]
  omega

end w439130.w902588.w880667
