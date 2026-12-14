import P.M11548
import P.M51342
import P.M20955
import P.M13942

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w126933 : w815939 := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB hg X b S M hM
  have hC := hK.w482450
  choose T w894881 hTcard using fun i =>
    (S.w883876 hC.w807625 i).exists_subset_card_eq (2 * S.d i + 1).toNat
  have hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.w931005) ∉ S.v259673 := fun i P hP => w894881 i hP
  have hcard : ∀ i, 2 * S.d i < (T i).card := by
    intro i
    rw [hTcard i]
    have := Int.self_le_toNat (2 * S.d i + 1)
    omega
  set B : Finset S.w931005 := Finset.univ.sigma T with w332491
  choose y hy using hM.w571671
  have w217862 : ∀ β ∈ B, M.sp (y β) = β := by
    intro β hβ
    have hn : β ∉ S.v259673 := hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
    rcases hy β with h | h
    · exact h
    · rw [h, S.w104225.mp hn]
  have hinj : ∀ β ∈ B, ∀ β' ∈ B, y β = y β' → β = β' := by
    intro β hβ β' hβ' h
    rw [← w217862 β hβ, ← w217862 β' hβ', h]
  refine ⟨B.image y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
    rw [w217862 β hβ]
    exact hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
  · intro x hx x' hx' hxx'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
    rw [w217862 β hβ, w217862 β' hβ'] at hxx'
    rw [hxx']
  · intro ψ hψ
    have hreg : ∀ (q : X.R 2 0) β, (y β).v494659 0 (q.1 * M.gen X β ^ 2) := fun q β =>
      v819083.w738958 hK hB X b hM.pre q.2 (hy β)
    let e := B.equivFin
    let ev : X.R 2 0 →ₗ[Ω] Fin B.card → Ω :=
      { toFun := fun q k => (y (e.symm k).1).val (q.1 * M.gen X (e.symm k).1 ^ 2)
        map_add' := fun q q' => by
          funext k
          simp only [Submodule.coe_add, add_mul, Pi.add_apply]
          exact (y _).v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hreg q _) (hreg q' _)
        map_smul' := fun a q => by
          funext k
          simp only [Submodule.coe_smul, smul_mul_assoc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          exact (y _).v210575 hC a (hreg q _) }
    have hbound : ∀ q, b.1 (ψ q) ≤ v819083.v232916 b.1 (ev q) := by
      intro q
      refine (hψ q).trans ((v819083.w522136 hK hB hg X b hM T hT hcard y w217862 q.2).trans ?_)
      refine Finset.sup_le fun β hβ => ?_
      have := Finset.le_sup (f := fun k => b.1 (ev q k)) (Finset.mem_univ (e ⟨β, hβ⟩))
      simpa [ev, e, v819083.v232916] using this
    obtain ⟨c, hc1, w009678⟩ := v819083.v973109 b.1 (hK.w246212.norm Ω _ _ b.1) ev ψ hbound
    refine ⟨fun x => if h : M.sp x ∈ B then c (e ⟨M.sp x, h⟩) else 0, fun x => ?_, fun q => ?_⟩
    · dsimp only
      split_ifs
      · exact hc1 _
      · simp
    · rw [w009678 q, Finset.sum_image hinj, ← Finset.sum_coe_sort B, ← e.sum_comp]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h := w217862 β.1 β.2
      simp [ev, h]

end w439130.w893729.v024315
