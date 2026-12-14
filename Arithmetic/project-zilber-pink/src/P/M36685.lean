import P.M45090
import P.M00438

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w864864
open LieAlgebra LieModule Module

section
variable {F L : Type} [Field F] [CharZero F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
  [IsKilling F L]

def w816339 (H : LieSubalgebra F L) [H.IsCartanSubalgebra] (K : LieSubalgebra F L) : Set (H → F) :=
  {χ | ∃ e ∈ rootSpace H χ, e ≠ 0 ∧ e ∈ K}
variable {H : LieSubalgebra F L} [H.IsCartanSubalgebra] {K : LieSubalgebra F L}

theorem v122109 {α : Weight F H L} (z : α.IsNonZero) (h : ⇑α ∈ w816339 H K) : ∀ a ∈ rootSpace H α, a ∈ K := by
  obtain ⟨e, e1, e0, eK⟩ := h
  intro a ha
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, e1⟩ : rootSpace H α) (fun h => e0 (congrArg Subtype.val h))).1
    (IsKilling.finrank_rootSpace_eq_one α z) ⟨a, ha⟩
  have : c • e = a := congrArg Subtype.val hc
  exact this ▸ K.smul_mem c eK

theorem v480196 [IsKilling F K] (le : H ≤ K) {χ : H → F} (h : χ ∈ w816339 H K) : -χ ∈ w816339 H K := by
  obtain ⟨e, e1, e0, eK⟩ := h
  by_contra n
  let N : LieSubmodule F H L := { K.toSubmodule with lie_mem := fun {h _} hy => K.lie_mem (le h.2) hy }
  have k : ∀ x ∈ N, ∃ hx : x ∈ K, killingForm F K ⟨e, eK⟩ ⟨x, hx⟩ = 0 := by
    intro x hx
    rw [eq_iSup_inf_genWeightSpace (N := N)] at hx
    refine LieSubmodule.iSup_induction _ (motive := fun x => ∃ hx : x ∈ K, killingForm F K ⟨e, eK⟩ ⟨x, hx⟩ = 0) hx
      (fun β y hy => ?_) ⟨K.zero_mem, map_zero _⟩ ?_
    · obtain ⟨w437723, w773347⟩ := (LieSubmodule.mem_inf _ _ _).1 hy
      refine ⟨w437723, by_contra fun c => n ⟨y, ?_, ?_, w437723⟩⟩
      · have : -χ = β := funext fun h => by
          have i := traceForm_apply_lie_apply' F K K ⟨h, le h.2⟩ ⟨e, eK⟩ ⟨y, w437723⟩
          rw [show ⁅(⟨h, le h.2⟩ : K), (⟨e, eK⟩ : K)⁆ = χ h • (⟨e, eK⟩ : K) from
              Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace e1 h),
            show ⁅(⟨h, le h.2⟩ : K), (⟨y, w437723⟩ : K)⁆ = β h • (⟨y, w437723⟩ : K) from
              Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace w773347 h),
            map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at i
          exact mul_right_cancel₀ c (by rw [Pi.neg_apply]; linear_combination -i)
        rw [this]; exact w773347
      · rintro rfl; exact c (map_zero _)
    · rintro a b ⟨a1, a2⟩ ⟨w747348, w583709⟩
      exact ⟨K.add_mem a1 w747348, (map_add _ (⟨a, a1⟩ : K) ⟨b, w747348⟩).trans (by rw [a2, w583709, add_zero])⟩
  have : (⟨e, eK⟩ : K) ∈ LinearMap.ker (killingForm F K) := LinearMap.ext fun x => (k x.1 x.2).snd
  rw [IsKilling.ker_killingForm_eq_bot] at this
  exact e0 (congrArg Subtype.val ((Submodule.mem_bot F).1 this))

theorem top [IsKilling F K] (le : H ≤ K) (q : ∀ α : Weight F H L, ⇑α ∈ AddSubgroup.closure (w816339 H K)) (x : L) : x ∈ K := by
  classical
  let P := IsKilling.rootSystem H
  let S : Set H.root := {i | ⇑i.1 ∈ w816339 H K}
  have g : ∀ χ ∈ w816339 H K, ∃ l : List H.root, (∀ j ∈ l, j ∈ S) ∧ ⇑(l.map P.root).sum = χ := fun χ h => by
    by_cases z : χ = 0
    · exact ⟨[], by simp, z.symm⟩
    · have nb : genWeightSpace L χ ≠ ⊥ := by
        obtain ⟨e, e1, e0, -⟩ := h
        intro b
        rw [rootSpace, b] at e1
        exact e0 ((LieSubmodule.mem_bot _).1 e1)
      refine ⟨[⟨⟨χ, nb⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩⟩], fun j hj => ?_, ?_⟩
      · rw [List.mem_singleton.1 hj]; exact h
      · rw [List.map_singleton, List.sum_singleton]; rfl
  have w222901 : ∀ χ ∈ AddSubgroup.closure (w816339 H K), ∃ l : List H.root, (∀ j ∈ l, j ∈ S) ∧ ⇑(l.map P.root).sum = χ := by
    intro χ h
    induction h using AddSubgroup.closure_induction'' with
    | mem a h => exact g a h
    | neg_mem a h => exact g _ (v480196 le h)
    | zero => exact ⟨[], by simp, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨l, l1, rfl⟩ := ha
      obtain ⟨m, m1, rfl⟩ := hb
      exact ⟨l ++ m, fun j hj => (List.mem_append.1 hj).elim (l1 j) (m1 j), by rw [List.map_append, List.sum_append]; rfl⟩
  have all : ∀ i, i ∈ S := fun i => by
    obtain ⟨l, l1, w079641⟩ := w222901 _ (q i.1)
    refine w048593 P S (fun i hi k e => ?_) (fun i hi j hj k e => ?_) l l1 i (DFunLike.coe_injective w079641.symm)
    · have : ⇑k.1 = -⇑i.1 := congrArg DFunLike.coe e
      show ⇑k.1 ∈ w816339 H K
      rw [this]; exact v480196 le hi
    · have e' : ⇑k.1 = ⇑i.1 + ⇑j.1 := congrArg DFunLike.coe e
      obtain ⟨a, a1, b, w747348, n⟩ := IsKilling.exists_mem_rootSpace_lie_ne_zero (β := j.1) (H.isNonZero_coe_root i)
        (e' ▸ k.1.genWeightSpace_ne_bot)
      show ⇑k.1 ∈ w816339 H K
      rw [e']
      exact ⟨_, lie_mem_genWeightSpace_of_mem_genWeightSpace a1 w747348, n,
        K.lie_mem (v122109 (H.isNonZero_coe_root i) hi a a1) (v122109 (H.isNonZero_coe_root j) hj b w747348)⟩
  have hx : x ∈ (⊤ : LieSubmodule F H L) := trivial
  rw [← iSup_genWeightSpace_eq_top' F H L] at hx
  refine LieSubmodule.iSup_induction _ (motive := fun x => x ∈ K) hx (fun α y hy => ?_) K.zero_mem fun _ _ => K.add_mem
  by_cases z : α.IsNonZero
  · exact v122109 z (all ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩⟩) y hy
  · have : y ∈ rootSpace H 0 := (show ⇑α = 0 from not_not.1 z) ▸ hy
    rw [rootSpace_zero_eq] at this
    exact le this
end

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem w846290 : w006804 := by
  intro F ι _ _ _ _ _ 𝔱 𝔥 𝔫 𝔲 Γ hu h1 h2 h3 h4 h5 w911673 hΓ ho
  haveI w292208 := w193522 W.w345583 F ι 𝔱 𝔥 𝔫 𝔲 Γ hu h1 h2 h3 h5 w911673 (fun γ g => (hΓ γ g).2) ho
  haveI := w434446 W.w345583 F ι 𝔱 𝔥 𝔫 𝔲 Γ hu h1 h2 h3 h4 h5 w911673 (fun γ g => (hΓ γ g).1) ho
  haveI := w527285 (h1.trans h2) h4 h5
  haveI := isKilling_of_equiv (LieSubalgebra.equivOfLe h2)
  refine ⟨le_antisymm h2 fun x hx => (LieSubalgebra.mem_ofLe h2 ⟨x, hx⟩).1 (top (H := w841301 𝔱 𝔫)
    (fun a ha => (LieSubalgebra.mem_ofLe h2 a).2 (h1 ha)) (fun α => AddSubgroup.closure_mono ?_ (w319169 𝔱 𝔫 𝔥
      (fun μ x hx => w652417 Γ (fun γ g => (hΓ γ g).1) ho (w958545 𝔱 𝔫 𝔥 h1 h2 μ) (w885415 𝔱 𝔫 _) x (h3 hx)) α)) _), w292208⟩
  rintro χ ⟨e, e1, e0, e2⟩
  exact ⟨e, e1, e0, (LieSubalgebra.mem_ofLe h2 e).2 e2⟩

end w581521.w260135.w864864
