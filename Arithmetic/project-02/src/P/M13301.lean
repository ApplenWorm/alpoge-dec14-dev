import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588

open Module
open scoped NNReal

namespace w729660

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem w390442 (hI : w831784 (v463997 (L := L) (t := t))) (ν : w267866 L t → V → ℝ≥0) :
    w180682 ν (⊥ : Submodule Ω V) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
  have w573381 : ∀ b, w907786 Ω (ν b) (v929462 (⊥ : Submodule Ω V)) = 1 := fun b => by
    simp only [w907786, Finset.univ_eq_empty, Finset.prod_empty, ciInf_const]
  unfold w180682
  simp only [w573381, w094607]
  exact hI.v665726

theorem w450593 (hI : w831784 (v463997 (L := L) (t := t))) :
    v463997 (fun _ : w267866 L t => w553964 1) = 0 := by
  simp only [w094607]
  exact hI.v665726

end w729660

open w729660 in
theorem w935131 : w117983 := by
  intro _ hM hS _ hP _ hL L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν A B hAB
  have hI := (hM L Ω t hb).w327158
  have hA : w092911 ν A := hS L Ω t hb V V V ν (A ⊔ B) A hAB le_sup_left
  have hB : w092911 ν B := hS L Ω t hb V V V ν (A ⊔ B) B hAB le_sup_right
  obtain ⟨hW, w000035⟩ := hP L Ω t hb V V V ν ν A B hA hB
  set μ : w267866 L t → V × V → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2
  let f : V × V →ₗ[Ω] V := LinearMap.coprod LinearMap.id LinearMap.id
  have hf : ∀ p : V × V, f p = p.1 + p.2 := fun p => by simp [f]
  have w428092 : (A.prod B).map f = A ⊔ B := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_id]
  have w585416 : v114827 (fun _ : w267866 L t => w553964 1) := by simp only [w094607]; exact w702783
  have hsum : ∀ b, ∀ v ∈ A.prod B, ν b (f v) ≤ 1 * μ b v := by
    rintro b ⟨x, y⟩ w573381
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp w573381
    obtain ⟨r, e, hs, hon⟩ := hAB.1 b
    rw [one_mul, hf]
    exact hon.v707039 (hs ▸ Submodule.mem_sup_left hx) (hs ▸ Submodule.mem_sup_right hy)
  have h1 := hL L Ω t hb (V × V) V V'' μ ν f (A.prod B) (fun _ => 1) hW (w428092 ▸ hAB)
    (fun _ => one_pos) w585416 hsum
  set K := A.prod B ⊓ LinearMap.ker f
  have hKW : w092911 μ K := hS L Ω t hb (V × V) V V μ (A.prod B) K hW inf_le_left
  have w406656 : K.map (LinearMap.fst Ω V V) = A ⊓ B := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, w573381, rfl⟩
      obtain ⟨w573381, hk⟩ := Submodule.mem_inf.mp w573381
      obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp w573381
      have hxy : x' = -y := eq_neg_of_add_eq_zero_left (by rw [LinearMap.mem_ker, hf] at hk; exact hk)
      refine Submodule.mem_inf.mpr ⟨hx, ?_⟩
      simp only [LinearMap.fst_apply]
      rw [hxy]
      exact B.neg_mem hy
    · intro hx
      obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
      refine ⟨(x, -x), Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hxA, B.neg_mem hxB⟩, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hf, add_neg_cancel]
  have w183725 : K ⊓ LinearMap.ker (LinearMap.fst Ω V V) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ w573381
    obtain ⟨w573381, h0⟩ := Submodule.mem_inf.mp w573381
    have hk := (Submodule.mem_inf.mp w573381).2
    rw [LinearMap.mem_ker, hf] at hk
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at h0
    simp only at hk h0
    subst h0
    rw [zero_add] at hk
    subst hk
    exact Submodule.zero_mem _
  have hfst : ∀ b, ∀ v ∈ K, ν b (LinearMap.fst Ω V V v) ≤ 1 * μ b v := fun b v _ => by
    rw [one_mul]
    exact le_sup_left
  have h2 := hL L Ω t hb (V × V) V V'' μ ν (LinearMap.fst Ω V V) K (fun _ => 1) hKW
    (w406656 ▸ hS L Ω t hb V V V ν (A ⊔ B) (A ⊓ B) hAB inf_le_sup) (fun _ => one_pos) w585416 hfst
  rw [w428092, w450593 hI, mul_zero, add_zero] at h1
  rw [w406656, w183725, w390442 hI, w450593 hI, mul_zero, add_zero, sub_zero] at h2
  linarith

end w439130.w902588
