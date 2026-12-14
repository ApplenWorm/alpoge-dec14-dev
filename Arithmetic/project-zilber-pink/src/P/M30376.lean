module

public import P.M36468

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w412838
variable (𝓛 : w412838)

def v113546 (A B : 𝓛.w421579) (t : Fin (𝓛.H + 2)) : 𝓛.w421579 :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma w730774 (c : Fin (𝓛.H + 1)) (s s' : 𝓛.w421579) :
    (𝓛.w919249 c s).2 = (𝓛.w919249 c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [w919249, Equiv.coe_fn_mk]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g ⟨k, q, j⟩
    exact h g _ (Fin.succAbove_ne c k)

lemma w403002 (A B : 𝓛.w421579) (sg : Fin (𝓛.H + 2) → 𝓛.w421579) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.w919249 c (sg c.castSucc)).2 = (𝓛.w919249 c (sg c.succ)).2) ↔
    sg = 𝓛.v113546 A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.w730774 c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := by
      intro t
      induction t using Fin.induction with
      | zero => intro _; rw [h0]
      | succ c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [← hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := by
      intro t
      induction t using Fin.reverseInduction with
      | last => intro _; rw [hl]
      | cast c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    simp only [v113546]
    split_ifs with ht
    exacts [hB t ht, hA t (not_lt.1 ht)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.w730774 c _ _).2 fun g p hp => ?_⟩
    · funext g p; simp [v113546]
    · funext g p; exact if_pos p.1.1.isLt
    · have := Fin.val_ne_of_ne hp
      simp only [v113546, Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

lemma w304020 (A B : 𝓛.w421579) (G : Fin (𝓛.H + 1) → 𝓛.w585698 → 𝓛.w585698 → w654877) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.w421579, v777704 (sg 0 = A) * v777704 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.w919249 c (sg c.castSucc)).1 (𝓛.w919249 c (sg c.succ)).1 *
        v777704 ((𝓛.w919249 c (sg c.castSucc)).2 = (𝓛.w919249 c (sg c.succ)).2) =
      ∏ c, G c (𝓛.w919249 c A).1 (𝓛.w919249 c B).1 := by
  conv_lhs => enter [2, sg]; rw [prod_mul_distrib, w781523, ← mul_assoc, mul_right_comm,
    w123454, w123454, w279204 (𝓛.w403002 A B sg)]
  rw [w967944]
  refine prod_congr rfl fun c _ => congrArg₂ (G c) ?_ ?_ <;> funext g p <;> simp [w919249, v113546]
end w412838

end
end w357961.v810778
