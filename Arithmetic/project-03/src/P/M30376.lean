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

def v113546 (A B : 𝓛.w421579) (t : Fin (𝓛.H + 2)) : 𝓛.w421579 := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma w730774 (c : Fin (𝓛.H + 1)) (s s' : 𝓛.w421579) :
    (𝓛.w919249 c s).2 = (𝓛.w919249 c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma w403002 (A B : 𝓛.w421579) (sg : Fin (𝓛.H + 2) → 𝓛.w421579) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.w919249 c (sg c.castSucc)).2 = (𝓛.w919249 c (sg c.succ)).2) ↔ sg = 𝓛.v113546 A B := by
  simp only [w730774]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold v113546
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [v113546]
    · funext g p; simp [v113546, p.1.1.2]
    · have w713276 := Fin.val_ne_of_ne hp
      simp only [v113546, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma w696166 (A B : 𝓛.w421579) (c : Fin (𝓛.H + 1)) :
    (𝓛.w919249 c (𝓛.v113546 A B c.castSucc)).1 = (𝓛.w919249 c A).1 := by
  funext g p; simp [w919249, v113546]

lemma w381028 (A B : 𝓛.w421579) (c : Fin (𝓛.H + 1)) :
    (𝓛.w919249 c (𝓛.v113546 A B c.succ)).1 = (𝓛.w919249 c B).1 := by
  funext g p; simp [w919249, v113546]

lemma w304020 (A B : 𝓛.w421579) (G : Fin (𝓛.H + 1) → 𝓛.w585698 → 𝓛.w585698 → w654877) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.w421579, v777704 (sg 0 = A) * v777704 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.w919249 c (sg c.castSucc)).1 (𝓛.w919249 c (sg c.succ)).1 *
        v777704 ((𝓛.w919249 c (sg c.castSucc)).2 = (𝓛.w919249 c (sg c.succ)).2) =
      ∏ c, G c (𝓛.w919249 c A).1 (𝓛.w919249 c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.w421579, v777704 (sg 0 = A) * v777704 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.w919249 c (sg c.castSucc)).1 (𝓛.w919249 c (sg c.succ)).1 *
        v777704 ((𝓛.w919249 c (sg c.castSucc)).2 = (𝓛.w919249 c (sg c.succ)).2) =
      v777704 (sg = 𝓛.v113546 A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.w919249 c (sg c.castSucc)).1 (𝓛.w919249 c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, w781523, w123454, mul_comm (∏ c, _), ← mul_assoc, w123454,
      w279204 (𝓛.w403002 A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, w967944]
  simp only [w696166, w381028]
end w412838

end
end w357961.v810778
