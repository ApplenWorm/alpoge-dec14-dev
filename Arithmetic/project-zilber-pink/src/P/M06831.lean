module

public import P.M12741
public import P.M28404
import P.M91774

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w049257
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime]

abbrev w044751 (p m : ℕ) : w943200 p m := v642264 (v663444 0) m ⊔ v642264 (v663444 1) 1

theorem w991473 : (w044751 p m).FG := (w616680 _ _).sup (w616680 _ _)

omit [Fact p.Prime] in
theorem w493612 (a : w617383 p m) (i : ℕ) : v642264 a i ≤ .span _ {a} :=
  Submodule.span_singleton_smul_le _ _ _

omit [Fact p.Prime] in
theorem w263650 {a b : ℕ} (h : a ≠ b) (i : ℕ) : v642264 (v663444 a : w617383 p m) i ≤ hyp 1 b :=
  (w493612 _ i).trans <| Submodule.span_le.2 <| Set.singleton_subset_iff.2 <|
    w804277.w528877.2 (Finsupp.single_eq_of_ne' h)

theorem w170315 (i i' : ℕ) : Disjoint (v642264 (v663444 0 : w617383 p m) i) (v642264 (v663444 1) i') :=
  (w546812 1 0).disjoint.mono (w493612 _ i) (w263650 one_ne_zero i')

theorem w472223 :
    v642264 (v663444 0 : w617383 p m) (m + 1) ⊔ v642264 (v663444 0 + (p ^ m : ZMod (p ^ (m + 1))) • v663444 1) (m + 1) =
    w044751 p m ⊔ v642264 (v663444 0) (m + 1) := by
  rw [w044751, sup_right_comm, sup_eq_right.2 (w582036 _ m.le_succ), w103036, w103036, v642264,
    Nat.add_sub_cancel]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
  · exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup.2 ⟨_, neg_mem (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_span_singleton_self _, neg_add_cancel_left _ _⟩

theorem w263121 :
    v642264 (v663444 0 : w617383 p m) (m + 1) ⊓ v642264 (v663444 0 + (p ^ m : ZMod (p ^ (m + 1))) • v663444 1) (m + 1) =
    w044751 p m ⊓ v642264 (v663444 0) (m + 1) := by
  have e : (p : ZMod (p ^ (m + 1))) • (v663444 0 + (p : ZMod (p ^ (m + 1))) ^ m • v663444 1 : w617383 p m) =
      (p : ZMod (p ^ (m + 1))) • v663444 0 := by
    rw [smul_add, smul_smul, ← pow_succ', w389867.v534788 le_rfl, zero_smul, add_zero]
  rw [w044751, sup_inf_assoc_of_le _ (w582036 _ m.le_succ), (w170315 _ _).symm.eq_bot, sup_bot_eq,
    w103036, w103036, v642264, Nat.add_sub_cancel_left, pow_one]
  refine le_antisymm (fun v ⟨h0, h1⟩ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
      rw [← e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg (· 1) hb
  simp at h1
  obtain ⟨c, rfl⟩ := (w389867.w011503 le_rfl m a).1
    (w389867.w541646.2 (by simpa [mul_comm] using h1.symm))
  rw [Nat.add_sub_cancel_left, pow_one, mul_comm, mul_smul, e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {M : w322504.{0} (w702044 p)} {κ : ℝ} {ζ : w943200 p m → M.F} (h : w199202 m κ ζ)
include h

theorem w809191 : ζ (v642264 (v663444 0) m) ⊞₂ ζ (v642264 (v663444 1) 1) = ζ (w044751 p m) :=
  h.w161072 (.inl (w616680 _ _)) (.inl (w616680 _ _)) (w170315 _ _)

theorem w625695 :
    ζ (v642264 (v663444 0) (m + 1)) ⊞₂ ζ (v642264 (v663444 0 + (p ^ m : ZMod (p ^ (m + 1))) • v663444 1) (m + 1)) =
    ζ (w044751 p m) ⊞₂ ζ (v642264 (v663444 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (w616680 _ _)) (.inl (w616680 _ _)), w472223, w263121,
    ← h.mod _ _ (.inl w991473) (.inl (w616680 _ _))]

theorem w254586 {l : ℕ} (hl : l = 0 ∨ l = 1) :
    w560912.w746031 (ζ (v642264 (v663444 l) (m + 1))) (ζ (hyp 1 l)) (ζ (w044751 p m)) := by
  refine h.w990904 (w616680 _ _) (w995239 1 l) (by rw [w103036]; exact w546812 1 l) (.inl w991473)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (w582036 _ m.le_succ))
      (le_inf le_sup_right (w263650 one_ne_zero 1))
  · rw [sup_comm (w044751 p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (w263650 zero_ne_one m))
      (le_inf le_sup_right (w582036 _ (by omega)))

end w357961.w560388.w779380.w049257
