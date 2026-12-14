import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w976553 : w251048 := by
  intro hC hK w436837 hO L Ω F _ _ _ _ _ _ b S V hb hV f β y hn hβ hy
  have k := hK L Ω F b S V hb hV
  have ch := w436837 L Ω F b S V hb hV f hn.full
  have w069986 := (hO L Ω F b S V hb hV f hn).2.1
  let Y : ∀ i, S.K i := Function.update (fun i => algebraMap L _ (β.2.val y)) β.1 y
  have w590009 : Y β.1 = y := Function.update_self ..
  have w916073 : ∀ i, i ≠ β.1 → Y i = algebraMap L _ (β.2.val y) := fun i h => Function.update_of_ne h ..
  have w689860 : ∀ γ : S.w931005, γ = β ∨ γ = S.w224517 β → γ.2.v494659 0 (Y γ.1) ∧ γ.2.val (Y γ.1) = β.2.val y := by
    have h0 : β.2.v494659 0 (Y β.1) ∧ β.2.val (Y β.1) = β.2.val y := by rw [w590009]; exact ⟨hy, rfl⟩
    rintro γ (rfl | rfl)
    · exact h0
    · by_cases h : S.w224517 β = β
      · rw [h]; exact h0
      · rw [w916073 _ (S.other β h)]
        exact ⟨w877358.w133803 _ hC.w041664 _, w877358.w154774 _ hC.w633397 hC.w252861 hC.w041664 hC.w701526 _⟩
  let χ : S.w931005 → L := fun γ => if γ = β ∨ γ = S.w224517 β then 1 else 0
  have : ∀ i, ∃ q : S.K i, (i ≠ β.1 → i ≠ (S.w224517 β).1 → q = 0) ∧ ∀ P, V.w799124 f ⟨i, P⟩ → P.v494659 0 q ∧ P.v494659 0 (Y i * q) ∧
      (⟨i, P⟩ ∈ insert β S.v259673 → P.val q = χ ⟨i, P⟩ ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩) := fun i => by
    by_cases hi : i ≠ β.1 ∧ i ≠ (S.w224517 β).1
    · have v0 : ∀ P : w877358 L (S.K i), P.val 0 = 0 := fun P => (P.v089108 hC (Or.inl rfl)).2 (Or.inl rfl)
      refine ⟨0, fun _ _ => rfl, fun P _ => ⟨Or.inl rfl, Or.inl (mul_zero _), fun _ => ?_⟩⟩
      have : χ ⟨i, P⟩ = 0 := if_neg fun h => h.elim (fun h => hi.1 (congrArg Sigma.fst h)) fun h =>
        hi.2 (congrArg Sigma.fst h)
      simp [this, v0]
    obtain ⟨Q, hQ⟩ := w735181 hC ((k.w290733 i f).1 (ch.w290733 i)).2
    have fin : {P : w877358 L (S.K i) | V.w799124 f ⟨i, P⟩ ∧ (⟨i, P⟩ ∈ insert β S.v259673 ∨ ¬P.v494659 0 (Y i))}.Finite := by
      refine (((insert β S.v259673).finite_toSet.preimage
        (sigma_mk_injective (β := fun i => w877358 L (S.K i)) (i := i)).injOn).union
        (t := {P : w877358 L (S.K i) | ¬P.v494659 0 (Y i)}) ?_).subset fun P h => h.2.imp Finset.mem_coe.2 id
      by_cases h0 : Y i = 0
      · simp [h0, w877358.v494659]
      · exact (hC.w907986 _ _ _ h0).subset fun x h h1 => h (Or.inr h1.ge)
    obtain ⟨q, w087246, w105579⟩ := hC.w803016 L (S.K i) fin.toFinset Q (fun P => algebraMap L _ (χ ⟨i, P⟩))
      (fun P => 1 + |P.v121985 (Y i)|) fun hh => hQ (fin.mem_toFinset.1 hh).1
    refine ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ hi, fun P hP => ?_⟩
    by_cases hT : P ∈ fin.toFinset
    · have h1 := (w263539 hC P _ _).1 (P.w826404 (le_add_of_nonneg_right (abs_nonneg _)) (w087246 P hT))
      suffices P.v494659 0 (Y i * q) ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩ from ⟨h1.1, this.1, fun _ => ⟨h1.2, this.2⟩⟩
      by_cases h : (⟨i, P⟩ : S.w931005) = β ∨ ⟨i, P⟩ = S.w224517 β
      · have h2 := w689860 _ h
        exact ⟨by simpa using P.w058150 hC.w633397 h2.1 h1.1, by
          rw [P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h2.1 h1.1, h1.2, ← h2.2]⟩
      · have h2 := P.w058150 hC.w633397 (Or.inr (le_refl (P.v121985 (Y i)))) (w087246 P hT)
        rw [← w263539 hC]
        simp only [χ, if_neg h, map_zero, sub_zero, mul_zero] at h2 ⊢
        exact P.w826404 (by have := neg_abs_le (P.v121985 (Y i)); omega) h2
    · have h1 := w105579 P hT (by rintro rfl; exact hQ hP)
      have h2 := not_or.1 fun h => hT (fin.mem_toFinset.2 ⟨hP, h⟩)
      exact ⟨h1, by simpa using P.w058150 hC.w633397 (not_not.1 h2.2) h1, fun h => absurd h h2.1⟩
  choose q q0 hq using this
  have sym : ∀ γ, χ γ = χ (S.w224517 γ) := fun γ => by
    refine if_congr (or_comm.trans (or_congr ?_ S.w818513.eq_iff.symm)) rfl rfl
    exact ⟨fun h => by rw [h]; exact S.w460929 β, fun h => by rw [← h]; exact (S.w460929 γ).symm⟩
  have nd := fun γ (hγ : γ ∈ S.v259673) => (hq γ.1 γ.2 (hn.glue γ hγ).1).2.2 (Finset.mem_insert_of_mem hγ)
  obtain ⟨s, hs, e1⟩ := w069986 q (fun γ hγ => (hq _ _ hγ).1) fun γ hγ => by
    rw [(nd γ hγ).1, (nd _ (S.w093545.2 hγ)).1]; exact sym γ
  obtain ⟨a, ha, e2⟩ := w069986 (fun i => Y i * q i) (fun γ hγ => (hq _ _ hγ).2.1) fun γ hγ => by
    rw [(nd γ hγ).2, (nd _ (S.w093545.2 hγ)).2]; exact congrArg _ (sym γ)
  refine ⟨s, hs, a, ha, ?_, fun i h1 h2 => (hV.w156057 _ _ (hs.2 i)).1 (by rw [e1, q0 i h1 h2]), by rw [e1, e2, w590009],
    fun h => by rw [e1, e2, w916073 _ (S.other β (S.w842525.1 h)), Algebra.smul_def]⟩
  unfold w815563.ev
  rw [e1, ((hq β.1 β.2 hβ).2.2 (Finset.mem_insert_self _ _)).1]
  exact if_pos (Or.inl rfl)

end w439130.w902588.w984841
