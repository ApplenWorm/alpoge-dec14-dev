module

public import P.M29834

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace w357961.w658596
open w919496 w694147

variable {L : Type*} [w694147 L]

theorem w333990 {x y : w560912 L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, x.step a ≤ y.step a) (a : ℝ) :
    x.step a ≤ y.step a := by
  refine w817567 y fun b hb => ?_
  obtain ⟨d, w811978, w700477, hda⟩ := hD.exists_between hb
  exact (x.anti hda.le).trans ((h d w811978).trans (y.anti w700477.le))

theorem w637883 {x : w560912 L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨_, ⟨c, rfl⟩, hmax⟩ := hx.exists_maximal (range_nonempty x.step)
  have hle : ∀ a, x.step a ≤ x.step c := fun a => by
    rcases le_total a c with h | h
    · exact hmax ⟨a, rfl⟩ (x.anti h)
    · exact x.anti h
  refine ⟨c, top_unique ?_⟩
  rw [← x.top]
  exact iSup_le hle

def w039207 (x : w560912 L) (S : L) : ℝ := sSup {b | S ≤ x.step b}

theorem w095722 (x : w560912 L) {a : ℝ} (ha : x.step a ≠ ⊥) :
    IsGreatest {b | x.step a ≤ x.step b} (w039207 x (x.step a)) := by
  have hbdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra hb
    refine ha (eq_bot_iff.2 ?_)
    rw [← x.bot]
    refine le_iInf fun c => ?_
    obtain ⟨b, hb', hcb⟩ := not_bddAbove_iff.1 hb c
    exact hb'.trans (x.anti hcb.le)
  refine ⟨w817567 x fun b hb => ?_, fun b hb => le_csSup hbdd hb⟩
  obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup (s := {b | x.step a ≤ x.step b})
    ⟨a, show x.step a ≤ x.step a from le_rfl⟩ hb
  exact hc.trans (x.anti hbc.le)

theorem w481693 {x : w560912 L} (hx : (range x.step).Finite) :
    ∃ B : Finset ℝ, (∃ b ∈ B, x.step b = ⊤) ∧
    ∀ a, x.step a ≠ ⊥ → ∃ b ∈ B, a ≤ b ∧ x.step a ≤ x.step b := by
  obtain ⟨c, hc⟩ := w637883 hx
  refine ⟨insert c (hx.toFinset.image (w039207 x)), ⟨c, Finset.mem_insert_self _ _, hc⟩,
    fun a ha => ?_⟩
  have h := w095722 x ha
  exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hx.mem_toFinset.2 ⟨a, rfl⟩)),
    h.2 (show x.step a ≤ x.step a from le_rfl), h.1⟩

theorem w761673 {x : w560912 L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨B, ⟨c, w536415, hc⟩, hB⟩ := w481693 hx
  have hcard : B.card = B.card - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨c, w536415⟩)).symm
  have hr : ∀ b ∈ B, ∃ i, B.orderEmbOfFin hcard i = b := fun b hb => by
    have : b ∈ Set.range (B.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact hb
    exact this
  refine ⟨B.card - 1, B.orderEmbOfFin hcard, (B.orderEmbOfFin hcard).strictMono, ?_, fun a => ?_⟩
  · obtain ⟨j, hj⟩ := hr c w536415
    refine top_unique ?_
    rw [← hc, ← hj]
    exact x.anti ((B.orderEmbOfFin hcard).monotone (Fin.zero_le j))
  · refine le_antisymm ?_ (iSup₂_le fun i hi => x.anti hi)
    by_cases ha : x.step a = ⊥
    · rw [ha]
      exact bot_le
    obtain ⟨b, hb, hab, hle⟩ := hB a ha
    obtain ⟨i, rfl⟩ := hr b hb
    exact hle.trans (le_iSup₂_of_le i hab le_rfl)

end w357961.w658596
