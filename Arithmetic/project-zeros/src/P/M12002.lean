module

public import P.M42866
public import P.M95133
public import P.M79479
public import P.M91148
public import P.M73081

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w814698 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      w530770 (E.S.v040221 (F.w292559 j)) (E.S.v040221 (F.w351293 w)) ≤ (E.Z ^ k)⁻¹ ∧ -(E.Z ^ k)⁻¹ ≤ w530770 (F.w292559 j) (F.w351293 w) := by
  intro κ k
  obtain ⟨k', c₁, w298347⟩ := w922576 (L := L) (κ + 1) k
  obtain ⟨c₂, w528665⟩ := w230596 hH k'
  obtain ⟨c₃, w363919⟩ := w641658 (L := L)
  obtain ⟨c₄, w524708⟩ := w222355 (L := L) κ
  obtain ⟨w319233, w617340⟩ := w147515.w452350 (L := L)
  obtain ⟨c₆, w270582⟩ := w147515.w996297 hH κ k
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max w319233 c₆)))), ?_⟩
  intro E hE F hM w j hw1 w192477
  refine ⟨?_, w270582 E (v364617.mono (by simp) hE) F hM w j hw1 w192477⟩
  obtain ⟨w604799, w910240, -, -⟩ := w363919 E (v364617.mono (by simp) hE) F
  obtain ⟨w682692, -⟩ := w528665 E (v364617.mono (by simp) hE) F
  obtain ⟨w985800, -, w254702⟩ := w524708 E (v364617.mono (by simp) hE) F hM w hw1
  obtain ⟨Ê, w542075, w201515⟩ := w617340 E (v364617.mono (by simp) hE) F j
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hm1 : (1 : ℝ) ≤ F.m := by exact_mod_cast F.w562341
  have hrm : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have w677183 : (F.m : ℝ) ≤ E.Z := F.w032480
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_unit, Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have w347094 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h4 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have w934531 : 2 * E.Z ≤ E.Z ^ 3 := by
      have : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
      rw [this]
      nlinarith
    push_cast
    linarith
  have w844594 : E.w295295 (fun _ : Unit => E.w947723 F.X (F.w220291 j)) :=
    w063112.w523873 ((w180326 F).2.2.1 j) (Equiv.funUnique Unit _).symm
  have key := w298347 E (v364617.mono (by simp) hE) (ν := Unit) F.m (2 * F.r) (fun _ => F.c) (fun _ => F.q)
    (fun _ => E.w947723 F.X (F.w220291 j)) (fun _ => Ê) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.w220291 i.1 ω))
    (F.w351293 w) hcard w677183 w347094 (fun _ => w604799 F.c (by simp) F.q (by simp)) (fun _ => w682692)
    (fun _ => w910240 F.q (by simp)) w844594 w542075 (fun _ => w201515) w985800 w254702 (w147515.w922665 E F w j w192477)
  have hsum : E.w158919 (fun _ : Unit => F.c) (fun _ => F.q) (fun _ => E.w947723 F.X (F.w220291 j)) = F.w292559 j := by
    simp only [w158919, Finset.univ_unique, w068635, w958371.w292559]
  rw [hsum] at key
  exact key

end w920300.w541013

end
