import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w744811

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w581092 {t : Ω}
    (hA : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b)
    {J : Type} (s : Finset J) (p : J → w267866 L t → Prop) (hp : ∀ j ∈ s, w181039 (p j)) :
    w181039 fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ j hj => by simp at hj⟩
  | @insert j s hj ih =>
    obtain ⟨a, ha, h⟩ := hA _ _ (hp j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hp j' (Finset.mem_insert_of_mem hj'))
    refine ⟨a, ha, fun b hb j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · exact (h b hb).1
    · exact (h b hb).2 j' hj'

theorem v588512 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro hc
  have h := X.hD
  rw [hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

theorem w862103 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (c : Ω) :
    ¬w549286 b w (algebraMap Ω F c) := by
  intro h
  have h' := (h c).2
  rw [sub_self, map_zero] at h'
  exact (zero_lt_one.trans_le (le_max_left 1 (b c))).ne' h'.symm

theorem v255836 (X : Frame Ω F) : LinearIndependent Ω ![(1 : F), X.x] := by
  rw [LinearIndependent.pair_iff]
  intro s u w905690
  by_cases hu : u = 0
  · subst hu
    simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, mul_one] at w905690
    exact ⟨(map_eq_zero_iff _ (algebraMap Ω F).injective).1 w905690, rfl⟩
  · exfalso
    apply v588512 X (-(s / u))
    have hu' : algebraMap Ω F u ≠ 0 := (map_ne_zero _).2 hu
    simp only [Algebra.smul_def, mul_one] at w905690
    rw [map_neg, map_div₀]
    field_simp
    linear_combination w905690

theorem w984228 (f : Fin 2 → ℝ≥0) : Finset.univ.sup f = f 0 ⊔ f 1 := by
  rw [Fin.univ_succ]
  simp

theorem w713402 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (h : w430315 b w ![(1 : F), x]) : w549286 b w x := by
  intro c
  have h1 := h ![c, 0]
  have h2 := h ![-c, 1]
  rw [w984228] at h1 h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
    mul_one, map_zero, zero_mul, add_zero, map_neg, map_one, one_mul, Valuation.map_neg] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  rw [sub_eq_neg_add, h2, sup_comm]

end w744811

theorem w744811 : w527267 := by
  intro k w287946 w905552 L Ω F _ _ _ _ _ _ t h X Φ
  classical
  have hA := (k.w453110 h).both
  set B : Finset Ω := insert 0 (insert 1 (X.K.support.image fun y => y.val X.x)) with w332491
  have w871779 : ((0 : Ω), (1 : Ω)) ∈ B.offDiag := by
    simp [B, Finset.mem_offDiag]
  have w068587 : B.offDiag.Nonempty := ⟨_, w871779⟩
  have w092302 : ∀ y : w877358 Ω F, y.v494659 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_insert, Finset.mem_image, Finsupp.mem_support_iff]
    exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have w947021 := k.w533053 L Ω F t h X.x B
  have hon : w181039 fun b : w267866 L t => ∀ u ∈ Φ, ∀ w, w549286 b.1 w u → w549286 b.1 w X.x := by
    refine w744811.w581092 hA Φ (fun u b => ∀ w, w549286 b.1 w u → w549286 b.1 w X.x)
      fun u _ => ?_
    by_cases hu : ∃ c, u = algebraMap Ω F c
    · obtain ⟨c, rfl⟩ := hu
      exact ⟨1, one_ne_zero, fun b _ w hw => absurd hw (w744811.w862103 _ _ c)⟩
    · obtain ⟨a, ha, hh⟩ := w287946 L Ω F t h u 2 ![1, X.x] (fun c hc => hu ⟨c, hc⟩) (w744811.v255836 X)
      exact ⟨a, ha, fun b hb w hw => w744811.w713402 _ _ _ (hh b hb w hw)⟩
  obtain ⟨a, ha, hh⟩ := hA _ _ w947021 hon
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨hfl, hgu⟩ := hh b hb
  obtain ⟨S, M, hM, w573381, w925635⟩ := k.tree L Ω F b.1 (k.v830802 h b) X B w068587 w092302
  have w363338 : ∀ w, w549286 b.1 w X.x ↔ ∃ i, M.v i = w := fun w => by
    rw [w573381 w]
    constructor
    · intro hw
      exact ⟨_, w871779, (hfl _ w871779 w).2 hw⟩
    · rintro ⟨π, hπ, hw⟩
      exact (hfl π hπ w).1 hw
  have hno : ∀ β : S.w931005, S.w224517 β = β := by
    intro β
    by_contra w713276
    have hβ : β ∈ S.v259673 := by simp [w753444.v259673, w713276]
    obtain ⟨c, hc⟩ := w925635 β hβ
    have g1 := ((w363338 _).2 ⟨β.1, rfl⟩ c).2
    have g2 := ((w363338 _).2 ⟨(S.w224517 β).1, rfl⟩ c).2
    exact hc (g1.trans g2.symm)
  have hconn : S.w591428 := k.connect L Ω F b.1 (k.v830802 h b) X S M hM
  have hsub : Subsingleton S.ι := ⟨fun i j => by
    have hi := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [hno β]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := by rw [hi]; trivial
    exact (Set.mem_singleton_iff.1 hj).symm⟩
  refine ⟨S, M, hM, fun u hu β => ?_, hsub, w363338⟩
  exact w905552 L Ω F t h X b S M hM.pre u (fun w hw => (w363338 w).1 (hgu u hu w hw)) β

end w439130.w893729.v084879
