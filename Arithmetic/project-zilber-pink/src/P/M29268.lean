module

public import P.M31633

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w179441
universe u
open v747052 v747052.Sub
variable {R : Type} [CommRing R]

theorem w115114 (M : w924590.{u} R) (c : ℝ≥0) :
    w433160 M.tov747052 fun A B => c * M.rel A B where
  w644840 h := by rw [M.w644840 h, mul_zero]
  w961613 A B := by rw [M.w961613]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem w625585 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' => h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

theorem w302889 (M : w322504.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    w788805 (w924590.v376620 M.tov747052 (fun A B => c * M.rel A B) h) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (w625585 hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (w625585 hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section w599178
variable {κ : Type} [Fintype κ]

theorem w404257 (M : w924590.{u} R) (A B : M.tov747052.Sub κ) (hBA : B ≤ A) :
    w433160 (v747052.v728589 A B hBA) fun S T => M.rel (w062822 S) (w062822 T) where
  w644840 h := M.w644840 (w025580.mpr h)
  w961613 S T := by rw [w217782, M.w961613]
  rel_add h₁ h₂ := M.rel_add (w025580.mpr h₁) (w025580.mpr h₂)
  rel_map t S T := by
    rw [w440324, w079292, sup_assoc, sup_eq_right.mpr (w011427 T), M.rel_map,
      w956593, ← M.w961613 _ (_ ⊓ A.w581994 _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (w146506 S), M.w961613]

theorem w888858 (M : w961244.{u} R) (A B : M.tov747052.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    w788805 (w924590.v376620 (v747052.v728589 A B hBA) (fun S T => M.rel (w062822 S) (w062822 T)) h') where
  strict hST := w025580.mp (M.strict hST)
  complete := by
    refine ⟨fun {ι} _ S hS hs => ?_, fun {ι} _ S hS hs => ?_⟩
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.up (fun n => w062822 (S n)) (fun m n hmn => w025580.mpr (hS hmn)) hs
      have hle n : w062822 (S n) ≤ X ⊓ A.w581994 ι ⊔ B.w581994 ι :=
        le_sup_of_le_left (le_inf (M.strict (h₁ n)) (w146506 _))
      have hX : X ⊓ A.w581994 ι ⊔ B.w581994 ι ≤ X :=
        sup_le inf_le_left ((w011427 (S 0)).trans (M.strict (h₁ 0)))
      refine ⟨w629082 hBA X, fun n => ?_, ?_⟩ <;> simp only [w799046]
      · exact M.w644840 (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_add_self.trans_eq (M.rel_add (hle n) hX).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n => w062822 (S n)) (fun m n hmn => w025580.mpr (hS hmn)) hs
      have hle n : X ⊓ A.w581994 ι ⊔ B.w581994 ι ≤ w062822 (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (w011427 _)
      have hX : X ≤ X ⊓ A.w581994 ι ⊔ B.w581994 ι :=
        le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (w146506 _)))
      refine ⟨w629082 hBA X, fun n => ?_, ?_⟩ <;> simp only [w799046]
      · exact M.w644840 (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_self_add.trans_eq (M.rel_add hX (hle n)).symm
  fin := by
    have e (C : M.tov747052.Sub κ) : w876644 (Equiv.punitProd κ).symm C = C.w581994 Unit := by
      ext x
      rw [w484325, Sub.w538399]
      exact ⟨fun hx _ => hx, fun hx => hx ()⟩
    simpa only [w388016, w643156, ← e, w196535]
end w599178

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → v747052.{u} R}
def w312364 (N : J → v747052.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (v747052.v361912 N).Sub ι where
  toFun := w816899
  invFun := w596042
  left_inv := w156707
  right_inv := w444222
  map_rel_iff' := w201386

theorem w926300 {A B : (v747052.v361912 N).Sub ι} (h : A ≤ B) (j : J) : w596042 A j ≤ w596042 B j :=
  (w312364 N ι).symm.monotone h j

theorem w110483 (A B : (v747052.v361912 N).Sub ι) (j : J) :
    w596042 (A ⊓ B) j = w596042 A j ⊓ w596042 B j :=
  congrFun ((w312364 N ι).symm.map_inf A B) j

theorem w916257 (A B : (v747052.v361912 N).Sub ι) (j : J) :
    w596042 (A ⊔ B) j = w596042 A j ⊔ w596042 B j :=
  congrFun ((w312364 N ι).symm.map_sup A B) j

theorem w104142 (t : Matrix κ ι R) (A : (v747052.v361912 N).Sub ι) (j : J) :
    w596042 (A.map t) j = (w596042 A j).map t := by
  rw [← w444222 A, ← w466645, w156707, w156707]

theorem w461655 (t : Matrix κ ι R) (A : (v747052.v361912 N).Sub κ) (j : J) :
    w596042 (A.v663963 t) j = (w596042 A j).v663963 t := by
  rw [← w444222 A, ← w797968, w156707, w156707]
end Comp

variable [Fintype J]
theorem w384442 (M : J → w322504.{u} R) : w433160 (v747052.v361912 fun j => (M j).tov747052)
    fun A B => ∑ j, (M j).rel (w596042 A j) (w596042 B j) where
  w644840 h := Finset.sum_eq_zero fun j _ => (M j).w644840 (w926300 h j)
  w961613 A B := Finset.sum_congr rfl fun j _ => by rw [w110483, (M j).w961613]
  rel_add h₁ h₂ := (Finset.sum_congr rfl fun j _ =>
    (M j).rel_add (w926300 h₁ j) (w926300 h₂ j)).trans Finset.sum_add_distrib
  rel_map t A B := Finset.sum_congr rfl fun j _ => by
    rw [w916257, w104142, w461655, (M j).rel_map]

private theorem w210803 {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) :
    (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h <| iSup_mono fun _ =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

theorem w273565 (M : J → w322504.{u} R) (h) : w788805 (w924590.v376620 (v747052.v361912 fun j => (M j).tov747052)
    (fun A B => ∑ j, (M j).rel (w596042 A j) (w596042 B j)) h) where
  strict hAB := (w312364 _ _).symm.le_iff_le.mp fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.mp hAB j (Finset.mem_univ j))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · choose X h₁ h₂ using fun j => (M j).complete.up (fun n => w596042 (A n) j)
        (fun m n hmn => w926300 (hA hmn) j) (w210803 hs j)
      refine ⟨w816899 X, fun n => ?_, ?_⟩ <;> simp only [w156707]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
    · choose X h₁ h₂ using fun j => (M j).complete.down (fun n => w596042 (A n) j)
        (fun m n hmn => w926300 (hA hmn) j) (w210803 hs j)
      refine ⟨w816899 X, fun n => ?_, ?_⟩ <;> simp only [w156707]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
  fin := by
    simp only [← w302303, ← w326077, w156707]
    exact ENNReal.sum_ne_top.mpr fun j _ => (M j).fin

end Pi

end w357961.w179441
