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

theorem w115114 (M : w924590.{u} R) (c : ℝ≥0) : w433160 M.tov747052 fun A B => c * M.rel A B where
  w644840 h := by rw [M.w644840 h, mul_zero]
  w961613 A B := by rw [M.w961613]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem w625585 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem w610840 (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem w302889 (M : w322504.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    w788805 (w924590.v376620 M.tov747052 (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (w625585 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), w610840 c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (w625585 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), w610840 c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section w599178
variable {κ : Type} [Fintype κ]

theorem w404257 (M : w924590.{u} R) (A B : M.tov747052.Sub κ) (hBA : B ≤ A) :
    w433160 (v747052.v728589 A B hBA) fun S T => M.rel (w062822 S) (w062822 T) where
  w644840 h := M.w644840 (w025580.2 h)
  w961613 S T := by rw [w217782, M.w961613]
  rel_add h h' := M.rel_add (w025580.2 h) (w025580.2 h')
  rel_map t S T := by
    rw [w440324, w079292, w956593, sup_assoc, sup_eq_right.2 (w011427 T), M.rel_map]
    refine M.v518576 ?_
    rw [inf_comm (Sub.v663963 _ _), ← inf_assoc, inf_eq_left.2 (w146506 S)]

theorem w888858 (M : w961244.{u} R) (A B : M.tov747052.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    w788805 (w924590.v376620 (v747052.v728589 A B hBA) (fun S T => M.rel (w062822 S) (w062822 T)) h') where
  strict e := w025580.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => w062822 (S n)) (fun _ _ l => w025580.2 (hS l)) hb
        have low : B.w581994 _ ≤ X := (w011427 (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.w581994 _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.w895721 X (w146506 (S n))
        refine ⟨w629082 hBA X, ?_⟩
        change (∀ n, M.rel _ (w062822 _) = 0) ∧ Tendsto (fun n => M.rel (w062822 _) _) _ _
        rw [w384060 low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => w062822 (S n)) (fun _ _ l => w025580.2 (hS l)) hb
        have high : X ≤ A.w581994 _ := (M.strict (h₀ 0)).trans (w146506 (S 0))
        have low : B.w581994 _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.w473026 (w011427 (S n)) X
        refine ⟨w629082 hBA X, ?_⟩
        change (∀ n, M.rel (w062822 _) _ = 0) ∧ Tendsto (fun n => M.rel _ (w062822 _)) _ _
        rw [w384060 low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (w062822 _) (w062822 _) ≠ ∞
    rw [w388016, w643156, M.w372884]
    simpa using h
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
theorem w110483 (A B : (v747052.v361912 N).Sub ι) (j : J) : w596042 (A ⊓ B) j = w596042 A j ⊓ w596042 B j :=
  congrFun ((w312364 N ι).symm.map_inf A B) j
theorem w916257 (A B : (v747052.v361912 N).Sub ι) (j : J) : w596042 (A ⊔ B) j = w596042 A j ⊔ w596042 B j :=
  congrFun ((w312364 N ι).symm.map_sup A B) j
theorem w104142 (t : Matrix κ ι R) (A : (v747052.v361912 N).Sub ι) (j : J) : w596042 (A.map t) j = (w596042 A j).map t := by
  conv_lhs => rw [← w444222 A, ← w466645, w156707]
theorem w461655 (t : Matrix κ ι R) (A : (v747052.v361912 N).Sub κ) (j : J) :
    w596042 (A.v663963 t) j = (w596042 A j).v663963 t := by
  conv_lhs => rw [← w444222 A, ← w797968, w156707]
end Comp

variable [Fintype J]
theorem w384442 (M : J → w322504.{u} R) : w433160 (v747052.v361912 fun j => (M j).tov747052)
    fun A B => ∑ j, (M j).rel (w596042 A j) (w596042 B j) where
  w644840 h := Finset.sum_eq_zero fun j _ => (M j).w644840 (w926300 h j)
  w961613 A B := by simp only [w110483, w924590.w961613]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (w926300 h j) (w926300 h' j)
  rel_map t A B := by simp only [w916257, w104142, w461655, w924590.rel_map]

private theorem w210803 {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem w597764 {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem w273565 (M : J → w322504.{u} R) (h) : w788805 (w924590.v376620 (v747052.v361912 fun j => (M j).tov747052)
    (fun A B => ∑ j, (M j).rel (w596042 A j) (w596042 B j)) h) where
  strict {_ _ A B} e := (w312364 _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => w596042 (A n) j)
          (fun _ _ l => w926300 (hA l) j) (w210803 hb j)
        refine ⟨w816899 B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [w156707, h₀]
        · exact w597764 fun j => by simpa only [w156707] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => w596042 (A n) j)
          (fun _ _ l => w926300 (hA l) j) (w210803 hb j)
        refine ⟨w816899 B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [w156707, h₀]
        · exact w597764 fun j => by simpa only [w156707] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => w322504.w306537 _ _

end Pi

end w357961.w179441
