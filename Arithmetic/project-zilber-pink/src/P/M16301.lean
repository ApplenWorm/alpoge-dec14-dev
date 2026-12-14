module

public import P.M48127
public import P.M16947
public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358
variable {L : Type*} [w694147 L]

def w938532 (x y : w560912 L) : ℝ := ∫ p, p.1 * p.2 ∂w663959 x y

private theorem w811940 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1) (w663959 x y) :=
  (w317781 x y).integrable one_le_two

private theorem v154376 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (w663959 x y) :=
  (w317781 x y).integrable_mul (w039952 x y)

theorem w151279 (z x : w560912 L) {U : Set ℝ} (hU : IsUpperSet U) :
    w938532 z (v777704 (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂w663959 z x := by
  have h := w658064 id (U.indicator 1) w434915 (w875107 hU) z x
  rw [v637671] at h
  rw [w057889 x hU, w938532, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((w875107 hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem w103040 (z x : w560912 L) (a : ℝ) :
    w938532 z (v777704 (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂w663959 z x := by
  rw [← w276239, w151279 z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem w264460 (z x : w560912 L) : w938532 z (v777704 ⊤) = ∫ p, p.1 ∂w663959 z x := by
  simpa [x.top] using w151279 z x isUpperSet_univ

theorem w939796 (z x : w560912 L) : w938532 z x = w615686 (fun S => w938532 z (v777704 S)) x := by
  simp only [w615686, w103040]
  rw [w264460 z x, w626992 (w527455 measurable_snd measurable_fst
      (w811940 z x) (v154376 z x)),
    w889422 measurable_snd measurable_fst (w811940 z x) (v154376 z x)]
  rfl

theorem w491182 (z : w560912 L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      w938532 z (v777704 S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have w656176 : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (w663959 z (v777704 S)) := (integrable_const 1).indicator hs
  have w750793 : Integrable (fun p => g p * p.1) (w663959 z (v777704 S)) :=
    ((w811940 z (v777704 S)).indicator hs).congr
      (ae_of_all _ fun p => by simp [g, indicator_apply])
  have hS : (v777704 S).step 1 = S := w429276 S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂w663959 z (v777704 S)) -
      if a ≤ 0 then ∫ p, g p ∂w663959 z (v777704 S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p => g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, w076839, w509481, hS]
  refine ⟨(w527455 measurable_fst w656176 gi w750793).congr (ae_of_all _ key), ?_⟩
  have h := w103040 z (v777704 S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), w889422 measurable_fst w656176 gi w750793]
  simp [g, indicator_apply, mul_comm]

theorem w860565 (z : w560912 L) : w938532 z (v777704 ⊥) = 0 := by
  simp [(w491182 z ⊥).2, w694147.val_bot]

theorem w628354 (z : w560912 L) (S T : L) :
    w938532 z (v777704 S) + w938532 z (v777704 T) ≤ w938532 z (v777704 (S ⊔ T)) + w938532 z (v777704 (S ⊓ T)) := by
  obtain ⟨w674330, h1⟩ := w491182 z S
  obtain ⟨w399631, h2⟩ := w491182 z T
  obtain ⟨w514551, h3⟩ := w491182 z (S ⊔ T)
  obtain ⟨w532452, h4⟩ := w491182 z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add w674330 w399631, ← integral_add w514551 w532452]
  refine integral_mono (w674330.add w399631) (w514551.add w532452) fun a => ?_
  have w456038 := w919496.w982858 (z.step a) S T
  have w475049 := w919496.w391512 S T
  dsimp only
  split_ifs <;> linarith

theorem w298352 (z : w560912 L) {x y : w560912 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    w938532 z x + w938532 z y ≤ w938532 z (v078602 x y) := by
  rw [w939796 z x, w939796 z y, w939796 z (v078602 x y)]
  exact w577358 _ ⊤ (w860565 z) (fun a _ b _ => w628354 z a b) hx hy
    (fun _ => Sublattice.mem_top _) (fun _ => Sublattice.mem_top _)

end w357961.w560912.w575358
