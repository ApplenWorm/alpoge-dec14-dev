module

public import P.M97387
import P.M94261
import P.M93060
import P.M95519
import P.M88122
import P.M77897
import P.M71103
import P.M53332
import P.M59505
import P.M18843

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801
open w357961 w903466 v767560 w080701 w883580.Field

theorem w957283 {T : w357961.v556251} {X Y : T.Sub Unit} (hX : T.v229830 X) (hY : T.v229830 Y) :
    T.w605439 X (T.o ⊔ T.w857491 (-1) Y) = T.v857391 (T.w247121 1 X ⊓ T.w247121 1 Y) := by
  have w189081 : T.o ∈ T.C Unit := by
    simpa only [w357961.v556251.w972527] using w357961.v556251.w909028 (T := T) (ι := Unit)
  have hXC : X ∈ T.C Unit := hX.1
  have w299347 : Y ∈ T.C Unit := hY.1
  have w911548 : X ≤ T.o := by simpa only [w357961.v556251.w972527] using hX.2.1
  have w373938 : Y ≤ T.o := by simpa only [w357961.v556251.w972527] using hY.2.1
  have hpX : T.w857491 (-1) X ∈ T.C Unit := T.w647272 _ _ hXC
  have w395747 : T.w857491 (-1) Y ∈ T.C Unit := T.w647272 _ _ w299347
  have hn : T.o ⊔ T.w857491 (-1) Y ∈ T.L Unit := by
    have h := T.w830435 0 _ w395747
    rwa [w357961.v556251.w972527, w357961.v556251.w033000 w189081, sup_comm] at h
  have w929843 : T.o ⊔ T.w857491 (-1) Y ∈ T.C Unit := T.w455080 Unit hn
  have w974735 : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → V ≤ T.w857491 (-1) V := fun hV => by
    have h := w357961.v556251.w884251 (s := -1) (t := 0) (by norm_num) hV
    rwa [w357961.v556251.w033000 hV] at h
  have hle : T.o ⊔ T.w857491 (-1) Y ≤ T.w857491 (-1) T.o :=
    sup_le (w974735 w189081) ((w357961.v556251.w369498 _ w299347 w189081).2 w373938)
  rw [w357961.v556251.w519197 hX hn hle, w357961.v556251.w972527, w357961.v556251.v498322]
  have w493827 : X ≤ (T.o ⊔ T.w857491 (-1) Y) ⊓ T.w857491 (-1) X := le_inf (w911548.trans le_sup_left) (w974735 hXC)
  have h0 : T.rel X ((T.o ⊔ T.w857491 (-1) Y) ⊓ T.w857491 (-1) X) = 0 := by
    rw [w924590.v518576 _ (B' := X) (by rw [inf_eq_left.2 w493827, inf_idem]), w924590.w616425]
  have e : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → T.w857491 1 (T.w857491 (-1) V) = V := fun hV => by
    rw [← w357961.v556251.w571527 _ _ hV, show (1 : ℝ) + -1 = 0 by norm_num, w357961.v556251.w033000 hV]
  have hA' : T.w857491 1 ((T.o ⊔ T.w857491 (-1) Y) ⊓ T.w857491 (-1) X) = (T.w857491 1 T.o ⊔ Y) ⊓ X := by
    rw [w357961.v556251.w328765 _ w929843 hpX, w357961.v556251.w268126 _ w189081 w395747, e w299347, e hXC]
  have hpure : X ⊓ T.w857491 1 T.o = T.w857491 1 X := by
    simpa only [w357961.v556251.w972527] using hX.2.2 1 zero_le_one
  have hrel : T.rel ((T.o ⊔ T.w857491 (-1) Y) ⊓ T.w857491 (-1) X) X =
      T.rel ((T.w857491 1 T.o ⊔ Y) ⊓ X) (T.w857491 1 T.o) := by
    rw [← w357961.v556251.w530617 1 ((T.C Unit).inf_mem w929843 hpX) hXC, hA', ← hpure]
    exact w924590.v518576 _ (by rw [← inf_assoc, inf_eq_left.2 (inf_le_right : (T.w857491 1 T.o ⊔ Y) ⊓ X ≤ X)])
  have w054873 : T.w247121 1 X ⊓ T.w247121 1 Y = (T.w857491 1 T.o ⊔ Y) ⊓ X ⊔ T.w857491 1 T.o := by
    simp only [w357961.v556251.w247121, w357961.v556251.w972527]
    rw [inf_sup_assoc_of_le X (le_sup_left : T.w857491 1 T.o ≤ T.w857491 1 T.o ⊔ Y)]
    ac_rfl
  rw [h0, ENNReal.toReal_zero, sub_zero, hrel, ← w924590.w899563, ← w054873]
  simp only [w357961.v556251.v857391, w357961.v556251.w972527]

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}

theorem w371485 (Z : w507421 B ι R) (S U : M.Sub Unit) :
    B.T.w605439 (B.w199037 S) (B.T.o ⊔ B.T.w857491 (-1) (B.w199037 U)) = w322504.w553964 (M := R) (Z.red S ⊓ Z.red U) := by
  rw [← v640539.w487627 Z S U]
  exact w957283 (B.w087250 S).1 (B.w087250 U).1

theorem w702489 (U : M.Sub Unit) :
    (B.v485645.w893878 (w560912.v777704 U)).pt.1 = B.T.o ⊔ B.T.w857491 (-1) (B.w199037 U) := by
  have w189081 : B.T.o ∈ B.T.C Unit := by
    simpa only [w357961.v556251.w972527] using w357961.v556251.w909028 (T := B.T) (ι := Unit)
  have w899486 : B.w199037 U ∈ B.T.C Unit := (B.w087250 U).1.1
  have w923411 : B.w199037 (⊤ : M.Sub Unit) = B.T.o := B.v485645.w557385
  have w057044 : B.w199037 (⊥ : M.Sub Unit) = ⊥ := B.v485645.w422231
  have hfin : (Set.range (w560912.v777704 U).step).Finite := by
    refine (Set.toFinite ({⊤, U, ⊥} : Set (M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [w560912.w340612]
    split_ifs <;> simp
  refine (B.v485645.w255624 (w560912.v777704 U) hfin).unique ⟨?_, fun b hb => sup_le ?_ ?_⟩
  · rintro _ ⟨β, rfl⟩
    show B.T.w857491 (-β) (B.w199037 ((w560912.v777704 U).step β)) ≤ B.T.o ⊔ B.T.w857491 (-1) (B.w199037 U)
    rw [w560912.w340612]
    split_ifs with h1 h2
    · rw [w923411]
      exact (B.T.w181628 (-β) (by linarith) B.T.o w189081).trans le_sup_left
    · exact (w357961.v556251.w884251 (by linarith : (-1 : ℝ) ≤ -β) w899486).trans le_sup_right
    · rw [w057044, w357961.v556251.w831405]
      exact bot_le
  · have h0 : B.T.w857491 (-0) (B.w199037 ((w560912.v777704 U).step 0)) ≤ b := hb ⟨0, rfl⟩
    rwa [neg_zero, w560912.w810909 U le_rfl, w923411, w357961.v556251.w033000 w189081] at h0
  · have h1 : B.T.w857491 (-1) (B.w199037 ((w560912.v777704 U).step 1)) ≤ b := hb ⟨1, rfl⟩
    rwa [w560912.w470132] at h1

theorem w564436 (Z : w507421 B ι R) {y : M.F} (hy : (Set.range y.step).Finite) (U : M.Sub Unit) :
    B.v485645.b y (B.v485645.v885041 (w560912.v777704 U)) = w530770 (Z.w420401 y).w219048 (w560912.v777704 (Z.red U)).w219048 := by
  have hn := w702489 (B := B) U
  have w143865 : B.T.o ⊔ B.T.w857491 (-1) (B.w199037 U) ∈ B.T.L Unit := hn ▸ (B.v485645.w893878 (w560912.v777704 U)).pt.2
  have w167635 : (B.v485645.v885041 (w560912.v777704 U)).pt.1 =
      B.T.w857491 (-(-w322504.w553964 U)) (B.T.o ⊔ B.T.w857491 (-1) (B.w199037 U)) := by
    rw [neg_neg, ← hn, ← w322504.w230914, ← w560912.w489059]
    exact B.v485645.w261241 _
  have h0 : B.v485645.w907786 (B.v485645.v885041 (w560912.v777704 U)) = 0 := (B.v485645.w453492 (w560912.v777704 U) 0).2.1
  have key : ∀ β : ℝ, B.T.w605439 (B.w199037 (y.step β))
      (B.T.w857491 (-(-w322504.w553964 U)) (B.T.o ⊔ B.T.w857491 (-1) (B.w199037 U))) =
      (w357961.val (Z.red U ⊓ (Z.w420401 y).step β) - if β ≤ 0 then w357961.val (Z.red U) else 0) -
        w322504.w553964 U * (w357961.val (y.step β) - if β ≤ 0 then w357961.v296260 (M.Sub Unit) else 0) := by
    intro β
    rw [w357961.v556251.w933950 (B.w087250 _).1 w143865, w371485 Z, (B.w087250 _).2, w507421.w345391]
    simp only [w322504.w230914, Z.w884336, w322504.w948958, B.w136977, inf_comm]
    split_ifs <;> ring
  have w680186 : MeasureTheory.Integrable fun a : ℝ =>
      w357961.val (y.step a) - if a ≤ 0 then w357961.v296260 (M.Sub Unit) else 0 := by
    simpa only [top_inf_eq, w357961.v296260] using w560912.w164374 (⊤ : M.Sub Unit) y
  rw [B.v485645.w832949 y hy _ h0, w167635]
  rw [show (fun β => B.v485645.T.w605439 (B.v485645.w199037 (y.step β))
      (B.T.w857491 (-(-w322504.w553964 U)) (B.T.o ⊔ B.T.w857491 (-1) (B.w199037 U)))) = _ from funext key]
  rw [MeasureTheory.integral_sub (w560912.w164374 _ _) (w680186.const_mul _),
    MeasureTheory.integral_const_mul, w560912.w401340 (by rw [w322504.w948958]; exact Z.w955167), w044525, w560912.w881173, (Z.w194888 y).1,
    w560912.w489059, ← w560912.w083603 y, w322504.w230914, Z.w884336]
  ring

theorem w525306 (Z : w507421 B ι R) (y : M.F) (U : M.Sub Unit) :
    B.v485645.b y (B.v485645.v885041 (w560912.v777704 U)) = w530770 (Z.w420401 y).w219048 (w560912.v777704 (Z.red U)).w219048 := by
  have h0 : B.v485645.w907786 (B.v485645.v885041 (w560912.v777704 U)) = 0 := (B.v485645.w453492 (w560912.v777704 U) 0).2.1
  have hf : Continuous fun y : M.F => B.v485645.b y (B.v485645.v885041 (w560912.v777704 U)) := by
    have hL : LipschitzWith (Real.toNNReal (dist (B.v485645.v885041 (w560912.v777704 U)) v887503.o))
        fun y : M.F => B.v485645.b y (B.v485645.v885041 (w560912.v777704 U)) := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      have h := (B.v485645.w453492 y y').2.2.2.2 (B.v485645.v885041 (w560912.v777704 U)) v887503.o h0 B.v485645.w464316
      rw [B.v485645.w206923, B.v485645.w206923, sub_zero, sub_zero] at h
      rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right (w560912.w473092 (by rw [w322504.w948958]; exact B.w136977) _ _) dist_nonneg)
    exact hL.continuous
  have hg : Continuous fun y : M.F => w530770 (Z.w420401 y).w219048 (w560912.v777704 (Z.red U)).w219048 := by
    have hr : LipschitzWith 1 fun y : M.F => (Z.w420401 y).w219048 :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (w560912.w473092 (by rw [w322504.w948958]; exact Z.w955167) _ _).trans (Z.w429674 y y')
    exact w491093.comp (hr.continuous.prodMk continuous_const)
  have w005232 : IsClosed {y : M.F | B.v485645.b y (B.v485645.v885041 (w560912.v777704 U)) =
      w530770 (Z.w420401 y).w219048 (w560912.v777704 (Z.red U)).w219048} := isClosed_eq hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆ {y : M.F | B.v485645.b y (B.v485645.v885041 (w560912.v777704 U)) =
      w530770 (Z.w420401 y).w219048 (w560912.v777704 (Z.red U)).w219048} := fun y hy => w564436 Z hy U
  exact w005232.closure_subset_iff.2 hsub (w560912.w905942 y)

end w920300.w379801
