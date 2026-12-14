module
public import P.M83657
public import P.M77897
public import P.M89541

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub w903466

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι : Type} [Fintype ι]
namespace w392143
variable (C : M.w392143)

theorem w524741 (S : Fin C.n → M.Sub ι) :
    w553964 (M := C.w779923) (C.v205952 S) = ∑ j, (w553964 (S j ⊓ C.up ι j) - w553964 (S j ⊓ C.low ι j)) := by
  simp only [w689100, w570403]

theorem w371173 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    w553964 (M := C.w779923) (C.v205952 S) - w553964 (M := C.w779923) (C.v205952 S') ≤ ∑ j, (w553964 (S j) - w553964 (S' j)) := by
  rw [w524741, w524741, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have m := w863387 (S j ⊓ C.up ι j) (S' j)
  rw [inf_right_comm, inf_eq_right.2 (h j)] at m
  linarith [w367611.monotone (sup_le (inf_le_left (b := C.up ι j)) (h j)),
    w367611.monotone (inf_le_inf_right (C.low ι j) (h j))]

theorem w251548 (c : Fin C.n → ℝ) (y : M.F) :
    w023178 (L := C.w779923.Sub Unit) fun a => C.v205952 fun j => y.step (a + c j) := by
  refine w560912.w804951 (fun j => y.v933416 (-c j)) (fun a b hab => C.w403093 fun j =>
    C.w872841 j (y.anti (by linarith))) (fun a b hab => ?_) (fun a => ?_) (fun a => ?_) <;>
    simp only [w560912.w328518, sub_neg_eq_add, w230914]
  · exact C.w371173 fun j => y.anti (by linarith)
  · simpa [C.w061100 (S := fun _ => (⊥ : M.Sub Unit)) fun _ => bot_le, w629957] using
      C.w371173 (S' := fun _ => ⊥) (S := fun j => y.step (a + c j)) fun _ => bot_le
  · simpa [C.w670333 (S := fun _ => (⊤ : M.Sub Unit)) fun _ => le_top, w357961.v296260,
      w230914] using
      C.w371173 (S := fun _ => ⊤) (S' := fun j => y.step (a + c j)) fun _ => le_top

def v156606 (c : Fin C.n → ℝ) (y : M.F) : C.w779923.F := w560912.v376620 _ (C.w251548 c y)
theorem w849955 (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.v156606 c y).step a = C.v205952 fun j => y.step (a + c j) := rfl
theorem w258788 (y : M.F) (a : ℝ) : (C.w267956 y).step a = C.w911254 Unit (y.step a) := rfl
theorem w842307 (y : M.F) : C.v156606 0 y = C.w267956 y := w560912.ext (funext fun a => by
  simp only [w849955, w258788, w907942, Pi.zero_apply, add_zero])
theorem w802236 (t : ℝ≥0) (y : M.F) : C.w267956 (t • y) = t • C.w267956 y :=
  w560912.w903514 _ _ _ t y
theorem w963426 (y : M.F) : (C.w267956 y).v463997 = y.v463997 := w560912.w274516 _ _ _ y
theorem w187959 (y : M.F) : (C.w267956 y).v008408 = y.v008408 := w560912.w311355 _ _ _ y
theorem w134376 (y : M.F) : w225675 (C.w267956 y) = w225675 y := (sq_eq_sq₀ (w603083 _) (w603083 _)).1
  (by rw [w560912.w748461, w560912.w748461, w187959])
theorem w809957 (y y' : M.F) : dist (C.w267956 y) (C.w267956 y') ≤ dist y y' :=
  ((w560912.w670827 _ _ _).dist_le_mul y y').trans (by simp)

def v538031 (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (w553964 (C.up Unit j) - w553964 (C.low Unit j))

private theorem w107694 (c : Fin C.n → ℝ) (y : M.F) : (C.v156606 c y).v463997 = ∑ j,
    (w530770 (w560912.v777704 (C.c j.castSucc)) (y.v933416 (-c j)) - w530770 (w560912.v777704 (C.c j.succ)) (y.v933416 (-c j))) := by
  have hm : w357961.v296260 (C.w779923.Sub Unit) = ∑ j : Fin C.n, (w553964 (C.c j.castSucc) - w553964 (C.c j.succ)) := by
    rw [w357961.v296260, w230914, ← C.w670333 (S := fun _ => ⊤) fun _ => le_top, w524741]
    simp only [top_inf_eq, up, low, w972527]
  have i := fun U j => w560912.w164374 (L := M.Sub Unit) U (y.v933416 (-c j))
  simp only [w560912.w881173]
  rw [Finset.sum_congr rfl fun j _ => (integral_sub (i _ j) (i _ j)).symm, ← integral_finsetSum,
    w560912.w083603]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [w849955, w230914, w524741, hm, w560912.w328518, sub_neg_eq_add, up, low,
      w972527, inf_comm (C.c _)]
    split_ifs <;> simp only [Finset.sum_sub_distrib, sub_zero]
    ring
  · exact fun j _ => (i _ j).sub (i _ j)

theorem w235658 (c : Fin C.n → ℝ) (y : M.F) : (C.v156606 c y).v463997 = y.v463997 - C.v538031 c := by
  have t₁ := Fin.sum_univ_castSucc fun i => w530770 (w560912.v777704 (C.c i)) y
  have t₂ := Fin.sum_univ_succ fun i => w530770 (w560912.v777704 (C.c i)) y
  simp only [C.last, C.first, w560912.w390320, w468558, w560912.w226703, w560912.w120078, one_mul,
    add_zero] at t₁ t₂
  simp only [w107694, w560912.w744319, w560912.w489059, v538031, up, low, w972527, w230914, mul_sub,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

theorem w048162 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.v382616 j (y.step a) ⊓ C.v382616 j (z.step b) ≤ C.v382616 j (y.step a ⊓ z.step b)) :
    C.v156606 c y ⊞₂ C.v156606 c' z = C.v156606 (c + c') (y ⊞₂ z) := by
  refine w560912.w044329 (fun a b => ?_) (le_of_eq ?_)
  · rw [w849955, w849955, w849955, v519519]
    refine C.w403093 fun j =>
      (C.w872841 j ((h j _ _).trans (C.w872841 j (w560912.w570824 y z _ _)))).trans_eq ?_
    rw [w096818, Pi.add_apply, add_add_add_comm]
  · simp only [w235658, w560912.w115079, v538031, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem w769417 (c c' : Fin C.n → ℝ) (y : M.F) : C.v156606 c 0 ⊞₂ C.v156606 c' y = C.v156606 (c + c') y := by
  rw [C.w048162 c c' fun j a b => ?_, w661912, w360789]
  rw [w560912.w767154]
  split_ifs <;> simp [C.w946685, C.w328341, C.w117285, C.w576138]

private def w460747 (j : Fin C.n) (S S' : M.Sub Unit) : ℝ :=
  w553964 (C.v382616 j S) - w553964 (C.v382616 j S ⊓ C.v382616 j S')
private theorem w838206 (j : Fin C.n) (S S' : M.Sub Unit) : 0 ≤ C.w460747 j S S' :=
  sub_nonneg.2 (w367611.monotone inf_le_left)
private theorem w721063 (S S' : Fin C.n → M.Sub Unit) :
    w919496.rel (C.v205952 S) (C.v205952 S') = ∑ j, C.w460747 j (S j) (S' j) := by
  rw [w919496.rel, v519519, w230914, w230914, w689100, w689100, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w460747, C.w258452 (le_inf (C.w576138 j _) (C.w576138 j _))
    (inf_le_left.trans (C.w117285 j _))]
  ring
private theorem w782263 (S S' : M.Sub Unit) : ∑ j, C.w460747 j S S' ≤ w919496.rel S S' := by
  have e := C.w721063 (fun _ => S) (fun _ => S')
  rw [← w907942, ← w907942] at e
  rw [← e, w919496.rel, w919496.rel, w230914, w230914, w230914, w230914, w611596,
    ← C.w611596 (S ⊓ S')]
  exact sub_le_sub_left (w367611.monotone (le_inf ((C.w911254 Unit).mono inf_le_left)
    ((C.w911254 Unit).mono inf_le_right))) _

private theorem w358494 (c : Fin C.n → ℝ) (y y' : M.F) {r : ℝ} (hr : 0 ≤ r) :
    w560912.w282760 (C.v156606 c y) (C.v156606 c y') r ≤ w560912.w282760 y y' r := by
  have w766448 : ∀ j, Measurable fun b => C.w460747 j (y.step b) (y'.step (b - r)) := fun j =>
    (Antitone.measurable fun a b h => w367611.monotone (C.w872841 j (y.anti h))).sub
      (Antitone.measurable fun a b h => w367611.monotone
        (inf_le_inf (C.w872841 j (y.anti h))
          (C.w872841 j (y'.anti (sub_le_sub_right h r)))))
  have int : ∀ j, Integrable fun b => C.w460747 j (y.step b) (y'.step (b - r)) := fun j =>
    (w560912.w170618 y y' r hr).mono' (w766448 j).aestronglyMeasurable (.of_forall fun b =>
      (Real.norm_of_nonneg (C.w838206 _ _ _)).trans_le ((Finset.single_le_sum
        (fun i _ => C.w838206 i _ _) (Finset.mem_univ j)).trans (C.w782263 _ _)))
  simp only [w560912.w282760, w849955, w721063, sub_add_eq_add_sub]
  rw [integral_finsetSum, Finset.sum_congr rfl fun j _ => integral_add_right_eq_self
    (fun b => C.w460747 j (y.step b) (y'.step (b - r))) (c j),
    ← integral_finsetSum _ fun j _ => int j]
  · exact integral_mono (integrable_finsetSum _ fun j _ => int j) (w560912.w170618 y y' r hr)
      fun b => C.w782263 _ _
  · exact fun j _ => (int j).comp_add_right (c j)

theorem w867370 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.v156606 c y) (C.v156606 c y') ≤ dist y y' := by
  rw [w560912.w299754, w560912.w299754]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((w560912.w119537 _ _).add (w560912.w119537 _ _))
    ((w560912.w119537 y y').add (w560912.w119537 y' y)) measurableSet_Ioi
    fun r hr => add_le_add (C.w358494 c y y' hr.le) (C.w358494 c y' y hr.le)) zero_le_two)

theorem w704926 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.v156606 c z = 0 := by
  refine w560912.ext (funext fun a => ?_)
  rw [w849955, w560912.w767154]
  split_ifs with ha
  · exact C.w670333 fun j => by rw [up, w972527]; exact h j _ (by linarith)
  · exact C.w061100 fun j => by rw [low, w972527]; exact h' j _ (by linarith)

end w392143

theorem w404502 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.w392143) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ w225675 (C.v156606 c V) ≤ η := by
  obtain ⟨W, fin, steps, w305471⟩ := V.w095859 hη
  obtain ⟨n, β, mono, top, eq⟩ := w560912.w761673 fin
  let c : Fin (n + 2) → M.Sub Unit := fun i => if h : (i : ℕ) < n + 1 then W.step (β ⟨i, h⟩) else ⊥
  have anti : Antitone c := fun i j hij => by
    have := Fin.le_def.1 hij
    simp only [c]
    split_ifs <;> first | exact W.anti (mono.monotone hij) | exact bot_le | omega
  let C : M.w392143 := ⟨n + 1, c, anti, by simpa [c] using top, by simp [c]⟩
  have h₁ : ∀ (j : Fin C.n) a, a ≤ β j → C.c j.castSucc ≤ W.step a := fun j a ha =>
    (dite_eq_left_of_eq_true (eq_true j.isLt)).trans_le (W.anti ha)
  have h₂ : ∀ (j : Fin C.n) a, β j < a → W.step a ≤ C.c j.succ := fun j a ha => by
    rw [eq a]
    refine iSup₂_le fun i hi => ?_
    have := Fin.lt_def.1 (mono.lt_iff_lt.1 (ha.trans_le hi))
    show _ ≤ c _
    simp only [c, Fin.val_succ]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact W.anti (mono.monotone (Fin.le_def.2 (by simp; omega)))
  refine ⟨C, β, fun j => ?_, ?_⟩
  · dsimp only [C, c]
    split_ifs
    exacts [steps _, .inr (.inl rfl)]
  · have := C.w867370 β V W
    rw [C.w704926 h₁ h₂] at this
    exact this.trans w305471.le

end w322504
end w357961
