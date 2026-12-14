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
  have h₁ := w919496.w181751 (C.up ι j) (h j)
  have h₂ := w168669 (inf_le_inf_right (C.low ι j) (h j))
  simp only [w230914, inf_comm (C.up ι j)] at h₁
  linarith

theorem w251548 (c : Fin C.n → ℝ) (y : M.F) :
    w023178 (L := C.w779923.Sub Unit) fun a => C.v205952 fun j => y.step (a + c j) := by
  refine w560912.w804951 (fun j => y.v933416 (-c j))
    (fun a b h => C.w403093 fun j => C.w872841 j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [w230914] using C.w371173 fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [w230914, C.w061100, w629957] using
      C.w371173 (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [w230914, C.w670333, w357961.v296260] using
      C.w371173 (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def v156606 (c : Fin C.n → ℝ) (y : M.F) : C.w779923.F := w560912.v376620 _ (C.w251548 c y)
theorem w849955 (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.v156606 c y).step a = C.v205952 fun j => y.step (a + c j) := rfl
theorem w258788 (y : M.F) (a : ℝ) : (C.w267956 y).step a = C.w911254 Unit (y.step a) := rfl
theorem w842307 (y : M.F) : C.v156606 0 y = C.w267956 y := by
  ext1
  funext a
  simp [w849955, w258788, w907942]
theorem w802236 (t : ℝ≥0) (y : M.F) : C.w267956 (t • y) = t • C.w267956 y := w560912.w903514 _ _ _ t y
theorem w963426 (y : M.F) : (C.w267956 y).v463997 = y.v463997 := w560912.w274516 _ _ _ y
theorem w187959 (y : M.F) : (C.w267956 y).v008408 = y.v008408 := w560912.w311355 _ _ _ y
theorem w134376 (y : M.F) : w225675 (C.w267956 y) = w225675 y := (w560912.w023146 _ _ _ y y).2
theorem w809957 (y y' : M.F) : dist (C.w267956 y) (C.w267956 y') ≤ dist y y' := by
  simpa [w267956] using (w560912.w670827 _ _ _).dist_le_mul y y'

def v538031 (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (w553964 (C.up Unit j) - w553964 (C.low Unit j))

private theorem w107694 (c : Fin C.n → ℝ) (y : M.F) : (C.v156606 c y).v463997 =
    ∑ j, (w530770 (w560912.v777704 (C.up Unit j)) y - w530770 (w560912.v777704 (C.low Unit j)) y) - C.v538031 c := by
  have hm : w357961.v296260 (C.w779923.Sub Unit) = ∑ j, (w553964 (C.up Unit j) - w553964 (C.low Unit j)) := by
    rw [w357961.v296260, ← C.w670333 (S := fun _ => ⊤) fun _ => le_top, w230914, w524741]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => w560912.w164374 S (y.v933416 (-c j))
  have e : ∀ a, val ((C.v156606 c y).step a) - (if a ≤ 0 then w357961.v296260 (C.w779923.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.v933416 (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.v933416 (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [w849955, w230914, w524741, hm]
    simp only [w230914, w560912.w328518, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [w560912.w083603]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), v538031, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← w560912.w881173, ← w560912.w881173, w560912.w744319,
    w560912.w744319, w560912.w489059, w560912.w489059, w230914, w230914]
  ring

theorem w235658 (c : Fin C.n → ℝ) (y : M.F) : (C.v156606 c y).v463997 = y.v463997 - C.v538031 c := by
  have h := C.w107694 0 y
  rw [w842307, w963426] at h
  rw [w107694, h]
  simp [v538031]

theorem w048162 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.v382616 j (y.step a) ⊓ C.v382616 j (z.step b) ≤ C.v382616 j (y.step a ⊓ z.step b)) :
    C.v156606 c y ⊞₂ C.v156606 c' z = C.v156606 (c + c') (y ⊞₂ z) := by
  refine w560912.w044329 (fun a b => ?_) (le_of_eq ?_)
  · rw [w849955, w849955, w849955, v519519, ← C.w517017 fun j => (y ⊞₂ z).step _]
    refine C.w403093 fun j => C.w872841 j ((h j _ _).trans (C.w872841 j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact w560912.w570824 y z _ _
  · simp only [w235658, w560912.w115079, v538031, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem w769417 (c c' : Fin C.n → ℝ) (y : M.F) : C.v156606 c 0 ⊞₂ C.v156606 c' y = C.v156606 (c + c') y := by
  rw [C.w048162 c c', w305512]
  intro j a b
  rw [w560912.w767154]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem w867370 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.v156606 c y) (C.v156606 c y') ≤ dist y y' := by
  have e : ∀ y, C.v156606 c y = C.v156606 c 0 ⊞₂ C.w267956 y := fun y => by rw [← w842307, w769417, add_zero]
  rw [e y, e y']
  exact (w933315 _ _ _ _).trans (by simpa using C.w809957 y y')

theorem w704926 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.v156606 c z = 0 := by
  ext1
  funext a
  rw [w849955, w560912.w767154]
  split_ifs with ha
  · exact C.w670333 fun j => (w972527 _).trans_le (h j _ (by linarith))
  · exact C.w061100 fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (w972527 _).symm

end w392143

theorem w404502 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.w392143) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ w225675 (C.v156606 c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((w560912.w829514 V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(w357961.v296260 (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(w357961.v296260 (M.Sub Unit)) + 1) with w472162
  have hδ : 0 < δ := by positivity
  set Z := (V.v311397 n).v189190 δ 0 hδ with w512847
  have w305471 : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.v311397 n) Z
    have h₂ := w560912.w756577 (θ := 0) hδ (V.v311397 n)
    have h₃ : δ * √(w357961.v296260 (M.Sub Unit)) ≤ η / 2 := by
      rw [w472162, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.v311397 n).step (δ * ⌈a / δ⌉) := fun a => by simp [w512847]
  have w623496 : ∀ k : ℤ, Z.step (δ * k) = (V.v311397 n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.w392143 :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [w623496]
        exact (w560912.w750666 V n).low _ (by simp; linarith)
      last := by
        rw [w623496]
        exact (w560912.w750666 V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [w623496, w560912.w664324]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [w225675, ← C.w704926 (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.w867370 _ _ _).trans w305471
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [w623496, step]
      refine (V.v311397 n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end w322504
end w357961
