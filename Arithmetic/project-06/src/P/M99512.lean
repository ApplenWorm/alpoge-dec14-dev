module

public import P.M07125
public import P.M35418
public import P.M81457
public import P.M83911
public import P.M18613
import P.M73663
import P.M35781

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open Classical in
def w590955 (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  w926984 p (Finset.univ.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) t
def w980156 (z : OnePoint (ZMod p) → M.F) : ℝ := w225675 (w590955 z OnePoint.infty)
namespace v287062
def star (X : v287062 a) (l : ℝ≥0) (t : OnePoint K) : M.F := w590955 (fun s => l • X.w803705 s) t
def S (X : v287062 a) : ℝ := w225675 (X.star 1 OnePoint.infty)
def w775541 (X : v287062 a) : Prop :=
  w225675 (X.star 1 OnePoint.infty) = (p - 1) * w225675 (X.w803705 OnePoint.infty)
def w725965 (X : v287062 a) : M.F := w590955 (fun s => X.F (w924615 s)) OnePoint.infty
def v384309 (X : v287062 a) : ℝ := w225675 X.w725965 ^ 2
def w938749 (X L : v287062 a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.w803705 OnePoint.infty) ((2 : ℝ≥0) • L.w803705 OnePoint.infty)
structure w970258 (X P : v287062 a) : Prop where
  compat : v874542 X P
  w368210 : P.w775541
  eq : X.S = w938749 X P
end v287062

section w739280
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem w737623 (s : OnePoint (ZMod p)) : Function.invFun (v343061 (K := K) p) (v343061 p s) = s :=
  Function.leftInverse_invFun (v343061 p).injective s
theorem w845756 : (Finset.univ.map (v343061 (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, w612760]
theorem w264318 {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (v343061 (K := K) p), f (Function.invFun (v343061 p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, w737623]
private theorem w291053 : 3 ≤ (Finset.univ.map (v343061 (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [w845756]; omega
private theorem v769162 : ((Finset.univ.map (v343061 (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [w845756]; push_cast; ring
private theorem w509808 {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → w560912.w880964 (z s) (z t)) {n : ℝ}
    (hn : ∀ s, w225675 (z s) = n) : w435863 (Finset.univ.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [w737623, w737623]
  exact fun e => hab (congrArg _ e)
private theorem v287062.w188314 (X : v287062 a) : w435863 (Finset.univ.map (v343061 p))
    (fun v => X.w803705 (Function.invFun (v343061 p) v)) (w225675 (X.w803705 OnePoint.infty)) :=
  w509808 (fun _ _ h => X.w447189 h) fun s => X.w272639 s _
end w739280
theorem w943002 (z : OnePoint (ZMod p) → M.F) :
    w980156 z = w225675 (v090231 p (Finset.univ.map (v343061 p)) fun v => z (Function.invFun (v343061 p) v)) := (w722065 p _ _ _).symm
theorem w001709 (φ : M.tov747052.Hom N.tov747052) (h : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
    (z : OnePoint (ZMod p) → M.F) : w980156 (fun s => w322504.w842033 φ h (z s)) = w980156 z :=
  (congrArg w225675 (w761758 p _ _ _ φ h)).trans (w438667 φ h _)
theorem w639365 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : w980156 (fun s => z (γ • s)) = w980156 z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • v343061 p s = v343061 p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (v343061 p)).image (γ' • ·) = Finset.univ.map (v343061 (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := w678198 p (Finset.univ.map (v343061 p)) (fun v => z (γ • Function.invFun (v343061 p) v)) OnePoint.infty γ'
  rw [nodes, w771558 p _ _ (fun v => z (Function.invFun (v343061 p) v)) _ fun v w573381 => ?_] at h
  · exact (congrArg w225675 h).symm.trans (w862496 p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 w573381
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, w737623, w737623,
      smul_inv_smul]
theorem w818431 (z : OnePoint (ZMod p) → M.F) : w980156 (fun s => (p : ℝ≥0) • z s) = p * w980156 z := by
  have h := w878228 p (fun v : OnePoint K => z (Function.invFun (v343061 p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (w862496 p _ _ _ _).trans ((congrArg w225675 h).trans (w889675 _ _))
theorem v287062.w650580 (X : v287062 a) : X.S = w980156 X.w803705 := by simp only [S, star, _root_.one_smul, w980156]
theorem v287062.w641189 (X : v287062 a) : X.w775541 ↔ X.S = (p - 1) * w225675 (X.w803705 OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem w841785 (hM : M.v296260 = 1) (d : w322504.w976979 M N) (z : OnePoint (ZMod p) → M.F) :
    w980156 z ≤ w980156 fun s => d.w392085 (z s) := w957143 p _ _ _ d _
theorem w620413 (hM : M.v296260 = 1) (z z' : OnePoint (ZMod p) → M.F) :
    w980156 z ≤ w980156 z' + ∑ s, dist (z s) (z' s) := by
  have h := w228926 p (Finset.univ.map (v343061 p)) (fun v : OnePoint K => z (Function.invFun (v343061 p) v))
    (fun v => z' (Function.invFun (v343061 p) v)) OnePoint.infty
  rw [w264318 fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (w590955 z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem w097808 (hM : M.v296260 = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, w225675 (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → w530770 (z s) (z s') = t) : w980156 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine w654707 w845756 (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v w573381 v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 w573381
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [w737623, w737623]
  exact fun e => h (congrArg _ e)
theorem w756952 (hM : M.v296260 = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : w560912.w880964 n n')
    (hk : ∀ s, w560912.w746031 n n' (z s)) (h0 : ∑ s, w530770 (z s) n = 0) :
    w980156 (fun s => z s ⊞₂ n) ^ 2 = w980156 z ^ 2 + (p + 1) ^ 2 * w225675 n ^ 2 := by
  have h₁ := w901885 (p := p) (N := Finset.univ.map (v343061 p))
    (z := fun v : OnePoint K => z (Function.invFun (v343061 p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [w264318 fun s => w530770 (z s) n, h0] at h₁
  simpa [w612760, w980156, w590955] using h₁
theorem w930638 (hM : M.v296260 = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → w560912.w880964 (z s) (z t)) {n : ℝ}
    (hn : ∀ s, w225675 (z s) = n) (h : (p - 1) * n ≤ w980156 z) : w980156 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [w943002] at h ⊢
  refine (w509808 ho hn).w478051 w291053 (by rwa [v769162]) ?_
  rw [w845756]
  push_cast
  field_simp
namespace v287062
variable {X Y Z L : v287062 a} (hM : M.v296260 = 1)
include hM
theorem v816117 (X : v287062 a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, w789660, _root_.one_smul]
theorem w210940 (X : v287062 a) (l : ℝ≥0) (t) : w225675 (X.star l t) = (l • X).S := by
  rw [v816117 hM]
  exact w862496 p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [v287062.star, h.w803705]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg w225675 (h.star hM 1 _)
theorem w790861 (i : w024512 a b) (X : v287062 a) (l t) : (X.w386463 i).star l t = i.w392085 (X.star l t) := by
  simp only [star, w590955, w576645, w024512.w392085, ← w919229, w761758]
theorem w021537 (i : w024512 a b) (X : v287062 a) : (X.w386463 i).S = X.S :=
  (congrArg w225675 (w790861 hM i X 1 _)).trans (w438667 _ _ _)
theorem w327699 (X : v287062 a) : X.v757872.S = X.S := by
  obtain ⟨γ, h⟩ := w687337 (K := K) (p := p)
  rw [w650580, w650580, funext (h X), w639365]
theorem w500729 (X : v287062 a) (ι) : (X.v163401 ι).S = X.S := by
  obtain ⟨g, h⟩ := w055130 (a := a) ι
  rw [w650580, w650580, funext (h X)]
  exact w001709 _ _ _
theorem w327479 {d : w202324 a b} {X' : v287062 b} (h : d.w891620 X X') : X.S ≤ X'.S := by
  rw [w650580, w650580, funext h.w803705]
  exact w841785 hM d.tow976979 _
theorem w849625 (X : v287062 a) : X.v384309 = (p + 1) ^ 2 * w225675 (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : w560912.w880964 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := w586972 X.w816516 _
  have h := w756952 hM X.w803705 ho (fun s => (w083920 ho).2
    (((w083920 X.w816516).1 (X.w863753.w341521 s).1).v391426 _))
    (Finset.sum_eq_zero fun s _ => X.w218133 s)
  simp only [(X.w354287 _).1] at h
  rw [w889675, mul_pow, w538320, ← w650580] at h
  refine h.trans ?_
  push_cast
  ring
theorem w842204 (X : v287062 a) : X.S ≤ (p - 1) * w225675 (X.w803705 OnePoint.infty) := by
  rw [w650580, w943002, ← v769162 (K := K)]
  exact X.w188314.w791524 (Nat.le_of_succ_le w291053)
theorem w210876 (X Y : v287062 a) : X.S ≤ Y.S + (p + 1) * dist (X.w803705 OnePoint.infty) (Y.w803705 OnePoint.infty) := by
  have h := w620413 hM X.w803705 Y.w803705
  rw [Finset.sum_congr rfl fun s _ => w523684 X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, w612760,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [w650580, w650580]
theorem w481109 (X : v287062 a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [w650580, w650580, funext (w789660 _ X), w818431]
omit [IsAlgClosed K] hM in
theorem w621962 (h : v874542 X L) : w938749 X L ^ 2 =
    ((p + 1) ^ 2 * w225675 (X.f 0) ^ 2 - 4 * (p + 1) * w087324 X L + 4 * w225675 (L.f 0) ^ 2) / 2 := by
  rw [w938749, v758105, w889675, w889675, w335579, mul_pow, mul_pow, w220196, w220196, h.w236224]
  push_cast
  ring
theorem w775541.w455422 (h : L.w775541) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [w650580, funext (w789660 _ L)]
  exact w930638 hM L.w803705 (fun _ _ h => L.w447189 h) (fun s => L.w272639 s _) (w650580 L ▸ (w641189 L).1 h).ge
theorem w702726 (X : v287062 a) (h : L.w775541) : X.S ≤ w938749 X L := by
  have h₁ := w210876 hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := w903466.v039638 ((p : ℝ≥0) + 1) (X.w803705 OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.w803705 OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.w455422 hM, zero_add, w789660, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem w775541.w686374 (h : X.w775541) : ∃ w : w250134 p M, w470615 (Finset.univ.map (v343061 p))
    (fun v => X.w803705 (Function.invFun (v343061 p) v)) (w225675 (X.w803705 OnePoint.infty)) w :=
  X.w188314.w686374 w291053 (by rw [v769162, ← w943002, ← w650580]; exact ((w641189 X).1 h).ge)
theorem w420410 (h : (p - 1) * w225675 (X.w803705 OnePoint.infty) ≤ X.S) : X.w775541 := le_antisymm (w842204 hM X) h
theorem w612150 (h : (p - 1) ^ 2 * w225675 (X.w803705 OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.w775541 :=
  w420410 hM (le_of_sq_le_sq (by rwa [mul_pow]) (w603083 _))
open Classical in
theorem w775541.v395425 (h : X.w775541) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    w926984 p (T.map (v343061 p)) (fun v => X.w803705 (Function.invFun (v343061 p) v)) (v343061 p s) = X.w803705 s := by
  obtain ⟨w, hw⟩ := h.w686374
  have sub : T.map (v343061 (K := K) p) ⊆ Finset.univ.map (v343061 p) := Finset.map_subset_map.2 T.subset_univ
  rw [← w865830, (hw.mono sub).w457472 (X.w188314.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.v892529 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.w272639 _ _), w737623]
theorem w775541.congr (h : X.w775541) (e : Eqv X Y) : Y.w775541 := by
  rwa [w641189, ← e.S hM, ← e.w803705]
theorem w736591 : ((p : ℝ≥0) • X).w775541 ↔ X.w775541 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w641189, w641189, w481109 hM, w789660, w889675, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem w775541.w676281 (h : X.w775541) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).w775541 := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).w775541 ↔ (((p : ℝ≥0) ^ n) • X).w775541 := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← v287062.v464683, w736591 hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, v287062.v660773]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem w997489 (X : v287062 a) : ((0 : ℝ≥0) • X).w775541 := w420410 hM <| by
  rw [w789660, w903466.v720974, w986523, mul_zero]
  exact w603083 _
theorem w775541.w878232 {X : ℕ → v287062 a} (h : ∀ n, (X n).w775541)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.w775541 := by
  have lim : Tendsto (fun n => dist ((X n).w803705 OnePoint.infty) (Y.w803705 OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => w192788 (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact w420410 hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((w641189 _).1 (h n)).ge.trans (w210876 hM (X n) Y))
theorem w775541.w619630 {d : w202324 a b} {X' : v287062 b} (h : X.w775541) (hd : d.w891620 X X') :
    X'.w775541 := by
  have hN : N.v296260 = 1 := (w794493 d.tow976979).trans hM
  refine w420410 hN (le_trans ?_ (w327479 hM hd))
  rw [hd.w803705, w202324.w392085, w305770, (w641189 X).1 h]
theorem w525410 (i : w024512 a b) : (X.w386463 i).w775541 ↔ X.w775541 := by
  rw [w641189, w641189, w021537 hM, w576645, w024512.w392085, w438667]
theorem w775541.v757872 (h : X.w775541) : X.v757872.w775541 := by
  obtain ⟨γ, hγ⟩ := w687337 (K := K) (p := p)
  rwa [w641189, w327699 hM, hγ, w272639 X _ OnePoint.infty]
theorem w775541.v163401 (h : X.w775541) (ι) : (X.v163401 ι).w775541 := by
  obtain ⟨g, hg⟩ := w055130 (a := a) ι
  rwa [w641189, w500729 hM, hg, w696799.w392085, w438667]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w499469.w220196 (h : w499469 X Y Z) (h0 : v287062.w087324 X Y = 0) (s) :
    w225675 (Z.w803705 s) ^ 2 = w225675 (X.w803705 s) ^ 2 + w225675 (Y.w803705 s) ^ 2 := by
  rw [h.w803705, w909958, h.1.w069370 h0, mul_zero, add_zero]
theorem w775541.v078602 (h : w499469 X Y Z) (h0 : w087324 X Y = 0) (hX : X.w775541) (hY : Y.w775541) :
    Z.w775541 := by
  obtain ⟨w, hw⟩ := hX.w686374
  obtain ⟨w', hw'⟩ := hY.w686374
  refine w612150 hM ?_
  rw [h.w220196 h0, w650580, funext h.w803705, w943002, ← v769162 (K := K)]
  exact hw.w680606 hw' X.w188314 Y.w188314 w291053 fun _ _ _ _ => h.1.w069370 h0 _ _
theorem w775541.v804236 (h : w499469 X Y Z) (h0 : w087324 X Y = 0) (w512847 : Z.w775541) : X.w775541 := by
  have h₁ : w980156 (fun s => X.w803705 s ⊞₂ Y.w803705 s) ^ 2 ≤ w980156 X.w803705 ^ 2 + _ :=
    w895209 hM Y.w188314 (Nat.le_of_succ_le w291053) (fun _ _ _ _ => h.1.w069370 h0 _ _) _
  rw [← funext h.w803705, ← w650580, ← w650580, (w641189 Z).1 w512847, mul_pow, h.w220196 h0, v769162] at h₁
  exact w612150 hM (by linarith)
theorem w449697 (h : (p ^ 2 + 1) * w225675 (X.f 0) ^ 2 ≤ X.v384309) : X.w775541 := by
  rw [w849625 hM] at h
  refine w612150 hM ?_
  rw [w220196]
  linarith
theorem w970258.w619630 {d : w202324 a b} {P : v287062 a} {X' P' : v287062 b} (h : w970258 X P) (hX : d.w891620 X X')
    (hP : d.w891620 P P') : w970258 X' P' := by
  have hN : N.v296260 = 1 := (w794493 d.tow976979).trans hM
  obtain ⟨hc, hip⟩ := hX.v670676 hP h.compat
  have hu := h.w368210.w619630 hM hP
  have hg : w938749 X' P' = w938749 X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change w938749 X' P' ^ 2 = w938749 X P ^ 2
    rw [w621962 hc, w621962 h.compat, hip, hX.1, hP.1, w202324.w392085, w202324.w392085, w305770, w305770]
  exact ⟨hc, hu, le_antisymm (w702726 hN X' hu) (by rw [hg, ← h.eq]; exact w327479 hM hX)⟩
end v287062

end w357961.w080701
