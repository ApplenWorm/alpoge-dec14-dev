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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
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

theorem w845756 : (Finset.univ.map (v343061 (K := K) p)).card = p + 1 := by rw [Finset.card_map,
    Finset.card_univ, w612760]

theorem w264318 {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (v343061 (K := K) p), f (Function.invFun (v343061 p) v) = ∑ s, f s := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => by rw [w737623]

private theorem w291053 : 3 ≤ (Finset.univ.map (v343061 (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [w845756]; omega

private theorem v769162 : ((Finset.univ.map (v343061 (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [w845756]; push_cast; ring

private theorem w509808 {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → w560912.w880964 (z s) (z t))
    {n : ℝ}
    (hn : ∀ s, w225675 (z s) = n) : w435863 (Finset.univ.map (v343061 p)) (fun v => z (Function.invFun (v343061
        p) v)) n := ⟨by simpa [w737623] using ho, by simpa [w737623] using hn⟩

private theorem v287062.w188314 (X : v287062 a) : w435863 (Finset.univ.map (v343061 p))
    (fun v => X.w803705 (Function.invFun (v343061 p) v)) (w225675 (X.w803705 OnePoint.infty)) := w509808 (fun _
        _ h => X.w447189 h) fun s => X.w272639 s OnePoint.infty

end w739280
theorem w943002 (z : OnePoint (ZMod p) → M.F) :
    w980156 z = w225675 (v090231 p (Finset.univ.map (v343061 p)) fun v => z (Function.invFun (v343061 p) v)) := (w722065
        p _ _ OnePoint.infty).symm

theorem w001709 (φ : M.tov747052.Hom N.tov747052) (h : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) =
    w322504.w553964 A)
    (z : OnePoint (ZMod p) → M.F) : w980156 (fun s => w322504.w842033 φ h (z s)) = w980156 z := by
  simp only [w980156, w590955]
  rw [w761758]
  set x := w926984 p (Finset.univ.map (v343061 (K := K) p)) (fun v => z (Function.invFun (v343061 p) v))
      OnePoint.infty
  exact (w560912.w023146 _ _ _ x x).2

theorem w639365 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : w980156 (fun s => z (γ • s)) =
    w980156 z := by
  classical
  set w513058 := (γ⁻¹).map (algebraMap (ZMod p) K) with w029894
  have hr : ∀ s, v343061 (K := K) p (γ⁻¹ • s) = w513058 • v343061 p s := fun s => OnePoint.map_smul _ γ⁻¹ s
  have hN : (Finset.univ.map (v343061 (K := K) p)).image (w513058 • ·) = Finset.univ.map (v343061 p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    have e : ((w513058 • ·) ∘ v343061 (K := K) p) = v343061 p ∘ (γ⁻¹ • ·) := funext fun s => (hr s).symm
    rw [e, ← Finset.image_image, Finset.image_univ_of_surjective (MulAction.surjective γ⁻¹)]
  simp only [w980156, w590955]
  symm
  rw [← w678198 p _ (fun v => z (Function.invFun (v343061 p) v)) OnePoint.infty w513058,
    w862496 p _ _ (w513058 • OnePoint.infty) OnePoint.infty, hN]
  refine congrArg w225675 (w771558 p _ _ _ _ fun v w573381 => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 w573381
  have e : w513058⁻¹ • v343061 (K := K) p s = v343061 p (γ • s) := by
    rw [w029894, ← map_inv, inv_inv]; exact (OnePoint.map_smul _ γ s).symm
  simp only [e, w737623]

theorem w818431 (z : OnePoint (ZMod p) → M.F) : w980156 (fun s => (p : ℝ≥0) • z s) = p * w980156 z := by
  have h := w878228 (p := p) (z := fun v => z (Function.invFun (v343061 p) v)) (s := OnePoint.infty)
    (C := Finset.univ) (e := 1)
  simp only [pow_one] at h
  simp only [w980156, w590955]
  rw [w862496 p _ _ OnePoint.infty (v485831 p 1 OnePoint.infty), h, w889675, NNReal.coe_natCast]

theorem v287062.w650580 (X : v287062 a) : X.S = w980156 X.w803705 := by simp only [S, star, w980156, _root_.one_smul]

theorem v287062.w641189 (X : v287062 a) : X.w775541 ↔ X.S = (p - 1) * w225675 (X.w803705
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem w841785 (hM : M.v296260 = 1) (d : w322504.w976979 M N) (z : OnePoint (ZMod p) → M.F) :
    w980156 z ≤ w980156 fun s => d.w392085 (z s) := w957143 p _ _ _ d _

theorem w620413 (hM : M.v296260 = 1) (z z' : OnePoint (ZMod p) → M.F) :
    w980156 z ≤ w980156 z' + ∑ s, dist (z s) (z' s) := by
  set A := w926984 p (Finset.univ.map (v343061 (K := K) p)) (fun v => z (Function.invFun (v343061 p) v))
      OnePoint.infty
  set B := w926984 p (Finset.univ.map (v343061 (K := K) p)) (fun v => z' (Function.invFun (v343061 p) v))
      OnePoint.infty
  have t : w225675 A ≤ w225675 B + dist A B := (dist_triangle A B 0).trans_eq (add_comm _ _)
  have l := w228926 p (Finset.univ.map (v343061 (K := K) p)) (fun v => z (Function.invFun (v343061 p) v))
    (fun v => z' (Function.invFun (v343061 p) v)) OnePoint.infty
  rw [w264318 (fun s => dist (z s) (z' s))] at l
  simp only [w980156, w590955]
  linarith

theorem w097808 (hM : M.v296260 = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, w225675
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → w530770 (z s) (z s') = t) : w980156 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t :=
        w654707 (z := fun v => z (Function.invFun (v343061 p) v)) w845756
    (Fact.out : p.Prime).pos (by simpa [w737623] using hn) (by simpa [w737623] using ht) _

theorem w756952 (hM : M.v296260 = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : w560912.w880964
    n n')
    (hk : ∀ s, w560912.w746031 n n' (z s)) (h0 : ∑ s, w530770 (z s) n = 0) :
    w980156 (fun s => z s ⊞₂ n) ^ 2 = w980156 z ^ 2 + (p + 1) ^ 2 * w225675 n ^ 2 := by
  have hk' : ∀ v ∈ Finset.univ.map (v343061 (K := K) p), w560912.w746031 n n' (z (Function.invFun (v343061 p)
      v)) :=
    fun v _ => hk _
  have e := w406516 p _ _ OnePoint.infty h hk' fun _ => 1
  simp only [one_smul, Finset.sum_const, nsmul_eq_mul, mul_one, w845756] at e
  have i0 := w588833 h hk' OnePoint.infty
  rw [w264318 (fun s => w530770 (z s) n), h0] at i0
  simp only [w980156, w590955]
  rw [e, w909958, w659468, i0, w889675]
  push_cast
  ring

theorem w930638 (hM : M.v296260 = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → w560912.w880964 (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, w225675 (z s) = n) (h : (p - 1) * n ≤ w980156 z) : w980156 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [w943002]
  refine (w509808 ho hn).w478051 w291053 (by rw [v769162, ← w943002]; exact h)
      ?_
  rw [w845756]; push_cast; field_simp

namespace v287062
variable {X Y Z L : v287062 a} (hM : M.v296260 = 1)
include hM
theorem v816117 (X : v287062 a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp only
    [star, w789660, _root_.one_smul]

theorem w210940 (X : v287062 a) (l : ℝ≥0) (t) : w225675 (X.star l t) = (l • X).S := by
  rw [v816117 hM, S, star, star, w590955, w590955, w862496 p _ _ t OnePoint.infty]

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [v287062.star, h.w803705]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := by rw [v287062.S, v287062.S, Eqv.star hM h]

theorem w790861 (i : w024512 a b) (X : v287062 a) (l t) : (X.w386463 i).star l t = i.w392085 (X.star l t)
    := by
  simp only [star, w590955, w576645, w024512.w392085, ← w919229]
  rw [w761758]

theorem w021537 (i : w024512 a b) (X : v287062 a) : (X.w386463 i).S = X.S := by
  rw [S, S, w790861 hM]
  exact w438667 i.hom (i.w553964 Unit) _

theorem w327699 (X : v287062 a) : X.v757872.S = X.S := by
  obtain ⟨γ, hγ⟩ := w687337 (K := K) (p := p)
  rw [w650580, w650580, show X.v757872.w803705 = fun s => X.w803705 (γ • s) from funext (hγ X), w639365]

theorem w500729 (X : v287062 a) (ι) : (X.v163401 ι).S = X.S := by
  obtain ⟨g, hg⟩ := w055130 (a := a) ι
  rw [w650580, w650580, show (X.v163401 ι).w803705 = fun s => a.w392085 g (X.w803705 s) from funext (hg X)]
  exact w001709 _ _ _

theorem w327479 {d : w202324 a b} {X' : v287062 b} (h : d.w891620 X X') : X.S ≤ X'.S := by
  rw [w650580, w650580, show X'.w803705 = fun s => d.w392085 (X.w803705 s) from funext h.w803705]
  exact w841785 hM d.tow976979 X.w803705

theorem w849625 (X : v287062 a) : X.v384309 = (p + 1) ^ 2 * w225675 (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have e : X.w725965 = w590955 (fun s => X.w803705 s ⊞₂ (1 / 2 : ℝ≥0) • X.V) OnePoint.infty := by
    rw [w725965]; congr 1; funext s; exact (X.w354287 s).1.symm
  have key := w756952 hM X.w803705 (X.w816516.smul (1 / 2))
    (fun s => X.w816516.w305559 ((w863753 X).w341521 s).1 (1 / 2))
    (Finset.sum_eq_zero fun s _ => X.w218133 s)
  rw [v384309, e]
  change w980156 _ ^ 2 = _
  rw [key, ← w650580, w889675, mul_pow, w538320]
  push_cast
  ring

theorem w842204 (X : v287062 a) : X.S ≤ (p - 1) * w225675 (X.w803705 OnePoint.infty) := by
  rw [w650580, w943002, ← v769162 (K := K)]
  exact X.w188314.w791524 (by have := w291053 (K := K) (p := p); omega)

theorem w210876 (X Y : v287062 a) : X.S ≤ Y.S + (p + 1) * dist (X.w803705 OnePoint.infty) (Y.w803705
    OnePoint.infty) := by
  rw [w650580, w650580]
  refine (w620413 hM X.w803705 Y.w803705).trans_eq ?_
  rw [Finset.sum_congr rfl fun s _ => w523684 X Y s OnePoint.infty, Finset.sum_const,
      Finset.card_univ,
    w612760, nsmul_eq_mul]
  push_cast
  ring

theorem w481109 (X : v287062 a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [w650580, w650580, ← w818431, show ((p : ℝ≥0) • X).w803705 = fun s => (p : ℝ≥0) • X.w803705 s from funext
      (w789660 _ X)]

omit [IsAlgClosed K] hM in
theorem w621962 (h : v874542 X L) : w938749 X L ^ 2 =
    ((p + 1) ^ 2 * w225675 (X.f 0) ^ 2 - 4 * (p + 1) * w087324 X L + 4 * w225675 (L.f 0) ^ 2) / 2 := by
  rw [w938749, v758105, w889675, w889675, w335579, mul_pow, mul_pow, w220196, w220196,
    h.w236224]
  push_cast
  ring

theorem w775541.w455422 (h : L.w775541) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [w650580, show ((2 / ((p : ℝ≥0) + 1)) • L).w803705 = fun s => (2 / ((p : ℝ≥0) + 1)) • L.w803705 s from
    funext (w789660 _ L)]
  exact w930638 hM L.w803705 (fun _ _ hst => L.w447189 hst) (fun s => L.w272639 s OnePoint.infty)
    (by rw [← w650580]; exact h.ge)

theorem w702726 (X : v287062 a) (h : L.w775541) : X.S ≤ w938749 X L := by
  have hc : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := by field_simp
  refine (w210876 hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.w455422 hM, zero_add, w938749, w789660]
  conv_rhs => rw [← hc, ← _root_.smul_smul, w903466.v039638]
  push_cast
  rfl

omit [IsAlgClosed K] hM in
private theorem w775541.w686374 (h : X.w775541) : ∃ w : w250134 p M, w470615 (Finset.univ.map
    (v343061 p))
    (fun v => X.w803705 (Function.invFun (v343061 p) v)) (w225675 (X.w803705 OnePoint.infty)) w :=
        X.w188314.w686374 w291053
    (by rw [v769162, ← w943002, ← w650580]; exact h.ge)

theorem w420410 (h : (p - 1) * w225675 (X.w803705 OnePoint.infty) ≤ X.S) : X.w775541 :=
    le_antisymm (w842204 hM X) h

theorem w612150 (h : (p - 1) ^ 2 * w225675 (X.w803705 OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.w775541 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine w420410 hM ((pow_le_pow_iff_left₀ ?_ (show 0 ≤ X.S from w603083 _) two_ne_zero).1
    (by rw [mul_pow]; exact h))
  exact mul_nonneg (by linarith) (w603083 _)

open Classical in
theorem w775541.v395425 (h : X.w775541) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    w926984 p (T.map (v343061 p)) (fun v => X.w803705 (Function.invFun (v343061 p) v)) (v343061 p s) = X.w803705 s := by
  obtain ⟨w, hw⟩ := h.w686374
  have hT' : T.map (v343061 p) ⊆ Finset.univ.map (v343061 (K := K) p) := Finset.map_subset_map.2
      (Finset.subset_univ _)
  have hc : (T.map (v343061 (K := K) p)).card = 3 := by rw [Finset.card_map, hT]
  rw [← w865830, (hw.mono hT').w457472 (X.w188314.mono hT') (by omega), hc]
  have h1 : ((3 - 2 : ℕ) : ℝ≥0) = 1 := by norm_num
  rw [h1, _root_.one_smul, hw.v892529 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.w272639 _ _),
      w737623]

theorem w775541.congr (h : X.w775541) (e : Eqv X Y) : Y.w775541 := by
  unfold w775541 at *
  rwa [← Eqv.star hM e, ← e.w803705]

theorem w736591 : ((p : ℝ≥0) • X).w775541 ↔ X.w775541 := by
  rw [w641189, w641189, w481109 hM, w789660, w889675, NNReal.coe_natCast,
    show ((p : ℝ) - 1) * (p * w225675 (X.w803705 OnePoint.infty)) = p * ((p - 1) * w225675 (X.w803705
        OnePoint.infty)) by ring,
    mul_right_inj' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem w775541.w676281 (h : X.w775541) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).w775541 := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, v287062.v660773]; exact h
  | succ k ih =>
    rw [zpow_add_one₀ hp, mul_comm, ← v287062.v464683]
    exact (w736591 hM).2 ih
  | pred k ih =>
    refine (w736591 hM).1 ?_
    rw [v287062.v464683, zpow_sub_one₀ hp, mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    exact ih

theorem w997489 (X : v287062 a) : ((0 : ℝ≥0) • X).w775541 := by
  rw [w641189, w650580, show ((0 : ℝ≥0) • X).w803705 = fun _ => 0 from
    funext fun s => by rw [w789660, w903466.v720974]]
  simp only [w980156, w590955, w686456, w986523, mul_zero]

theorem w775541.w878232 {X : ℕ → v287062 a} (h : ∀ n, (X n).w775541)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.w775541 := by
  have hd : Tendsto (fun n => dist ((X n).w803705 OnePoint.infty) (Y.w803705 OnePoint.infty)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => w192788 _ _ _) (by
      simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1
          hh)).div_const 2)
  have hS : Tendsto (fun n => (X n).S) atTop (𝓝 Y.S) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using hd.const_mul ((p : ℝ) + 1)))
    have a₂ := w210876 hM Y (X n)
    rw [dist_comm] at a₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [w210876 hM (X n) Y]
  exact tendsto_nhds_unique hS ((((tendsto_iff_dist_tendsto_zero.2 hd).dist
      tendsto_const_nhds).const_mul
    ((p : ℝ) - 1)).congr fun n => (h n).symm)

theorem w775541.w619630 {d : w202324 a b} {X' : v287062 b} (h : X.w775541) (hd : d.w891620 X X') :
    X'.w775541 := by
  refine w420410 (d.tow976979.v296260.trans hM) ?_
  rw [hd.w803705, w202324.w392085, w322504.w976979.w785356]
  exact h.ge.trans (w327479 hM hd)

theorem w525410 (i : w024512 a b) : (X.w386463 i).w775541 ↔ X.w775541 := by
  rw [w641189, w641189, w021537 hM, w576645, w024512.w392085, w438667 i.hom (i.w553964 Unit)]

theorem w775541.v757872 (h : X.w775541) : X.v757872.w775541 := by
  obtain ⟨γ, hγ⟩ := w687337 (K := K) (p := p)
  rw [w641189, w327699 hM, hγ, X.w272639 (γ • OnePoint.infty) OnePoint.infty]
  exact h

theorem w775541.v163401 (h : X.w775541) (ι) : (X.v163401 ι).w775541 := by
  obtain ⟨g, hg⟩ := w055130 (a := a) ι
  rw [w641189, w500729 hM, hg, w696799.w392085, w438667 (a.hom g) (a.w553964 g Unit)]
  exact h

omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w499469.w220196 (h : w499469 X Y Z) (h0 : v287062.w087324 X Y = 0) (s) :
    w225675 (Z.w803705 s) ^ 2 = w225675 (X.w803705 s) ^ 2 + w225675 (Y.w803705 s) ^ 2 := by
  rw [h.w803705, w909958, h.1.w069370 h0 s s]
  ring

theorem w775541.v078602 (h : w499469 X Y Z) (h0 : w087324 X Y = 0) (hX : X.w775541) (hY : Y.w775541) :
    Z.w775541 := by
  obtain ⟨w943191, w167091⟩ := hX.w686374
  obtain ⟨w448475, w381114⟩ := hY.w686374
  refine w612150 hM ?_
  rw [w499469.w220196 h h0, w650580, w943002, ← v769162 (K := K)]
  simpa only [h.w803705] using
    w167091.w680606 w381114 X.w188314 Y.w188314 w291053 fun _ _ _ _ => h.1.w069370 h0 _ _

theorem w775541.v804236 (h : w499469 X Y Z) (h0 : w087324 X Y = 0) (w512847 : Z.w775541) : X.w775541 := by
  have key := w895209 (p := p) (z := fun v => X.w803705 (Function.invFun (v343061 p) v)) hM
      Y.w188314
    (by have := w291053 (K := K) (p := p); omega) (fun _ _ _ _ => h.1.w069370 h0 _ _)
        OnePoint.infty
  simp only [← h.w803705, v769162] at key
  change w980156 Z.w803705 ^ 2 ≤ w980156 X.w803705 ^ 2 + _ at key
  rw [← w650580, ← w650580, (w641189 Z).1 w512847, mul_pow, w499469.w220196 h h0] at key
  exact w612150 hM (by linarith)

theorem w449697 (h : (p ^ 2 + 1) * w225675 (X.f 0) ^ 2 ≤ X.v384309) : X.w775541 := by
  refine w612150 hM ?_
  rw [w849625 hM] at h
  rw [w220196]
  nlinarith

theorem w970258.w619630 {d : w202324 a b} {P : v287062 a} {X' P' : v287062 b} (h : w970258 X P) (hX :
    d.w891620 X X')
    (hP : d.w891620 P P') : w970258 X' P' := by
  have hP' := h.w368210.w619630 hM hP
  refine ⟨(hX.v670676 hP h.compat).1, hP', le_antisymm (w702726 (d.tow976979.v296260.trans hM) X' hP')
      ?_⟩
  have hg : w938749 X' P' ≤ w938749 X P := by
    rw [w938749, w938749, hX.w803705, hP.w803705, w202324.w392085, w202324.w392085, ← w322504.w976979.w547964, ←
        w322504.w976979.w547964]
    exact (d.tow976979.w178083.dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul])
  exact hg.trans (h.eq.symm.trans_le (w327479 hM hX))

end v287062

end w357961.w080701
