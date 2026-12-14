import P.M38138
import P.M60705
import P.M16955
import P.M29448
import P.M44118
import P.M28137

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w704127 w436391 w304597 w616670 w957165 v957874 w340883 v080436 w344779 v834982 w478944 w207321 w110173)

namespace w764462

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [w694147 L] (C : w420018 Ω L) {F : B → Set Ω}

theorem w706693 (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.w600719
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.w391559 _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

theorem w858378 (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.w476128
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.w816944 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

theorem w551690 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, w706693 C hF]
  simp

theorem w081182 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, w858378 C hF]
  simp
end Finite

section w738162
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : v080436 B)

theorem w510021 : v957874 (Pi.single β 1) (Pi.single β 1) ω = w340883 ω β := by
  simp [v957874, w340883, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem w070249 : v957874 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [v957874, Pi.single_apply, apply_ite NNReal.toReal]

theorem w994687 : v957874 0 1 ω = ∑ β, (ω β).2 := by
  simp [v957874]

theorem w099110 (a : ℝ) : MeasurableSet {ω : v080436 B | a ≤ w340883 ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp w110173)
theorem w551529 : MeasurableSet {ω : v080436 B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end w738162

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w155711 (hι : Nonempty ι) (w578199 : ∀ l, 0 < dep l) : Nonempty (w036615 dep) :=
  ⟨⟨(hι.some, 0), w578199 hι.some⟩⟩

theorem w831099 (T : Finset ι) : o097893 dep T = (v834982 dep T).card := by
  unfold o097893 v834982 w036615.v153197
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem w791593 {L : Type} [Lattice L] (s : w816080) {V : Type} [Zero V] (f : v995607 dep V → L)
    (hB : Nonempty (w036615 dep)) (S : L) :
    S ≤ (w816080.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (w816080.w142726 dep s β).eval f := by
  have hmem : ∀ β : w036615 dep, β ∈ (Finset.univ : Finset (w036615 dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold w816080.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [w689164.w940768]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem w065145 (y : ι → ZMod (p ^ n)) (E : w536022 dep → w080701.w131897 → ZMod (p ^ n)) :
    v099498 dep y E = w436391 (fun β : w036615 dep => ((y β.1.1).val : ℤ)) E := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  funext ⟨β, b⟩
  cases b
  · show E (β, false) + y β.1.1 • E (β, true) = E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem w987732 (s t : w036615 dep → ℝ≥0) : wt dep (n := n) s t = w304597 n (w957165 dep) s t := rfl

variable {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)} (d : w704127 ζ κ (w957165 dep) E) (σ : ℝ)

include d in
theorem w136967 (x : v995607 dep (ι → ZMod (p ^ n))) : w616971 ζ E σ x =
    d.w281695.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold w616971
  rw [w065145, w987732]
  rfl

theorem w701610 (s t : w036615 dep → ℝ≥0) (c : ℝ) :
    w616971 ζ E σ ⟨0, s, t, c⟩ = d.w281695.C.cell {ω | c * σ ≤ v957874 s t ω} := by
  rw [w136967 d, ← d.w281695.w536150]
  congr 1
  funext β
  simp

theorem w678253 (β : w036615 dep) (α : ℝ) :
    w616971 ζ E σ (w816080.w907786 dep β α) = d.w281695.C.cell {ω | α * σ ≤ w340883 ω β} := by
  simp only [w816080.w907786, w701610 d, w510021]

theorem w510181 (β : w036615 dep) :
    w616971 ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.w281695.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [w701610 d, w070249, zero_mul]

variable {σ} {s : w816080} {P : w478944} (hB : Nonempty (w036615 dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem w224430 : (w816080.M dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ) = d.w281695.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := w551690 d.w281695.C (S := S) fun β => (w099110 (B := w036615 dep) β P.A).inter (w551529 β)
  simp only [d.w281695.C.w391559 _ _ (w099110 _ _) (w551529 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [w791593 s _ hB]
  simp only [w816080.w142726, w689164.w148012, w689164.w328088, le_inf_iff, w678253 d, w510181 d, hA]

include hB hA hN hΔ
theorem w156008 : (w816080.v129527 dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ) = d.w281695.v129527 P := by
  have w741909 : MeasurableSet {ω : v080436 (w036615 dep) | ∃ β, P.A + P.Δ ≤ w340883 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => w099110 β _
  have w305633 : MeasurableSet {ω : v080436 (w036615 dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : w616971 ζ E σ (w816080.v036057 dep s 1 1) = d.w281695.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [w816080.v036057, w701610 d, one_mul, hN]
    congr 1
    ext ω
    simp [v957874]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [w816080.v129527, w689164.w148012, w224430 d hB hA, w207321.v129527, w478944.w179815,
    d.w281695.C.w391559 _ _ P.w352401 (w741909.union w305633), d.w281695.C.w816944 _ _ w741909 w305633]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (w081182 d.w281695.C fun β => w099110 (B := w036615 dep) β (P.A + P.Δ)).symm)
  simp only [w689164.w945229, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, w689164.w328088,
    w678253 d, cut, scale]

theorem w707343 (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (w816080.S dep s (.t z T θ)).eval (w616971 ζ E σ) =
      d.w281695.M P ⊓ d.w281695.Y (fun β => ((z β.1.1).val : ℤ)) (w344779 (v834982 dep T)) 0
        ((v834982 dep T).card * P.A - θ * P.N) ⊔ d.w281695.v129527 P := by
  have weight : (fun β : w036615 dep => if w036615.v153197 β ∈ T then (1 : ℝ≥0) else 0) = w344779 (v834982 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [w344779, v834982, w036615.v153197, h]
  have scale : (o097893 dep T * s.A - θ * s.N) * σ = (v834982 dep T).card * P.A - θ * P.N := by
    rw [w831099, hA, hN]; ring
  simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088, w224430 d hB hA, w156008 d hB hA hN hΔ, w136967 d,
    w816080.w305471, weight, scale]

theorem w229157 (ω : ι → ℝ≥0) (γ : ℝ) :
    (w816080.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (w616971 ζ E σ) =
      d.w281695.M P ⊓ d.w281695.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.w281695.v129527 P := by
  simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088, w224430 d hB hA, w156008 d hB hA hN hΔ, w816080.v036057,
    w701610 d, d.w281695.w536150, w036615.v153197, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem w350706 {m : ℕ} (hm : m ≤ n) (y : ℤ) : (((y : ZMod (p ^ n)).val : ℤ)) ≡ y [ZMOD (p : ℤ) ^ m] := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem w053617 (w578199 : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    w560388.w846893.w084218 dep (w080701.w702044 p) (w560388.w846893.w664217 p (w080701.w702044 p) y) w θ =
      w560388.w846893.w084218 dep (w080701.w702044 p)
        (w560388.w846893.w664217 p (w080701.w702044 p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ :=
  w560388.w846893.w958461 fun l _ =>
    w560388.w846893.w049429 (w350706 (w578199 l) _).symm

variable (p dep) {V : Type} (N : ℝ)
theorem w072213 (w578199 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : w667447 ι V) :
    w124998 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = w124998 p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (w560388.w846893.w181772 p dep _ N)
      (w560388.w846893.w958461 fun l _ =>
        w560388.w846893.w049429 (w350706 (w578199 l) _))
  | c ω γ => rfl

theorem w884899 (w578199 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : w689164 (w667447 ι V)) :
    w726233 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = w726233 p dep N y x x' := by
  have e : w124998 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = w124998 p dep N y :=
    funext (w072213 p dep N w578199 y)
  rw [w726233, w726233, e]
end Mirror

end w764462

theorem w762771 : w018541 :=
  ⟨fun d => w764462.w224430 d, fun d => w764462.w156008 d, fun d => w764462.w707343 d,
    fun d => w764462.w229157 d, w764462.w053617⟩
end w439130.G
