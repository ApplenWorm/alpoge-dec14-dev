import P.M69616
import P.M61577

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w903466 v767560 NumberField w357961.w075803

structure v166225 where
  F : Type
  [w397363 : Field F]
  [w086941 : NumberField F]
  A₀ : v746865
  d₀ : v622112 A₀
  B : w585747 A₀ F
  dg : w122334 d₀ B
attribute [instance] v166225.w397363 v166225.w086941

namespace v166225
variable (A : v166225)
abbrev tow058570 : w058570 A.F := A.B.tow058570
abbrev M : w322504.{0} A.F := A.B.tow058570.M
abbrev v089970 := A.B.tow058570.act
abbrev v129527 : Type := 𝓞 A.F
abbrev w682678 : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev v163401 (P : A.w682678) := A.A₀.res P.1
abbrev v040221 (P : A.w682678) : A.M.Sub Unit →o (A.v163401 P).M.Sub Unit := A.B.red P
abbrev w420401 (P : A.w682678) (y : A.M.F) : (A.v163401 P).M.F := A.B.w420401 P y
abbrev v132842 (q : Nat.Primes) : w877358 (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev v968609 (S : A.M.Sub Unit) : Prop := A.B.tow058570.v968609 S
def w152852 (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.v968609 (y.step a)
abbrev w362792 (g : w354531) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.v089970.hom g).app Unit T
def v957260 (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.v957260 (y.step a)
def w389865 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.v957260 T + Real.log q * A.B.w689796 q T n
def w781854 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.v132842 q).b y n

theorem v296260 : A.M.v296260 = 1 := A.B.mass
theorem w943592 : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem w884336 (P : A.w682678) (S : A.M.Sub Unit) : w322504.w553964 (M := (A.v163401 P).M) (A.v040221 P S) = w322504.w553964 S := A.B.w884336 P S
theorem w058615 (P : A.w682678) : A.v040221 P ⊤ = ⊤ := A.B.w058615 P
theorem w009409 (P : A.w682678) (g : w354531) (S : A.M.Sub Unit) : A.v040221 P (A.w362792 g S) = ((A.v163401 P).act.hom g).app Unit (A.v040221 P S) :=
  A.B.w009409 P g Unit S
theorem w379882 : A.v957260 ⊤ = 0 := by
  rw [v957260, ← A.B.ext_top, A.dg.w625635 _ v746865.w515103, A.d₀.w379882]
theorem w978364 : A.v957260 ⊥ = 0 := by
  rw [v957260, ← w560912.w309117 (L' := A.M.Sub Unit) A.B.ext A.B.w258405, A.dg.w625635 _ v746865.w870049, A.d₀.w978364]
theorem w142242 {S : A.M.Sub Unit} (h : A.v968609 S) : A.v957260 S ≤ 0 := A.dg.nonpos S h
theorem w241300 (g : w354531) {S : A.M.Sub Unit} (h : A.v968609 S) : A.v957260 (A.w362792 g S) = A.v957260 S := A.dg.act g S h
theorem w713460 (ℓ) (g : w354531) (n : A.X ℓ) :
    (A.v132842 ℓ).w907786 (g • n) = (A.v132842 ℓ).w907786 n ∧ g • (v887503.o : A.X ℓ) = v887503.o :=
  ⟨(A.B.w167406 ℓ).w907786 g n.pt.2, (A.B.w167406 ℓ).w823544 g⟩
private theorem w654120 (ℓ) (g : w354531) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.v132842 ℓ).w893878 (A.tow058570.v481252 g y) = (A.B.w167406 ℓ).w640331 g ((A.v132842 ℓ).w893878 y) := by
  have hy' : (Set.range (A.tow058570.v481252 g y).step).Finite :=
    (hy.image ((A.v089970.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.v132842 ℓ).w199037 S ∈ (A.v132842 ℓ).T.C Unit := fun S => ((A.v132842 ℓ).pure S).1
  refine v887503.ext (Subtype.ext ((A.B.w167406 ℓ).w786141 g (fun β => (A.v132842 ℓ).T.w647272 _ _ (hC _))
    ((A.v132842 ℓ).T.w455080 _ ((A.v132842 ℓ).w893878 y).pt.2) ((A.v132842 ℓ).T.w455080 _ ((A.v132842 ℓ).w893878 _).pt.2) ((A.v132842 ℓ).w255624 y hy) ?_))
  simp only [(A.B.w167406 ℓ).w857491 g _ _ (hC _)]
  simpa only [← A.B.w922226, A.B.w378212, w058570.w372066] using (A.v132842 ℓ).w255624 _ hy'
theorem w504797 (ℓ) (g : w354531) (y z : A.M.F) (n : A.X ℓ) :
    (A.v132842 ℓ).v885041 (A.tow058570.v481252 g y) = g • (A.v132842 ℓ).v885041 y ∧
    (A.v132842 ℓ).b (A.tow058570.v481252 g z) (g • n) = (A.v132842 ℓ).b z n := by
  have key := (A.v132842 ℓ).w635701 _ ((A.B.w167406 ℓ).w733720 g) (A.tow058570.v481252 g)
    (A.tow058570.w342734 g).continuous (A.tow058570.w527087 g)
    (fun y => by rw [w560912.w219048, w560912.w219048, A.tow058570.w882102, A.tow058570.w136304])
    fun _ hy => A.w654120 ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem w870049 : A.v968609 ⊥ := v747052.v968609.bot Unit
theorem w515103 : A.v968609 ⊤ := v747052.v968609.top Unit
theorem w067405 {S S' : A.M.Sub Unit} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (S ⊓ S') := v747052.v968609.inf h h'
theorem w842092 {S S' : A.M.Sub Unit} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (S ⊔ S') := v747052.v968609.sup h h'
theorem w450670 (g : w354531) {S : A.M.Sub Unit} (h : A.v968609 S) : A.v968609 (A.w362792 g S) := h.v089970 g
variable {y z : A.M.F} {δ : ℝ}
theorem w152852.v850030 {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.v968609 S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.w152852 y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ w515103, e ▸ w870049, hs _ e]
theorem w152852.w432564 (hz : A.w152852 z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.w152852 y :=
  w152852.v850030 hz.1 (Set.forall_mem_range.2 hz.2) h
theorem w152852.v665726 : A.w152852 0 :=
  w152852.v850030 Set.finite_empty (by simp) fun a => by rw [w560912.w767154]; split_ifs <;> simp
theorem w152852.v777704 {S : A.M.Sub Unit} (h : A.v968609 S) : A.w152852 (w560912.v777704 S) :=
  w152852.v850030 (Set.finite_singleton S) (by simpa using h) fun a => by rw [w560912.w340612]; split_ifs <;> simp
theorem w152852.smul (h : A.w152852 y) (ξ : ℝ≥0) : A.w152852 (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [w903466.zero_smul']; exact w152852.v665726
  · exact h.w432564 fun a => .inr (.inr ⟨_, (w560912.w927538 hξ y a).symm⟩)
theorem w152852.v933416 (h : A.w152852 y) (c : ℝ) : A.w152852 (y.v933416 c) :=
  h.w432564 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem w152852.v311397 (h : A.w152852 y) (a : ℝ≥0) : A.w152852 (y.v311397 a) :=
  h.w432564 fun b => by rw [w560912.w664324]; split_ifs <;> simp
theorem w152852.v189190 (h : A.w152852 y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.w152852 (y.v189190 δ θ hδ) :=
  h.w432564 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem w152852.v481252 (h : A.w152852 y) (g : w354531) : A.w152852 (A.tow058570.v481252 g y) :=
  ⟨(h.1.image ((A.v089970.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => w450670 g (h.2 a)⟩
theorem w152852.box (h : A.w152852 y) (h' : A.w152852 z) : A.w152852 (y ⊞₂ z) :=
  ⟨w560912.w372661 h.1 h'.1, w560912.w534752 (𝒟 := {S | A.v968609 S}) (fun _ => w322504.w060036)
    (fun _ => w322504.w297200) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.w682678)
theorem w345391 (y : A.M.F) (a : ℝ) : (A.w420401 P y).step a = A.v040221 P (y.step a) := rfl
theorem w817772 (ξ : ℝ≥0) (y : A.M.F) : A.w420401 P (ξ • y) = ξ • A.w420401 P y := w560912.w903514 _ _ _ ξ y
theorem w997375 (y : A.M.F) (c : ℝ) : A.w420401 P (y.v933416 c) = (A.w420401 P y).v933416 c := rfl
theorem w757567 (y : A.M.F) (a : ℝ≥0) : A.w420401 P (y.v311397 a) = (A.w420401 P y).v311397 a :=
  w560912.w444383 _ _ _ a y
theorem w526263 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.w420401 P (y.v189190 δ θ hδ) = (A.w420401 P y).v189190 δ θ hδ := rfl
theorem w925127 (g : w354531) (y : A.M.F) : A.w420401 P (A.tow058570.v481252 g y) = (A.v163401 P).v481252 g (A.w420401 P y) :=
  w560912.ext (funext fun a => A.w009409 P g (y.step a))
theorem w006805 (S : A.M.Sub Unit) : A.w420401 P (w560912.v777704 S) = w560912.v777704 (A.v040221 P S) := w560912.w051598 _ _ _ S
theorem w913803 (y : A.M.F) : (A.w420401 P y).v008408 = y.v008408 := w560912.w311355 _ _ _ y
theorem w194888 (y : A.M.F) : (A.w420401 P y).v463997 = y.v463997 := w560912.w274516 _ _ _ y
theorem w466093 (y : A.M.F) : w225675 (A.w420401 P y) = w225675 y := (w560912.w023146 _ _ _ y y).2
theorem w586893 : LipschitzWith 1 (A.w420401 P) := w560912.w670827 _ (A.w884336 P) (A.w058615 P)
theorem w191662 (y z : A.M.F) : w530770 y z ≤ w530770 (A.w420401 P y) (A.w420401 P z) := (w560912.w023146 _ _ _ y z).1
theorem w267651 {y : A.M.F} {R : ℕ} (h : w904492.w327685 y R) : w904492.w327685 (A.w420401 P y) R :=
  ⟨fun a => congrArg (A.v040221 P) (h.1 a), (congrArg (A.v040221 P) h.2.1).trans (A.w058615 P),
    (congrArg (A.v040221 P) h.2.2).trans (w560912.w309117 _ (A.w884336 P))⟩


theorem w308168 (y : A.A₀.M.F) : A.w420401 P (A.B.w236950 y) = A.A₀.w420401 P.1 y := w560912.ext (funext fun _ => A.B.w027194 P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem w788067 (h : A.w152852 y) : Integrable fun a => A.v957260 (y.step a) :=
  w560912.w517048 h.1 A.v957260 A.w978364 A.w379882
theorem w285291 (h : A.w152852 y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem w379477 : A.D 0 = 0 := by
  simp only [D, w560912.w767154, apply_ite A.v957260, A.w379882, A.w978364, ite_self, integral_zero, neg_zero]
theorem w086212 {S : A.M.Sub Unit} : A.D (w560912.v777704 S) = -A.v957260 S := by
  have e : (fun a => A.v957260 ((w560912.v777704 S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.v957260 S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [w560912.w810909 S h₀, A.w379882, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [w560912.w429276 S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [w560912.w768250 S h₁, A.w978364, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem w316874 (g : w354531) (h : A.w152852 y) : A.D (A.tow058570.v481252 g y) = A.D y := by
  simp only [D, v957260, w058570.w372066, A.dg.act g _ (h.2 _)]
theorem w179796 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).v933416 c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).v933416 c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.v957260 ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [w903466.zero_smul', A.w379477, NNReal.coe_zero, zero_mul]
  · simp only [D, w560912.w927538 hξ]
    rw [Measure.integral_comp_div fun a => A.v957260 (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem w277124 (h : A.w152852 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.v189190 δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using w560912.w769969 h.1 hδ (fun S => -A.v957260 S) (by rw [A.w978364, neg_zero])
    (by rw [A.w379882, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem w969329 (h : A.w152852 y) (a : ℝ≥0) : A.D (y.v311397 a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.w788067 h) (A.w788067 (h.v311397 a)) fun b => ?_)
  simp only [w560912.w664324]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.w379882.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.w978364.symm
theorem w577488 (y : A.M.F) (c : ℝ) : A.D (y.v933416 c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.v957260 (y.step a)) c)
theorem w665973 (w971534 : A.w152852 y) {r : ℝ} (hy : y.v804745 r) (t : ℝ≥0) :
    ∃ y', A.w152852 y' ∧ w904492.w327685 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  obtain ⟨θ, hθ, hD⟩ := A.w277124 (w971534.smul t) one_pos
  refine ⟨((t • y).v189190 1 θ one_pos).v933416 (-θ), ((w971534.smul t).v189190 θ one_pos).v933416 _,
    w352097.w948806 (hy.smul t) hθ, ?_, ?_⟩
  · rw [w577488, ← A.w179796 t 0 y, w560912.w352774]
    exact hD
  · have shift := w560912.w287306 mass ((t • y).v189190 1 θ one_pos) (-θ)
    have round := w560912.w756577 (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).v189190 1 θ one_pos).v933416 (-θ)) ((t • y).v189190 1 θ one_pos) (t • y), hθ.2]
end Height
end v166225

end w439130.w906888.w682013
