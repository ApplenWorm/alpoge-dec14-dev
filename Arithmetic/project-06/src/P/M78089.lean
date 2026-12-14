module

public import P.M33392
import P.M46035
import P.M87063
import P.M26432

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v746865
variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w558743 (A : v746865) : (⊤ : A.M.Sub Unit) ∈ A.v160903 := A.tow058570.w558743
theorem w440099 (A : v746865) : (⊥ : A.M.Sub Unit) ∈ A.v160903 := A.tow058570.w440099
theorem w819018 {U : A.M.Sub Unit} (h : U ∈ A.v160903) : A.v968609 U := v747052.v968609.gen h
theorem w870049 : A.v968609 (⊥ : A.M.Sub ι) := v747052.v968609.bot ι
theorem w515103 : A.v968609 (⊤ : A.M.Sub ι) := v747052.v968609.top ι
theorem w067405 {S S' : A.M.Sub ι} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (S ⊓ S') := v747052.v968609.inf h h'
theorem w842092 {S S' : A.M.Sub ι} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (S ⊔ S') := v747052.v968609.sup h h'
theorem w807091 (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 (S.map t : A.M.Sub κ) := v747052.v968609.map t h
theorem w258868 (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.v968609 S) : A.v968609 (S.v663963 t : A.M.Sub ι) :=
  v747052.v968609.comap t h
theorem w943417 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 (v569334 t S) :=
  w067405 h (w258868 _ w870049)
theorem w999643 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (w550236 S S') :=
  v747052.v968609.w530411 h h'
theorem w929122 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.v968609 (S j)) :
    A.v968609 (v747052.Sub.v361912 S : A.M.Sub (ι × J)) := v747052.v968609.v361912 h
theorem w259242 {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.v968609 (S j)) : A.v968609 (⨅ j, S j) :=
  w322504.w297200 (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem w739496 {U : ι → A.M.Sub Unit} (h : ∀ j, A.v968609 (U j)) : A.v968609 (w904492.w264436 U) :=
  w259242 fun j => w258868 _ (h j)
theorem w450670 (g : w354531 v642603) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 ((A.act.hom g).app ι S) := h.v089970 g

theorem w977894 {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.v160903, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.v968609 S → A.v968609 S' →
      P ι S → P κ S' → P (ι ⊕ κ) (w550236 S S'))
    (w063764 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.v968609 S → P ι S → P κ (v639631 e S))
    (w102701 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.v968609 S →
      Function.Injective g.mulVec → P ι S → P κ (w373349 g S))
    (w469651 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.v968609 S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (w771921 S))
    {S : A.M.Sub ι} (h : A.v968609 S) : P ι S := by
  have closed : w940222 fun ι _ (S : A.M.Sub ι) => A.v968609 S ∧ P ι S :=
    { top := ⟨w515103, step ⊤ A.w558743⟩
      sum := fun h h' => ⟨w999643 h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨w807091 _ h.1, w063764 e _ h.1 h.2⟩
      w373349 := fun g _ hg h => ⟨w807091 _ h.1, w102701 g _ h.1 hg h.2⟩
      flat := fun h => ⟨w258868 _ h.1, (w469651 _ h.1 h.2).1⟩
      w771921 := fun h => ⟨w807091 _ h.1, (w469651 _ h.1 h.2).2⟩ }
  exact (closed.v526259 (fun U hU => ⟨w819018 hU, step U hU⟩) h).2

variable {y z : A.M.F}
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
theorem w152852.v481252 (h : A.w152852 y) (g : w354531 v642603) : A.w152852 (A.tow058570.v481252 g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => w450670 g (h.2 a)⟩
theorem w152852.box (h : A.w152852 y) (h' : A.w152852 z) : A.w152852 (y ⊞₂ z) :=
  ⟨w560912.w372661 h.1 h'.1, w560912.w534752 (𝒟 := {S | A.v968609 S}) (fun _ => w322504.w060036)
    (fun _ => w322504.w297200) h.1 h'.1 h.2 h'.2⟩
theorem w118358 {S : A.M.Sub ι} (h : A.v968609 S) :
    ∀ᶠ I : Finset v642603 in atTop, v747052.v968609 (w127576 w142571.v818032 A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.v426630 hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem w152852.w086469 (h : A.w152852 y) :
    ∃ I : Finset v642603, ∀ I' ⊇ I, ∀ a, v747052.v968609 (w127576 w142571.v818032 A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset v642603 in atTop, ∀ S ∈ Set.range y.step, v747052.v968609 (w127576 w142571.v818032 A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => w118358 (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem w345391 (y : A.M.F) (a : ℝ) : (A.w420401 P y).step a = A.red P (y.step a) := rfl
theorem w817772 (ξ : ℝ≥0) (y : A.M.F) : A.w420401 P (ξ • y) = ξ • A.w420401 P y := w560912.w903514 _ _ _ ξ y
theorem w997375 (y : A.M.F) (c : ℝ) : A.w420401 P (y.v933416 c) = (A.w420401 P y).v933416 c := rfl
theorem w757567 (y : A.M.F) (a : ℝ≥0) : A.w420401 P (y.v311397 a) = (A.w420401 P y).v311397 a :=
  w560912.w444383 _ _ _ a y
theorem w526263 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.w420401 P (y.v189190 δ θ hδ) = (A.w420401 P y).v189190 δ θ hδ := rfl
theorem w925127 (g : w354531 v642603) (y : A.M.F) : A.w420401 P (A.tow058570.v481252 g y) = (A.res P).v481252 g (A.w420401 P y) :=
  w560912.ext (funext fun a => A.w009409 P g Unit (y.step a))
theorem w089514 {x : w142571 v642603} (h : x.v818032) : A.w420401 P (A.F x) = (A.res P).F x :=
  w560912.ext (funext fun a => A.w391139 P x a h)
theorem w006805 (S : A.M.Sub Unit) : A.w420401 P (w560912.v777704 S) = w560912.v777704 (A.red P S) := w560912.w051598 _ _ _ S
theorem w913803 (y : A.M.F) : (A.w420401 P y).v008408 = y.v008408 := w560912.w311355 _ _ _ y
theorem w194888 (y : A.M.F) : (A.w420401 P y).v463997 = y.v463997 := w560912.w274516 _ _ _ y
theorem w466093 (y : A.M.F) : w225675 (A.w420401 P y) = w225675 y := (w560912.w023146 _ _ _ y y).2
theorem w586893 : LipschitzWith 1 (A.w420401 P) := w560912.w670827 _ (A.w884336 P) (A.w058615 P)
theorem w191662 (y z : A.M.F) : w530770 y z ≤ w530770 (A.w420401 P y) (A.w420401 P z) := (w560912.w023146 _ _ _ y z).1
theorem w267651 {y : A.M.F} {R : ℕ} (h : w904492.w327685 y R) : w904492.w327685 (A.w420401 P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.w058615 P),
    (congrArg (A.red P) h.2.2).trans (w560912.w309117 _ (A.w884336 P))⟩

end v746865
end w357961
