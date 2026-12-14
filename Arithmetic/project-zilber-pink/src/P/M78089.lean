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
theorem w819018 {U : A.M.Sub Unit} (h : U ∈ A.v160903) : A.v968609 U := .gen h
theorem w870049 : A.v968609 (⊥ : A.M.Sub ι) := .bot ι
theorem w515103 : A.v968609 (⊤ : A.M.Sub ι) := .top ι
theorem w067405 {S S' : A.M.Sub ι} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (S ⊓ S') := h.inf h'
theorem w842092 {S S' : A.M.Sub ι} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (S ⊔ S') := h.sup h'
theorem w807091 (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 (S.map t : A.M.Sub κ) :=
  h.map t
theorem w258868 (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.v968609 S) :
    A.v968609 (S.v663963 t : A.M.Sub ι) :=
  h.comap t
theorem w943417 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 (v569334 t S) :=
  h.inf (.comap _ (.bot _))
theorem w999643 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.v968609 S) (h' : A.v968609 S') :
    A.v968609 (w550236 S S') :=
  h.w530411 h'
theorem w929122 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.v968609 (S j)) :
    A.v968609 (v747052.Sub.v361912 S : A.M.Sub (ι × J)) := .v361912 h
theorem w259242 {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.v968609 (S j)) :
    A.v968609 (⨅ j, S j) := by
  have := Fintype.ofFinite J; exact Finset.inf_univ_eq_iInf S ▸ .v592613 _ fun j _ => h j
theorem w739496 {U : ι → A.M.Sub Unit} (h : ∀ j, A.v968609 (U j)) : A.v968609 (w904492.w264436 U) :=
  w259242 fun j => (h j).comap _
theorem w450670 (g : w354531 v642603) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 ((A.act.hom g).app ι S) :=
  h.v089970 g
theorem w977894 {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.v160903, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
      A.v968609 S → A.v968609 S' →
      P ι S → P κ S' → P (ι ⊕ κ) (w550236 S S'))
    (w063764 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      A.v968609 S → P ι S → P κ (v639631 e S))
    (w102701 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.v968609 S →
      Function.Injective g.mulVec → P ι S → P κ (w373349 g S))
    (w469651 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.v968609 S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (w771921 S))
    {S : A.M.Sub ι} (h : A.v968609 S) : P ι S := by
  have hQ : w940222 fun ι [Fintype ι] S => A.v968609 S ∧ P ι S :=
    ⟨⟨w515103, step _ A.tow058570.w558743⟩,
      fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a.w530411 b, hsum _ _ a b p q⟩,
      fun e _ ⟨a, p⟩ => ⟨a.map _, w063764 e _ a p⟩, fun g _ hg ⟨a, p⟩ => ⟨a.map _, w102701 g _ a hg p⟩,
      fun ⟨a, p⟩ => ⟨a.comap _, (w469651 _ a p).1⟩, fun ⟨a, p⟩ => ⟨a.map _, (w469651 _ a p).2⟩⟩
  exact (hQ.v526259 (fun U hU => ⟨.gen hU, step U hU⟩) h).2
variable {y z : A.M.F}
theorem w152852.v850030 {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.v968609 S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.w152852 y :=
      ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 fun a => by
  rcases h a with e | e | e <;> simp [e]),
  fun a => by rcases h a with e | e | e <;> simp_all [w515103, w870049]⟩
theorem w152852.w432564 (hz : A.w152852 z)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.w152852 y := w152852.v850030 hz.1 (Set.forall_mem_range.2 hz.2) h
theorem w152852.v665726 : A.w152852 0 := w152852.v850030 Set.finite_empty (by simp) fun a => by
  rw [w560912.w767154]; split_ifs <;> simp
theorem w152852.v777704 {S : A.M.Sub Unit} (h : A.v968609 S) : A.w152852 (w560912.v777704 S) :=
  w152852.v850030 (Set.finite_singleton S) (by simpa) fun a => by
  rw [w560912.w340612]; aesop
theorem w152852.smul (h : A.w152852 y) (ξ : ℝ≥0) : A.w152852 (ξ • y) := h.w432564 fun a => by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [w903466.v720974, w560912.w767154]; split_ifs <;> simp
  · exact .inr (.inr ⟨_, (w560912.w927538 hξ y a).symm⟩)
theorem w152852.v933416 (h : A.w152852 y) (c : ℝ) : A.w152852 (y.v933416 c) :=
  h.w432564 fun a => .inr (.inr ⟨_, rfl⟩)
theorem w152852.v311397 (h : A.w152852 y) (a : ℝ≥0) : A.w152852 (y.v311397 a) := h.w432564 fun a => by
  rw [w560912.w664324]; aesop
theorem w152852.v189190 (h : A.w152852 y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.w152852 (y.v189190 δ θ hδ) :=
  h.w432564 fun a => .inr (.inr ⟨_, rfl⟩)
theorem w152852.v481252 (h : A.w152852 y) (g : w354531 v642603) : A.w152852 (A.tow058570.v481252 g y) :=
  ⟨(h.1.image _).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => (h.2 a).v089970 g⟩
theorem w152852.box (h : A.w152852 y) (h' : A.w152852 z) : A.w152852 (y ⊞₂ z) := ⟨w560912.w372661 h.1 h'.1,
  w560912.w534752 (fun _ => w322504.w060036) (fun _ => w322504.w297200) h.1 h'.1 h.2 h'.2⟩
theorem w118358 {S : A.M.Sub ι} (h : A.v968609 S) :
    ∀ᶠ I : Finset v642603 in atTop, v747052.v968609 (w127576 w142571.v818032 A.F I) ι S := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact eventually_atTop.2 ⟨I, fun J w513829 => .gen ⟨x, a, ⟨I, on⟩, on.v426630 w513829, e⟩⟩
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ a b => exact (a.and b).mono fun _ c => c.1.inf c.2
  | sup _ _ a b => exact (a.and b).mono fun _ c => c.1.sup c.2
  | map t _ a => exact a.mono fun _ c => c.map t
  | comap t _ a => exact a.mono fun _ c => c.comap t
theorem w152852.w086469 (h : A.w152852 y) :
    ∃ I : Finset v642603, ∀ I' ⊇ I, ∀ a, v747052.v968609 (w127576 w142571.v818032 A.F I') Unit (y.step a) := by
  have key : ∀ U ∈ Set.range y.step, ∀ᶠ I in atTop, v747052.v968609 (w127576 w142571.v818032 A.F I) Unit U := by
    rintro _ ⟨a, rfl⟩; exact w118358 (h.2 a)
  obtain ⟨I, hI⟩ := eventually_atTop.1 (h.1.eventually_all.2 key)
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
theorem w345391 (y : A.M.F) (a : ℝ) : (A.w420401 P y).step a = A.red P (y.step a) := rfl
theorem w817772 (ξ : ℝ≥0) (y : A.M.F) : A.w420401 P (ξ • y) = ξ • A.w420401 P y :=
  w560912.w903514 _ _ _ ξ y
theorem w997375 (y : A.M.F) (c : ℝ) : A.w420401 P (y.v933416 c) = (A.w420401 P y).v933416 c := rfl
theorem w757567 (y : A.M.F) (a : ℝ≥0) : A.w420401 P (y.v311397 a) = (A.w420401 P y).v311397 a :=
  w560912.w444383 _ _ _ a y
theorem w526263 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.w420401 P (y.v189190 δ θ hδ) = (A.w420401 P y).v189190 δ θ hδ := rfl
theorem w925127 (g : w354531 v642603) (y : A.M.F) :
    A.w420401 P (A.tow058570.v481252 g y) = (A.res P).v481252 g (A.w420401 P y) :=
  w560912.ext (funext fun a => A.w009409 P g Unit _)
theorem w089514 {x : w142571 v642603} (h : x.v818032) : A.w420401 P (A.F x) = (A.res P).F x := A.w576876 P h
theorem w006805 (S : A.M.Sub Unit) : A.w420401 P (w560912.v777704 S) = w560912.v777704 (A.red P S) :=
  w560912.w051598 _ _ _ S
theorem w913803 (y : A.M.F) : (A.w420401 P y).v008408 = y.v008408 := w560912.w311355 _ _ _ y
theorem w194888 (y : A.M.F) : (A.w420401 P y).v463997 = y.v463997 := w560912.w274516 _ _ _ y
theorem w466093 (y : A.M.F) : w225675 (A.w420401 P y) = w225675 y := (w560912.w023146 _ _ _ y y).2
theorem w586893 : LipschitzWith 1 (A.w420401 P) := w560912.w670827 _ (A.w884336 P) (A.w058615 P)
theorem w191662 (y z : A.M.F) : w530770 y z ≤ w530770 (A.w420401 P y) (A.w420401 P z) :=
  (w560912.w023146 _ _ _ y z).1
theorem w267651 {y : A.M.F} {R : ℕ} (h : w904492.w327685 y R) : w904492.w327685 (A.w420401 P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.w058615 P),
  (congrArg (A.red P) h.2.2).trans (w560912.w309117 _ (A.w884336 P))⟩
end v746865
end w357961
