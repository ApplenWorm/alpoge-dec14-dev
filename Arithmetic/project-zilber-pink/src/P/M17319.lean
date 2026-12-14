module

public import P.M21864
public import P.M59107
import P.M79861
import P.M07586
import P.M60539

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : w322504.{0} (w646443 p)} {κ : ℝ}

namespace w207321
omit [DecidableEq B] in
private theorem w579957 (P : w478944) : MeasurableSet (P.w178482 : Set (v080436 B)) := by
  unfold w478944.w178482 w340883; measurability

omit [DecidableEq B] in
private theorem w844054 (P : w478944) : MeasurableSet (P.w682062 : Set (v080436 B)) := by
  unfold w478944.w682062 w478944.w207015 w340883; measurability

variable (X : w207321 p Ω j κ)
theorem w789414 : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.v945542 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.w911999 S ↔ ∀ E, MeasurableSet E → Sub.v945542 (X.e E) S ≤ S :=
  (w074632 X.C).choose_spec
theorem w598573 (P : w478944) : X.v436134 P ≤ X.M P :=
  X.C.w872841 ((w579957 P).diff (w844054 P)) (w579957 P) Set.diff_subset.eventuallyLE
abbrev w427199 (P : w478944) : w322504.{0} (w646443 p) := Ω.w023390 (X.v436134 P) (X.M P) (X.w598573 P)
abbrev v159054 (P : w478944) (S : Ω.Sub Unit) : (X.w427199 P).Sub Unit := w991543 (X.w598573 P) Unit S
def v616128 (P : w478944) (D : ℕ) (ω : v080436 B) (β : B) : ℤ :=
  ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem w460749 {E F : Set (v080436 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.w872841 hE hF h.eventuallyLE

private theorem w523802 {E F : Set (v080436 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).v945542 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.w789414.2.2.2.1 F hF, ← Sub.w135733, ← X.w789414.2.1 E F hE hF,
    X.w789414.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.tov747052.w775052) (E : Set (v080436 B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).v945542 f ≤ X.C.cell E

variable {X} in
private theorem Stab.v003453 {f : Ω.tov747052.w775052} {E F : Set (v080436 B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∩ F) :=
  ⟨hE.1.inter hF.1, by
    rw [X.C.w391559 _ _ hE.1 hF.1]
    exact le_inf (((Sub.w702029 f).monotone_l inf_le_left).trans hE.2)
      (((Sub.w702029 f).monotone_l inf_le_right).trans hF.2)⟩

variable {X} in
private theorem Stab.v005054 {f : Ω.tov747052.w775052} {E F : Set (v080436 B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∪ F) :=
  ⟨hE.1.union hF.1, by
    rw [X.C.w816944 _ _ hE.1 hF.1, (Sub.w702029 f).l_sup]; exact sup_le_sup hE.2 hF.2⟩

private theorem w085141 {f : Ω.tov747052.w775052} {E : B → Set (v080436 B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.w600719]⟩
  | insert b s _ ih => rw [Finset.set_biInter_insert]; exact (hE b).v003453 ih

private theorem w471452 {f : Ω.tov747052.w775052} {E : B → Set (v080436 B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.w476128, (Sub.w702029 f).l_bot]⟩
  | insert b s _ ih => rw [Finset.set_biUnion_insert]; exact (hE b).v005054 ih

private theorem w055163 {f : Ω.tov747052.w775052} {E : Set (v080436 B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E :=
  ⟨hE, by
    rw [← X.w789414.2.2.2.1 E hE, ← Sub.w135733, h.eq]; exact w904066.w571547 _ _⟩

private theorem w532159 (P : w478944) {f : Ω.tov747052.w775052}
    (w573381 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (w340883 ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).v945542 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ w743428 (X.v436134 P) (X.M P) := by
  have v : ∀ β (a : ℝ), X.Stab f {ω | a ≤ w340883 ω β} := fun β a =>
    X.w055163 (by unfold w340883; measurability)
      (w573381 {x | a ≤ x β} (measurableSet_le measurable_const (measurable_pi_apply β)))
  have x : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (by fun_prop), hx β a⟩
  have hM : X.Stab f P.w178482 := by
    convert X.w085141 (fun β => (v β P.A).v003453 (x β 0)) Finset.univ using 1
    ext; simp [w478944.w178482]
  have hK : X.Stab f (P.w178482 \ P.w682062) := by
    convert hM.v003453 (X.w471452 (fun β => (v β (P.A + P.Δ)).v005054 (x β P.R)) Finset.univ)
      using 1
    ext ω; simp only [w478944.w178482, w478944.w682062, w478944.w207015, Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, Set.mem_union, Finset.mem_univ, exists_const]; grind
  exact show _ ∧ _ from ⟨hM.2, hK.2⟩

private theorem w976230 (P : w478944) {E : Set (v080436 B)} (hE : MeasurableSet E) :
    X.e E ∈ w743428 (X.v436134 P) (X.M P) :=
  show _ ∧ _ from ⟨(X.w789414.2.2.2.2 _).1 (X.C.w840473 (w579957 P)) E hE,
    (X.w789414.2.2.2.2 _).1 (X.C.w840473 ((w579957 P).diff (w844054 P))) E hE⟩

private theorem w910426 (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.w682062 ⊆ F) : X.v159054 P (X.C.cell E) ≤ X.v159054 P (X.C.cell F) := by
  refine (w769042.w448424 _).2 ?_
  rw [w207321.M, w207321.v436134, ← X.C.w391559 _ _ hE (w579957 P), ← X.C.w391559 _ _ hF (w579957 P),
    ← X.C.w816944 _ _ (hF.inter (w579957 P)) ((w579957 P).diff (w844054 P))]
  refine X.w460749 (hE.inter (w579957 P)) ((hF.inter (w579957 P)).union ((w579957 P).diff (w844054 P)))
    fun ω ⟨e, m⟩ => ?_
  by_cases g : ω ∈ P.w682062
  exacts [.inl ⟨h ⟨e, g⟩, m⟩, .inr ⟨m, g⟩]

private def w368920 (P : w478944) (E : Set (v080436 B)) : (X.w427199 P).tov747052.w775052 :=
  w769042.v089970 (X.w598573 P) (X.e E)

private theorem w430844 (P : w478944) {E : Set (v080436 B)} (hE : MeasurableSet E) :
    Sub.v945542 (X.w368920 P E) ⊤ = X.v159054 P (X.C.cell E) := by
  rw [w368920, ← w769042.w746122 (X.w598573 P), w769042.w949909 (X.w976230 P hE) le_rfl,
    show (X.M P).v945542 (X.e E) = _ from X.w523802 hE (w579957 P)]
  exact le_antisymm (X.w910426 P (hE.inter (w579957 P)) hE fun _ h => h.1.1)
    (X.w910426 P hE (hE.inter (w579957 P)) fun _ h => ⟨h.1, fun β => ⟨(h.2.1 β).1, (h.2.2 β).1⟩⟩)

private theorem w709516 (P : w478944) {E : Set (v080436 B)} (hE : MeasurableSet E)
    (h : E ∩ P.w682062 ⊆ ∅) : X.w368920 P E = 0 :=
  w904066.w924329.1 <| by
    rw [X.w430844 P hE]
    exact le_bot_iff.1 ((X.w910426 P hE .empty h).trans_eq
      (by rw [X.C.w476128]; exact w441530 _ _))

private theorem w795903 (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) : X.w368920 P (E ∩ F) = X.w368920 P E * X.w368920 P F := by
  rw [w368920, w368920, w368920, X.w789414.2.1 E F hE hF, w769042.w963817 (X.w976230 P hE) (X.w976230 P hF)]

private theorem w118433 (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : Disjoint E F) : X.w368920 P (E ∪ F) = X.w368920 P E + X.w368920 P F := by
  rw [w368920, w368920, w368920, X.w789414.2.2.1 E F hE hF h, w769042.w228837 (X.w976230 P hE) (X.w976230 P hF)]

private theorem w793326 (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.w682062 = F ∩ P.w682062) : X.w368920 P E = X.w368920 P F := by
  have k : ∀ G, MeasurableSet G → X.w368920 P G = X.w368920 P (G ∩ P.w682062) := fun G hG => by
    rw [← add_zero (X.w368920 P (G ∩ P.w682062)), ← X.w709516 P (hG.diff (w844054 P)) fun _ h => h.1.2 h.2,
      ← X.w118433 P (hG.inter (w844054 P)) (hG.diff (w844054 P))
        (Set.disjoint_left.2 fun _ a b => b.2 a.2), Set.inter_union_diff]
  rw [k E hE, k F hF, h]

variable (p) in
private def v892529 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) : Set (v080436 B) :=
  {ω | ∃ h ∈ H, ∀ β, v616128 (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem w608266 (D : ℕ) : Measurable fun (ω : v080436 B) (β : B) => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
  measurable_pi_iff.2 fun _ => Measurable.floor (by fun_prop)

omit [DecidableEq B] [Fact p.Prime] in
private theorem w613863 (D : ℕ) (k : B → ℤ) : MeasurableSet (w441847 (p := p) D k) :=
  w608266 (p := p) D (MeasurableSet.of_discrete (s := {k' : B → ℤ | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem w573242 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet (v892529 p P D H) :=
  w608266 (p := p) D (MeasurableSet.of_discrete
    (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - k β = h β}))

variable (p) in
private def w499190 (P : w478944) (D : ℕ) (h : B → ℕ) : B → ℤ :=
  fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w964745 (P : w478944) (D : ℕ) (h : B → ℕ) :
    v892529 p P D {h} = w441847 (p := p) D (w499190 p P D h) := by
  ext; simp only [v892529, w441847, w499190, v616128, Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq]
  exact forall_congr' fun _ => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w753138 (P : w478944) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (v892529 p P D H) (v892529 p P D H') :=
  Set.disjoint_left.2 fun _ ⟨a, ha, w986238⟩ ⟨b, hb, w779527⟩ => Set.disjoint_left.1 h ha
    ((funext fun β => Nat.cast_injective ((w986238 β).symm.trans (w779527 β)) : a = b) ▸ hb)

variable (p B) in
private def box (P : w478944) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem w516580 (P : w478944) (D : ℕ) {ω : v080436 B} (hω : ω ∈ P.w682062) :
    ω ∈ v892529 p P D (box B p P D) := by
  have b : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have := hω.1 β; have := hω.2 β; unfold w340883 at *
    exact ⟨Int.floor_mono (by gcongr; linarith), Int.floor_mono (by gcongr; linarith)⟩
  refine ⟨fun β => (v616128 (p := p) P D ω β).toNat,
    Fintype.mem_piFinset.2 fun β => Finset.mem_range.2 ?_, fun β => ?_⟩ <;>
    have := b β <;> (try dsimp only) <;> unfold v616128 <;> omega

omit [Fact p.Prime] in
private theorem w004180 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) :
    v892529 p P D (H ∩ box B p P D) ∩ P.w682062 = v892529 p P D H ∩ P.w682062 := by
  ext ω
  refine ⟨fun ⟨⟨h, hh, e⟩, r⟩ => ⟨⟨h, hh.1, e⟩, r⟩, fun ⟨⟨h, hh, e⟩, r⟩ => ⟨?_, r⟩⟩
  obtain ⟨h', hb, e'⟩ := w516580 P D r
  exact ⟨h, ⟨hh, (funext fun β => Nat.cast_injective ((e β).symm.trans (e' β)) : h = h') ▸ hb⟩, e⟩

private theorem w966477 (P : w478944) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.w368920 P (v892529 p P D {h}) = X.w368920 P (v892529 p P D s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (X.w709516 P (w573242 P D _) fun _ ⟨⟨_, h, _⟩, _⟩ => by simp at h).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← X.w118433 P (w573242 P D _)
      (w573242 P D _) (w753138 P D (Set.disjoint_singleton_left.2 ha))]
    congr 1; ext; simp [v892529, or_and_right, exists_or]

private theorem w510941 (P : w478944) (D : ℕ) (h : B → ℕ) (ne : X.w368920 P (v892529 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hb
  refine ne (X.w709516 P (w573242 P D _) ?_)
  rw [← w004180, Set.singleton_inter_eq_empty.2 hb]
  exact fun _ ⟨⟨_, h, _⟩, _⟩ => h

private def w497879 (P : w478944) (D : ℕ) : (B → ℕ) →₀ (X.w427199 P).tov747052.w775052 :=
  Finsupp.onFinset (box B p P D) (fun h => X.w368920 P (v892529 p P D {h})) (X.w510941 P D)

private theorem w927627 (P : w478944) (D : ℕ) : (X.w497879 P D).sum (fun _ f => f) = 1 := by
  rw [w497879, Finsupp.onFinset_sum _ fun _ => rfl, X.w966477,
    X.w793326 P (w573242 P D _) .univ (by
      ext ω; exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨w516580 P D h.2, h.2⟩⟩),
    w368920, X.w789414.1, w769042.v834731]

private def w454723 (P : w478944) (D : ℕ) : w420888 (X.w427199 P) (B → ℕ) where
  π := X.w497879 P D
  idem h := (X.w795903 P (w573242 P D _) (w573242 P D _)).symm.trans
    (by rw [Set.inter_self]; rfl)
  w775305 h h' ne := (X.w795903 P (w573242 P D _) (w573242 P D _)).symm.trans (by
    rw [(w753138 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.w709516 P .empty Set.inter_subset_left)
  total := X.w927627 P D

private theorem w201475 (P : w478944) (D : ℕ) (h : B → ℕ) :
    (X.w454723 P D).π h = w769042.v089970 (X.w598573 P) (X.e (w441847 (p := p) D (w499190 p P D h))) :=
  congrArg (w769042.v089970 (X.w598573 P) ∘ X.e) (w964745 P D h)

private theorem w470109 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) :
    (X.w454723 P D).v121055 H = X.v159054 P (X.C.cell (v892529 p P D H)) := by
  classical
  have e : (X.w454723 P D).v780494 H = ∑ h ∈ box B p P D, if h ∈ H then X.w368920 P (v892529 p P D {h}) else 0 :=
    Finsupp.onFinset_sum (X.w510941 P D) fun _ => ite_self _
  rw [w420888.v121055, e, ← Finset.sum_filter, X.w966477,
    X.w793326 P (w573242 P D _) (w573242 P D H) (by
      rw [← w004180 P D H]; congr 2; ext; simp [and_comm]),
    X.w430844 P (w573242 P D H)]

private theorem w059339 (P : w478944) {D : ℕ} {F : w846893.w300491 p B (w646443 p) → Ω.tov747052.w775052}
    (hF : X.w264495 D F) (keep : ∀ ξ, F ξ ∈ w743428 (X.v436134 P) (X.M P)) :
    ∃ co : w846893.v174850 (w088082 j) →₀ (X.w427199 P).tov747052.w775052,
      (∀ ξ, w769042.v089970 (X.w598573 P) (F ξ) = w165243 co ξ) ∧
      ∀ I h h', (X.w454723 P D).π h' * co I * (X.w454723 P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + w846893.w731930 p I β := by
  refine w769042.w913582 (X.w454723 P D) _ _ fun h h' => ?_
  obtain ⟨co, hw, w573381⟩ := hF (w499190 p P D h) (w499190 p P D h')
  have w222759 := fun k => X.w976230 P (w613863 (p := p) D k)
  have m : ∀ I, co I ∈ w743428 (X.v436134 P) (X.M P) := w769042.v616541 co
    (w743428 _ _).toSubmodule fun ξ => by
      rw [← w573381, Subalgebra.mem_toSubmodule]; exact mul_mem (mul_mem (w222759 _) (keep ξ)) (w222759 _)
  refine ⟨co.mapRange (w769042.v089970 (X.w598573 P)) w769042.w237600,
    fun I hI β => ?_, fun ξ => ?_⟩
  · have := hw I (Finsupp.support_mapRange hI) β; simp only [w499190] at this
    zify; linear_combination (-1 : ℤ) * this
  · rw [X.w201475, X.w201475, ← w769042.w963817 (w222759 _) (keep ξ),
      ← w769042.w963817 (mul_mem (w222759 _) (keep ξ)) (w222759 _), w573381, w769042.w019446 _ _ m]

private theorem w505976 {D c : ℕ} {f : Ω.tov747052.w775052} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).v945542 f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) :
    X.e (w441847 (p := p) D k') * f * X.e (w441847 (p := p) D k) = 0 := by
  have w646542 : ∀ a : ℝ, MeasurableSet {ω : v080436 B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (by fun_prop)
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  refine w904066.w924329.1 (le_bot_iff.1 ?_)
  rw [Sub.w135733, Sub.w135733, X.w789414.2.2.2.1 _ (w613863 D k)]
  refine ((Sub.w702029 _).monotone_l (((Sub.w702029 f).monotone_l
    (X.w460749 (w613863 D k) (w646542 (k β / (p : ℝ) ^ D)) fun ω hω => ?_)).trans
      (hf _))).trans ?_
  · rw [Set.mem_setOf_eq, div_le_iff₀ q, ← hω β]; exact Int.floor_le _
  rw [X.w523802 (w613863 D k') (w646542 _), ← X.C.w476128]
  refine X.w460749 ((w613863 D k').inter (w646542 _)) .empty fun ω ⟨e, l⟩ => ?_
  rw [Set.mem_setOf_eq, ← sub_div, div_le_iff₀ q] at l
  have := Int.le_floor.2 (show ((k β - c : ℤ) : ℝ) ≤ (ω β).1 * (p : ℝ) ^ D by push_cast; exact l)
  rw [e β] at this; omega
end w207321

namespace w592318
variable {X : w207321 p Ω j κ} {D c : ℕ} (u : w592318 X D c) (P : w478944)
private theorem w213857 (ξ : w846893.w300491 p B (w646443 p)) :
    (u.U ξ).1 ∈ w743428 (X.v436134 P) (X.M P) :=
  X.w532159 P (u.w214993 ξ) fun β a => (u.w308294 ξ β a).le

private theorem v400669 (ξ : w846893.w300491 p B (w646443 p)) :
    (u.U ξ)⁻¹.1 ∈ w743428 (X.v436134 P) (X.M P) :=
  X.w532159 P (fun F hF => (u.w214993 ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.w308294 ξ β a]
    rw [← Sub.w135733, Units.inv_mul, Sub.w830938]

private def w386232 (ξ : w846893.w300491 p B (w646443 p)) : (X.w427199 P).tov747052.w775052ˣ :=
  w769042.w190600 (u.U ξ) (u.w213857 P ξ) (u.v400669 P ξ)

private theorem w083833 (ξ ε : w846893.w300491 p B (w646443 p)) (h h' : B → ℕ) (β : B)
    (hh : h β + (c + 1) < h' β) :
    (X.w454723 P D).π h' * ((u.w386232 P ε)⁻¹ * (u.w386232 P ξ)⁻¹ * u.w386232 P (ξ + ε)).1 * (X.w454723 P D).π h = 0 := by
  have w : ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 ∈ w743428 (X.v436134 P) (X.M P) := by
    simpa only [Units.val_mul] using mul_mem (mul_mem (u.v400669 P ε) (u.v400669 P ξ)) (u.w213857 P _)
  have : ((u.w386232 P ε)⁻¹ * (u.w386232 P ξ)⁻¹ * u.w386232 P (ξ + ε)).1 =
      w769042.v089970 (X.w598573 P) ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 := by
    simp only [Units.val_mul]
    rw [w769042.w963817 (mul_mem (u.v400669 P ε) (u.v400669 P ξ)) (u.w213857 P _),
      w769042.w963817 (u.v400669 P ε) (u.v400669 P ξ)]; rfl
  rw [X.w201475, X.w201475, this, ← w769042.w963817 (X.w976230 P (w207321.w613863 D _)) w,
    ← w769042.w963817 (mul_mem (X.w976230 P (w207321.w613863 D _)) w)
      (X.w976230 P (w207321.w613863 D _)),
    X.w505976 (u.w692588 ξ ε β) (by simp only [w207321.w499190]; omega), w769042.w237600]
end w592318

theorem w180387 {X : w207321 p Ω j κ} {D c : ℕ} (u : w592318 X D c) (P : w478944) :
    ∃ w : v501792 (X.w427199 P) j (c + 1),
      (∀ H : Set (B → ℕ),
        w.G.v121055 H = X.v159054 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.v159054 P S).v945542 (w.U ξ).1 = X.v159054 P (S.v945542 (u.U ξ).1) := by
  obtain ⟨co, w734129, hh⟩ := X.w059339 P u.poly (u.w213857 P)
  obtain ⟨w803227, w890298, hh'⟩ := X.w059339 P u.w608375 (u.v400669 P)
  exact ⟨⟨X.w454723 P D, u.w386232 P, Units.ext ((congrArg (fun v : Ω.tov747052.w775052ˣ =>
      w769042.v089970 (X.w598573 P) v.1) u.zero).trans w769042.v834731), co, w803227, w734129, w890298,
    fun I h h' ne => ne.elim (hh I h h') (hh' I h h'), u.w083833 P⟩,
    X.w470109 P D, fun ξ S hS => w769042.w949909 (u.w213857 P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w577492 (P : w478944) (D : ℕ) {ω : v080436 B} {β : B} {h : ℕ}
    (e : w207321.v616128 (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) e; push_cast [w207321.v616128] at this
  have := Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.floor_le ((ω β).1 * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)
  rw [abs_lt, w478944.y, sub_mul]; constructor <;> linarith

omit [Fintype B] [DecidableEq B] in
private theorem w098465 (D : ℕ) (d : B → ℕ) (β : B) :
    w726233 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold w726233; rw [pow_add]; field_simp

omit [Fintype B] [DecidableEq B] in
private theorem w556178 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) : (h : ℝ) ≤ w726233 p j D d β * (p : ℝ) ^ D + c :=
  le_of_mul_le_mul_right (by rw [add_mul, w098465]; exact_mod_cast l)
    (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)

omit [Fintype B] [DecidableEq B] in
private theorem w698960 (P : w478944) {D s : ℕ} (hs : s ≤ p ^ D) {ω : v080436 B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : w207321.v616128 (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - w726233 p j D d β| ≤ 2 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  have w087246 : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ p1
  have w630743 : (1 : ℝ) ≤ (p : ℝ) ^ j β := one_le_pow₀ p1
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have w079641 : (d β : ℝ) ≤ h * (p : ℝ) ^ j β + s := by exact_mod_cast l.2
  have a := abs_lt.1 (w577492 P D e)
  have w747348 : (h : ℝ) ≤ w726233 p j D d β * (p : ℝ) ^ D := by
    simpa using w556178 (c := 0) D (by simpa using l.1)
  have w583709 : w726233 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := le_of_mul_le_mul_right
    (by rw [w098465, add_mul]; nlinarith) (by linarith)
  rw [abs_le]; constructor <;> nlinarith

namespace w277862
variable {M : w322504.{0} (w646443 p)} {c s : ℕ} {w : v501792 M j c} {η : ℝ} (g : w277862 w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S T h => by
  rw [← inf_eq_left.2 h, g.lift_inf]; exact inf_le_right

omit [Fintype B] in
private theorem v693254 : g.lift ⊥ = ⊥ :=
  w694147.w974805 ((g.w459166 ⊥).trans (by rw [w629957, mul_zero]))
end w277862

private theorem w207321.w182166 (X : w207321 p Ω j κ) (P : w478944) : X.v159054 P ⊤ = ⊤ :=
  top_unique ((w769042.w746122 _).symm.trans_le ((w991543 _ Unit).mono le_top))

private theorem w207321.w371369 (X : w207321 p Ω j κ) (P : w478944) (S : Ω.Sub Unit) : w553964 (X.v159054 P S) ≤ 1 := by
  have t : w553964 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.w600719, ← w230914, X.C.w950659 _ .univ, X.law, w733344]; simp
  refine (w769042.w785871 _ S).trans_le ?_
  linarith [w367611.monotone (le_top : S ⊓ X.M P ≤ ⊤),
    w367611.monotone (bot_le : ⊥ ≤ S ⊓ X.v436134 P), w629957 (M := Ω) (ι := Unit)]

private theorem w099216 (T : Finset B) (ω : v080436 B) : v957874 (w344779 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [v957874, w344779, apply_ite, ite_mul, Finset.sum_ite_mem]

section Mod
variable {X : w207321 p Ω j κ} {P : w478944} {D c s : ℕ} {η : ℝ} {w : v501792 (X.w427199 P) j (c + 1)}
  (g : w277862 w s η) (hw : ∀ H : Set (B → ℕ),
    w.G.v121055 H = X.v159054 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem w073283 (d : B → ℕ) :
    MeasurableSet (P.w682062 ∩ {ω : v080436 B | ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2}) :=
  (w207321.w844054 P).inter (by unfold w478944.y; measurability)

include hw
private theorem w752397 {H : Set (B → ℕ)} {F : Set (v080436 B)} (hF : MeasurableSet F)
    (h : w207321.v892529 p P D H ∩ P.w682062 ⊆ F) : w.G.v121055 H ≤ X.v159054 P (X.C.cell F) :=
  (hw H).trans_le (X.w910426 P (w207321.w573242 P D H) hF h)

private theorem w389415 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.v121055 {d} ≤
      g.lift (X.v159054 P (X.C.cell (P.w682062 ∩ {ω | ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2}))) :=
  (g.w575121 d).trans (g.mono (w752397 hw (w073283 d)
    fun _ ⟨⟨_, l, e⟩, r⟩ => ⟨r, fun β => w698960 P hs (e β) (l β)⟩))

private theorem w905240 (hs : s ≤ p ^ D) (E : Set (v080436 B)) (hE : MeasurableSet E) :
    g.lift (X.v159054 P (X.C.cell E)) ≤
      g.a.G.v121055 {d | ∃ ω ∈ E ∩ P.w682062, ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2} := by
  refine (g.mono ?_).trans
    ((g.w380272 {h | ∃ ω ∈ E ∩ P.w682062, ∀ β, w207321.v616128 (p := p) P D ω β = h β}).trans
      (g.a.G.w020777 fun d ⟨h, ⟨ω, m, e⟩, l⟩ _ =>
        ⟨ω, m, fun β => w698960 P hs (e β) (l β)⟩))
  rw [hw]
  refine X.w910426 P hE (w207321.w573242 P D _) fun ω m => ?_
  obtain ⟨h, -, e⟩ := w207321.w516580 P D m.2
  exact ⟨h, ⟨ω, m, e⟩, e⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    w726233 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra hlt
  have : P.w682062 ∩ {ω : v080436 B | ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2} = ∅ :=
    Set.subset_empty_iff.1 fun ω ⟨r, n⟩ => hlt <| by
      obtain ⟨⟨a1, a2⟩, w747348, w583709⟩ := And.intro (r.1 β) (r.2 β)
      obtain ⟨c1, c2⟩ := abs_le.1 (n β)
      unfold w478944.y w340883 at *; linarith
  refine hd (w904066.w924329.1 (le_bot_iff.1 ?_))
  rw [← g.a.G.w861796, ← w420888.v121055]
  refine (w389415 g hw hs d).trans_eq ?_
  rw [this, X.C.w476128, show X.v159054 P ⊥ = ⊥ from w441530 _ _, g.v693254]

private theorem move (u : w592318 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.v159054 P S).v945542 (w.U ξ).1 = X.v159054 P (S.v945542 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - w726233 p j D d β)) :
    (g.a.G.v121055 {d}).v945542 (w165243 g.a.T (w846893.w664217 p (w646443 p) z)) ≤
      g.lift (X.v159054 P (X.Y z (w344779 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [X.fix _ _ _ _ fun β => by simp [w344779], X.w536150,
      Set.eq_univ_of_forall (s := {ω : v080436 B | a ≤ v957874 (w344779 ∅) 0 ω}) fun ω => by
        simpa [v957874, w344779] using ha, X.C.w600719, X.w182166,
      g.lift_top]
    exact le_top
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have w250711 : MeasurableSet {ω : v080436 B | a + c / (p : ℝ) ^ D ≤ v957874 (w344779 T) 0 ω} :=
    measurableSet_le measurable_const (by unfold v957874; fun_prop)
  have incl : w207321.v892529 p P D {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ∩ P.w682062 ⊆
      P.w178482 ∩ {ω | a + c / (p : ℝ) ^ D ≤ v957874 (w344779 T) 0 ω} := fun ω ⟨⟨h, l, e⟩, r⟩ => by
    refine ⟨fun β => ⟨(r.1 β).1, (r.2 β).1⟩, ?_⟩
    have hb : ∀ β, P.A + P.Δ - 3 - w726233 p j D d β + 2 ≤ (ω β).1 := fun β => by
      have h1 := (abs_lt.1 (w577492 P D (e β))).2
      have h2 := w556178 D (l β)
      unfold w478944.y at h1; push_cast at h2; nlinarith
    have s := Finset.sum_le_sum fun β (_ : β ∈ T) => hb β
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s
    have : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one q).2 (by linarith)
    rw [Set.mem_setOf_eq, w099216]; linarith
  refine (g.move _ d).trans (g.mono (((Sub.w702029 _).monotone_l
    (w752397 hw ((w207321.w579957 P).inter w250711) incl)).trans ?_))
  rw [hU _ _ (X.w460749 ((w207321.w579957 P).inter w250711) (w207321.w579957 P) Set.inter_subset_left)]
  refine (w991543 _ Unit).mono (((Sub.w702029 _).monotone_l ?_).trans
    ((u.pt z T _).trans_eq (by rw [add_sub_cancel_right])))
  rw [X.w536150]; exact X.w460749 ((w207321.w579957 P).inter w250711) w250711 Set.inter_subset_right
end Mod

theorem w363813 (X : w207321 p Ω j κ) {P : w478944} (hP : P.v364617 j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (w592318 X D c) → Nonempty (v974137 X P D) := by
  have w024994 : 0 < P.Δ := pos_of_mul_pos_right (by linarith [hP.w641148]) hP.ε_pos.le
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) :=
    mul_pos (pow_pos hP.ε_pos 2) (mul_pos hP.r_pos (pow_pos w024994 _))
  obtain ⟨s, hs⟩ := w835659 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop (max s (c + 2))] with D hD ⟨u⟩
  have hq : D < p ^ D := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hs' : s ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := w180387 u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift := fun S => g.lift (X.v159054 P S)
    mono := g.mono.comp (w991543 _ Unit).mono
    lift_inf := fun S S' h => by
      rw [show X.v159054 P (S ⊓ S') = X.v159054 P S ⊓ X.v159054 P S' from
        w965844 (X.w598573 P) (by rw [Sub.w972527]; exact h), g.lift_inf]
    w895121 := fun S => congrArg g.lift (w769042.w354963 _ S)
    lift_top := by simp only [X.w182166, g.lift_top]
    w649978 := fun S => (w769042.w785871 _ S).symm.trans_le (g.w649978 _)
    w459166 := fun S => (g.w459166 _).trans (by
      rw [← w769042.w785871 (X.w598573 P) S]; nlinarith [X.w371369 P S])
    top := top g hw hs'
    w389415 := w389415 g hw hs'
    w905240 := w905240 g hw hs'
    move := move g hw u (by omega) hU }⟩

end w357961.w560388.w779380
