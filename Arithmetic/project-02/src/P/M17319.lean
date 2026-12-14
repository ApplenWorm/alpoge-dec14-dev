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

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : w322504.{0} (w646443 p)} {κ : ℝ}

namespace w207321
variable (X : w207321 p Ω j κ)
theorem w789414 : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.v945542 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.w911999 S ↔ ∀ E, MeasurableSet E → Sub.v945542 (X.e E) S ≤ S := (w074632 X.C).choose_spec
theorem w598573 (P : w478944) : X.v436134 P ≤ X.M P :=
  X.C.w872841 (P.w352401.diff P.w041753) P.w352401 Set.sdiff_subset.eventuallyLE
abbrev w427199 (P : w478944) : w322504.{0} (w646443 p) := Ω.w023390 (X.v436134 P) (X.M P) (X.w598573 P)
abbrev v159054 (P : w478944) (S : Ω.Sub Unit) : (X.w427199 P).Sub Unit := w991543 (X.w598573 P) Unit S
def v616128 (P : w478944) (D : ℕ) (ω : v080436 B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem w460749 {E F : Set (v080436 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.w872841 hE hF h.eventuallyLE

private theorem w523802 {E F : Set (v080436 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).v945542 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.w789414.2.2.2.1 F hF, ← Sub.w135733, ← X.w789414.2.1 E F hE hF, X.w789414.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.tov747052.w775052) (E : Set (v080436 B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).v945542 f ≤ X.C.cell E

variable {X} in
private theorem Stab.v003453 {f : Ω.tov747052.w775052} {E F : Set (v080436 B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.w391559 E F hE.1 hF.1]
  exact le_inf ((w904066.w316784 f inf_le_left).trans hE.2) ((w904066.w316784 f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.v005054 {f : Ω.tov747052.w775052} {E F : Set (v080436 B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.w816944 E F hE.1 hF.1]
  exact (Sub.w702029 f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem w085141 {f : Ω.tov747052.w775052} {E : B → Set (v080436 B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.w600719.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).v003453 ih

private theorem w471452 {f : Ω.tov747052.w775052} {E : B → Set (v080436 B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.w476128]; exact (Sub.w702029 f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).v005054 ih

private theorem w055163 {f : Ω.tov747052.w775052} {E : Set (v080436 B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.w789414.2.2.2.1 E hE, ← Sub.w135733, h.eq]
  exact w904066.w571547 _ _

omit [Fintype B] [DecidableEq B] in
private theorem w700475 (β : B) : Measurable fun ω : v080436 B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem w185376 (β : B) : Measurable fun ω : v080436 B => (ω β).2 := (measurable_pi_apply β).snd

private theorem w532159 (P : w478944) {f : Ω.tov747052.w775052}
    (w573381 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (w340883 ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).v945542 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ w743428 (X.v436134 P) (X.M P) := by
  have w743629 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ w340883 ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.w055163 (w110173 hF) (w573381 _ hF)
  have w986635 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (w185376 β), hx β a⟩
  have hM : X.Stab f P.w178482 := by
    convert X.w085141 (fun β => (w743629 β P.A).v003453 (w986635 β 0)) Finset.univ using 1
    ext ω
    simp [w478944.w178482]
  have hK : X.Stab f (P.w178482 \ P.w682062) := by
    convert hM.v003453 (X.w471452 (fun β => (w743629 β (P.A + P.Δ)).v005054 (w986635 β P.R)) Finset.univ) using 1
    ext ω
    simp only [w478944.w178482, w478944.w682062, w478944.w207015, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem w976230 (P : w478944) {E : Set (v080436 B)} (hE : MeasurableSet E) : X.e E ∈ w743428 (X.v436134 P) (X.M P) :=
  ⟨(X.w789414.2.2.2.2 _).1 (X.C.w840473 P.w352401) E hE,
    (X.w789414.2.2.2.2 _).1 (X.C.w840473 (P.w352401.diff P.w041753)) E hE⟩

private theorem w910426 (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.w682062 ⊆ F) : X.v159054 P (X.C.cell E) ≤ X.v159054 P (X.C.cell F) := by
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have hK := hM.diff P.w041753
  rw [w769042.w448424, M, v436134, ← X.C.w391559 _ _ hE hM, ← X.C.w391559 _ _ hF hM,
    ← X.C.w816944 _ _ (hF.inter hM) hK]
  refine X.w460749 (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.w682062
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def w368920 (P : w478944) (E : Set (v080436 B)) : (X.w427199 P).tov747052.w775052 := w769042.v089970 (X.w598573 P) (X.e E)

private theorem w430844 (P : w478944) {E : Set (v080436 B)} (hE : MeasurableSet E) :
    Sub.v945542 (X.w368920 P E) ⊤ = X.v159054 P (X.C.cell E) := by
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have cut : (X.M P).v945542 (X.e E) = X.C.cell (E ∩ P.w178482) := X.w523802 hE hM
  rw [← w769042.w746122 (X.w598573 P), w368920, w769042.w949909 (X.w976230 P hE) le_rfl, cut]
  exact le_antisymm (X.w910426 P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.w910426 P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem w709516 (P : w478944) {E : Set (v080436 B)} (hE : MeasurableSet E) (h : E ∩ P.w682062 ⊆ ∅) : X.w368920 P E = 0 := by
  rw [← w904066.w924329, X.w430844 P hE, ← le_bot_iff, ← w441530 (X.w598573 P) Unit, ← X.C.w476128]
  exact X.w910426 P hE .empty h

private theorem w795903 (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.w368920 P (E ∩ F) = X.w368920 P E * X.w368920 P F := by
  rw [w368920, X.w789414.2.1 E F hE hF, w769042.w963817 (X.w976230 P hE) (X.w976230 P hF), w368920, w368920]

private theorem w118433 (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.w368920 P (E ∪ F) = X.w368920 P E + X.w368920 P F := by
  rw [w368920, X.w789414.2.2.1 E F hE hF h, w769042.w228837 (X.w976230 P hE) (X.w976230 P hF), w368920, w368920]

private theorem w793326 (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.w682062 = F ∩ P.w682062) : X.w368920 P E = X.w368920 P F := by
  have hR : MeasurableSet (P.w682062 : Set (v080436 B)) := P.w041753
  have cut : ∀ E, MeasurableSet E → X.w368920 P E = X.w368920 P (E ∩ P.w682062) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.w682062]
    rw [X.w118433 P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.w709516 P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def v892529 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) : Set (v080436 B) := {ω | ∃ h ∈ H, ∀ β, v616128 (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem w613863 (D : ℕ) (k : B → ℤ) : MeasurableSet (w441847 (p := p) D k) := by
  have m : Measurable fun (ω : v080436 B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((w700475 β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem w573242 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (v892529 p P D H) := by
  have m : Measurable (v616128 (p := p) P D : v080436 B → B → ℤ) :=
    Measurable.of_eval fun β => ((w700475 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def w499190 (P : w478944) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w964745 (P : w478944) (D : ℕ) (h : B → ℕ) : v892529 p P D {h} = w441847 (p := p) D (w499190 p P D h) := by
  ext ω
  simp only [v892529, w441847, w499190, v616128, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w433589 (P : w478944) (D : ℕ) (H H' : Set (B → ℕ)) :
    v892529 p P D (H ∪ H') = v892529 p P D H ∪ v892529 p P D H' := by
  ext ω
  simp only [v892529, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w753138 (P : w478944) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (v892529 p P D H) (v892529 p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, w986238⟩ ⟨b, hb, w779527⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((w986238 β).symm.trans (w779527 β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : w478944) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem w516580 (P : w478944) (D : ℕ) {ω : v080436 B} (hω : ω ∈ P.w682062) : ω ∈ v892529 p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have w483221 : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have w573381 := hω.1 β
    have hx := hω.2 β
    simp only [w340883] at w573381
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [w573381.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [w573381.2, hx.1]) hq)⟩
  refine ⟨fun β => (v616128 (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := w483221 β
    rw [Finset.mem_range, v616128]
    omega
  · have := w483221 β
    simp only [v616128]
    omega

omit [Fact p.Prime] in
private theorem w004180 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) :
    v892529 p P D (H ∩ box B p P D) ∩ P.w682062 = v892529 p P D H ∩ P.w682062 := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := w516580 (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem w966477 (P : w478944) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.w368920 P (v892529 p P D {h}) = X.w368920 P (v892529 p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.w709516 P (w573242 P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, w433589, X.w118433 P
      (w573242 P D _) (w573242 P D _) (w753138 P D (Set.disjoint_singleton_left.2 hs))]

private theorem w510941 (P : w478944) (D : ℕ) (h : B → ℕ) (ne : X.w368920 P (v892529 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.w709516 P (w573242 P D _) ?_)
  rw [← w004180]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def w497879 (P : w478944) (D : ℕ) : (B → ℕ) →₀ (X.w427199 P).tov747052.w775052 :=
  Finsupp.onFinset (box B p P D) (fun h => X.w368920 P (v892529 p P D {h})) (X.w510941 P D)

private theorem w927627 (P : w478944) (D : ℕ) : (X.w497879 P D).sum (fun _ f => f) = 1 := by
  rw [w497879, Finsupp.onFinset_sum _ fun _ => rfl, w966477,
    X.w793326 P (w573242 P D _) .univ, w368920, X.w789414.1, w769042.v834731]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => w516580 P D

private def w454723 (P : w478944) (D : ℕ) : w420888 (X.w427199 P) (B → ℕ) where
  π := X.w497879 P D
  idem h := (X.w795903 P (w573242 P D _) (w573242 P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  w775305 h h' ne := (X.w795903 P (w573242 P D _) (w573242 P D _)).symm.trans (by
    rw [(w753138 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.w709516 P .empty Set.inter_subset_left)
  total := X.w927627 P D

private theorem w201475 (P : w478944) (D : ℕ) (h : B → ℕ) :
    (X.w454723 P D).π h = w769042.v089970 (X.w598573 P) (X.e (w441847 (p := p) D (w499190 p P D h))) := by
  rw [← w964745]
  rfl

private theorem w470109 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) :
    (X.w454723 P D).v121055 H = X.v159054 P (X.C.cell (v892529 p P D H)) := by
  classical
  have pr : (X.w454723 P D).v780494 H = X.w368920 P (v892529 p P D H) := by
    change (X.w497879 P D).sum _ = _
    rw [w497879, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, w966477]
    refine X.w793326 P (w573242 P D _) (w573242 P D _) ?_
    rw [← w004180 P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [w420888.v121055, pr, X.w430844 P (w573242 P D H)]

private theorem w059339 (P : w478944) {D : ℕ} {F : w846893.w300491 p B (w646443 p) → Ω.tov747052.w775052} (hF : X.w264495 D F)
    (keep : ∀ ξ, F ξ ∈ w743428 (X.v436134 P) (X.M P)) :
    ∃ co : w846893.v174850 (w088082 j) →₀ (X.w427199 P).tov747052.w775052, (∀ ξ, w769042.v089970 (X.w598573 P) (F ξ) = w165243 co ξ) ∧
      ∀ I h h', (X.w454723 P D).π h' * co I * (X.w454723 P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + w846893.w731930 p I β := by
  refine w769042.w913582 (X.w454723 P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + w846893.w731930 p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (w499190 p P D h) (w499190 p P D h')
  have m := X.w976230 P (w613863 (p := p) D (w499190 p P D h))
  have m' := X.w976230 P (w613863 (p := p) D (w499190 p P D h'))
  have mem : ∀ I, co I ∈ w743428 (X.v436134 P) (X.M P) :=
    w769042.v616541 (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ w769042.w237600, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [w499190] at this
    zify
    linear_combination -this
  · rw [w769042.w019446 _ co mem, ← val, w769042.w963817 (mul_mem m' (keep ξ)) m, w769042.w963817 m' (keep ξ), w201475, w201475]

private theorem w505976 {D c : ℕ} {f : Ω.tov747052.w775052} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).v945542 f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (w441847 (p := p) D k') * f * X.e (w441847 (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : v080436 B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (w700475 β)
  have up : X.C.cell (w441847 (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.w460749 (w613863 D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← w904066.w924329, Sub.w135733, Sub.w135733, X.w789414.2.2.2.1 _ (w613863 D k),
    ← le_bot_iff]
  refine (w904066.w316784 _ ((w904066.w316784 f up).trans (hf _))).trans ?_
  rw [X.w523802 (w613863 D k') (m _), ← X.C.w476128]
  refine X.w460749 ((w613863 D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end w207321

namespace w592318
variable {X : w207321 p Ω j κ} {D c : ℕ} (u : w592318 X D c) (P : w478944)
private theorem w213857 (ξ : w846893.w300491 p B (w646443 p)) : (u.U ξ).1 ∈ w743428 (X.v436134 P) (X.M P) :=
  X.w532159 P (u.w214993 ξ) fun β a => (u.w308294 ξ β a).le

private theorem v400669 (ξ : w846893.w300491 p B (w646443 p)) : (u.U ξ)⁻¹.1 ∈ w743428 (X.v436134 P) (X.M P) :=
  X.w532159 P (fun F hF => (u.w214993 ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.w308294 ξ β a]
    rw [← Sub.w135733, Units.inv_mul, Sub.w830938]

private def w386232 (ξ : w846893.w300491 p B (w646443 p)) : (X.w427199 P).tov747052.w775052ˣ := w769042.w190600 (u.U ξ) (u.w213857 P ξ) (u.v400669 P ξ)

private theorem w083833 (ξ ε : w846893.w300491 p B (w646443 p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.w454723 P D).π h' * ((u.w386232 P ε)⁻¹ * (u.w386232 P ξ)⁻¹ * u.w386232 P (ξ + ε)).1 * (X.w454723 P D).π h = 0 := by
  have m := fun h => X.w976230 P (w207321.w613863 (p := p) D (w207321.w499190 p P D h))
  have m768693 := mul_mem (u.v400669 P ε) (u.v400669 P ξ)
  have w871141 := mul_mem m768693 (u.w213857 P (ξ + ε))
  have eq : ((u.w386232 P ε)⁻¹ * (u.w386232 P ξ)⁻¹ * u.w386232 P (ξ + ε)).1 =
      w769042.v089970 (X.w598573 P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [w769042.w963817 m768693 (u.w213857 P _), w769042.w963817 (u.v400669 P ε) (u.v400669 P ξ)]
    rfl
  rw [eq, w207321.w201475, w207321.w201475, ← w769042.w963817 (m h') w871141, ← w769042.w963817 (mul_mem (m h') w871141) (m h),
    ← Units.val_mul, ← Units.val_mul, X.w505976 (u.w692588 ξ ε β) (by simp only [w207321.w499190]; omega), w769042.w237600]
end w592318

theorem w180387 {X : w207321 p Ω j κ} {D c : ℕ} (u : w592318 X D c) (P : w478944) :
    ∃ w : v501792 (X.w427199 P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.v121055 H = X.v159054 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.v159054 P S).v945542 (w.U ξ).1 = X.v159054 P (S.v945542 (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.w059339 P u.poly (u.w213857 P)
  obtain ⟨w803227, val', hom'⟩ := X.w059339 P u.w608375 (u.v400669 P)
  have zero : u.w386232 P 0 = 1 := Units.ext ((congrArg (fun v : Ω.tov747052.w775052ˣ => w769042.v089970 _ v.1) u.zero).trans w769042.v834731)
  exact ⟨⟨X.w454723 P D, u.w386232 P, zero, co, w803227, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.w083833 P⟩, X.w470109 P D, fun ξ S hS => w769042.w949909 (u.w213857 P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w577492 (P : w478944) (D : ℕ) {ω : v080436 B} {β : B} {h : ℕ} (e : w207321.v616128 (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [w207321.v616128, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', w478944.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem w556178 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ w726233 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (w726233 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [w726233, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem w698960 (P : w478944) {D s : ℕ} (hs : s ≤ p ^ D) {ω : v080436 B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : w207321.v616128 (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - w726233 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ w726233 p j D d β * (p : ℝ) ^ D := by
    simpa using w556178 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : w726233 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : w726233 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [w726233, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (w577492 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace w277862
variable {M : w322504.{0} (w646443 p)} {c s : ℕ} {w : v501792 M j c} {η : ℝ} (g : w277862 w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem v693254 : g.lift ⊥ = ⊥ :=
  w694147.w974805 (L := g.N.Sub Unit) ((g.w459166 ⊥).trans_eq (by rw [w629957, mul_zero]))
end w277862

private theorem w207321.w371369 (X : w207321 p Ω j κ) (P : w478944) (S : Ω.Sub Unit) : w553964 (X.v159054 P S) ≤ 1 := by
  have top : w553964 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.w600719, ← w230914, X.C.w950659 _ .univ, X.law, probReal_univ]
  have h₁ : w553964 (S ⊓ X.M P) ≤ w553964 (⊤ : Ω.Sub Unit) := w367611.monotone le_top
  have h₂ : 0 ≤ w553964 (S ⊓ X.v436134 P) := ENNReal.toReal_nonneg
  rw [w769042.w785871]
  linarith

private theorem w099216 (T : Finset B) (ω : v080436 B) : v957874 (w344779 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [v957874, w344779, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : w207321 p Ω j κ} {P : w478944} {D c s : ℕ} {η : ℝ} {w : v501792 (X.w427199 P) j (c + 1)} (g : w277862 w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.v121055 H = X.v159054 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem w073283 (d : B → ℕ) :
    MeasurableSet (P.w682062 ∩ {ω : v080436 B | ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2}) := by
  refine P.w041753.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.w880542).sub_const _).abs measurable_const

include hw
private theorem w752397 {H : Set (B → ℕ)} {F : Set (v080436 B)} (hF : MeasurableSet F)
    (h : w207321.v892529 p P D H ∩ P.w682062 ⊆ F) : w.G.v121055 H ≤ X.v159054 P (X.C.cell F) :=
  (hw H).trans_le (X.w910426 P (w207321.w573242 P D H) hF h)

private theorem w389415 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.v121055 {d} ≤ g.lift (X.v159054 P (X.C.cell (P.w682062 ∩ {ω | ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2}))) := by
  refine (g.w575121 d).trans (g.mono (w752397 hw (w073283 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => w698960 P hs (e β) (hh β)⟩

private theorem w905240 (hs : s ≤ p ^ D) (E : Set (v080436 B)) (hE : MeasurableSet E) : g.lift (X.v159054 P (X.C.cell E)) ≤
    g.a.G.v121055 {d | ∃ ω ∈ E ∩ P.w682062, ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2} := by
  have cover : X.v159054 P (X.C.cell E) ≤ w.G.v121055 {h | ∃ ω ∈ E ∩ P.w682062, ∀ β, w207321.v616128 (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.w910426 P hE (w207321.w573242 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := w207321.w516580 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.w380272 _).trans (g.a.G.w020777 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => w698960 P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : w726233 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.w682062 ∩ {ω : v080436 B | ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, w305471⟩ => ?_
    have h₁ := (abs_le.1 (w305471 β)).1
    have h₂ := (hω.1 β).1
    simp only [w478944.y, w340883] at h₁ h₂
    linarith [(hω.2 β).2]
  have := w389415 g hw hs d
  rw [empty, X.C.w476128, w207321.v159054, w441530, g.v693254, le_bot_iff, w420888.v121055, w420888.w861796,
    w904066.w924329] at this
  exact hd this

private theorem move (u : w592318 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.v159054 P S).v945542 (w.U ξ).1 = X.v159054 P (S.v945542 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - w726233 p j D d β)) :
    (g.a.G.v121055 {d}).v945542 (w165243 g.a.T (w846893.w664217 p (w646443 p) z)) ≤ g.lift (X.v159054 P (X.Y z (w344779 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (w344779 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [w344779], X.w536150, ← X.C.w600719]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [w099216] using ha)
    rw [this, w207321.v159054, w706484, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have hL : MeasurableSet {ω : v080436 B | a + c / (p : ℝ) ^ D ≤ v957874 (w344779 T) 0 ω} :=
    measurableSet_le measurable_const (w261979 _ _)
  have cover : w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.v159054 P (X.M P ⊓ X.Y 0 (w344779 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (w344779 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.w178482 ∩ {ω | a + c / (p : ℝ) ^ D ≤ v957874 (w344779 T) 0 ω}) := by
      rw [X.w536150]
      exact (X.C.w391559 _ _ hM hL).symm
    rw [cut]
    refine w752397 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - w726233 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (w577492 P D (e β))).2
      have h₂ := w556178 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ w726233 p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [w478944.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, w099216]
    linarith
  refine (g.move _ d).trans (g.mono ((w904066.w316784 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (w991543 _ Unit).mono ((w904066.w316784 _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem w363813 (X : w207321 p Ω j κ) {P : w478944} (hP : P.v364617 j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (w592318 X D c) → Nonempty (v974137 X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.w641148])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := w835659 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D w599326 w643909 ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := w180387 u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.v159054 P S)
    mono := g.mono.comp (w991543 (X.w598573 P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, w207321.v159054, w965844 _ ((Sub.w972527 _).trans_le h)]
    w895121 S := congrArg g.lift (w769042.w354963 _ S)
    lift_top := by rw [w207321.v159054, w706484, g.lift_top]
    w649978 S := (w769042.w785871 _ S).ge.trans (g.w649978 _)
    w459166 S := by
      rw [← w769042.w785871 (X.w598573 P)]
      refine (g.w459166 _).trans ?_
      nlinarith [X.w371369 P S]
    top := top g hw (w599326.trans pow)
    w389415 := w389415 g hw (w599326.trans pow)
    w905240 := w905240 g hw (w599326.trans pow)
    move := move g hw u (w643909.trans pow) hU }⟩

end w357961.w560388.w779380
