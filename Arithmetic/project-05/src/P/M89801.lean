module

public import P.M92652

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w602720
open w322504 v747052

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [w694147 L] {C : w420018 Ω L} {g : L ≃o L}
variable (C g) in
def w847327 (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem w847327.v003453 {E F : Set Ω} (hE : w847327 C g E) (hF : w847327 C g F) : w847327 C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.w391559 E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem w847327.v005054 {E F : Set Ω} (hE : w847327 C g E) (hF : w847327 C g F) : w847327 C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.w816944 E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem w847327.v189769 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, w847327 C g (E β)) : w847327 C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.w600719, g.map_top]⟩ (fun _ a _ b => a.v003453 b)
    fun β _ => h β
theorem w847327.v021713 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, w847327 C g (E β)) : w847327 C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.w476128, g.map_bot]⟩ (fun _ a _ b => a.v005054 b)
    fun β _ => h β
end Fixed

section w079728
variable {B : Type} [Fintype B] [DecidableEq B]
theorem w888395 (β : B) (ω : v080436 B) : v957874 (Pi.single β 1) (Pi.single β 1) ω = w340883 ω β := by
  rw [v957874, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [w340883]
theorem w525428 (β : B) (ω : v080436 B) : v957874 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [v957874, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem w827200 (t : B → ℝ≥0) (ω : v080436 B) : v957874 0 t ω = ∑ β, t β * (ω β).2 := by simp [v957874]
omit [DecidableEq B] in
theorem w949993 (s : B → ℝ≥0) (ω : v080436 B) : v957874 s 0 ω = ∑ β, s β * (ω β).1 := by simp [v957874]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : w322504.{0} (w646443 p)} {κ : ℝ} (X : w207321 p Ω j κ) (P : w478944)

theorem w484661 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, w553964 (g S) = w553964 S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.v129527 P) = X.v129527 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → w847327 X.C g {ω | c ≤ v957874 s t ω} := fun s t c h =>
    ⟨w336172 s t c, by rw [← X.w536150, hg, X.fix z s t c h]⟩
  have v : ∀ β c, w847327 X.C g {ω | c ≤ w340883 ω β} := fun β c => by
    simpa only [w888395] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, w847327 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [w525428] using level 0 (Pi.single β 1) 0 zero_le
  have sum : w847327 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [w827200] using level 0 1 P.N zero_le
  have M : w847327 X.C g P.w178482 := by
    rw [w478944.w178482, Set.ofPred_forall]
    exact .v189769 fun β => (v β P.A).v003453 (x β)
  have out : w847327 X.C g {ω | ∃ β, P.A + P.Δ ≤ w340883 ω β} := by
    rw [Set.ofPred_exists]
    exact .v021713 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.v003453 (out.v005054 sum)).2⟩

theorem w570403 {E : Set (v080436 B)} (hE : MeasurableSet E) : w553964 (X.C.cell E) = (w733344 j κ).real E := by
  rw [← X.law]
  exact X.C.w950659 E hE

theorem w906571 (s t : B → ℝ≥0) (c : ℝ) :
    w553964 (X.M P ⊓ X.Y 0 s t c ⊔ X.v129527 P) = (w733344 j κ).real (P.w178482 ∩ {ω | c ≤ v957874 s t ω} ∪ P.w179815) := by
  have inter := P.w352401.inter (w336172 s t c)
  rw [← w570403 X (inter.union P.w190127), X.C.w816944 _ _ inter P.w190127,
    X.C.w391559 _ _ P.w352401 (w336172 s t c), X.w536150]
  rfl

theorem w074808 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    w553964 (X.M P ⊓ X.Y z s t c ⊔ X.v129527 P) = (w733344 j κ).real (P.w178482 ∩ {ω | c ≤ v957874 s t ω} ∪ P.w179815) := by
  obtain ⟨g, len, hg, hM, hO⟩ := w484661 X P z
  rw [← w906571 X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.v129527 P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem w859189 {ω : v080436 B} (h : ω ∈ P.w178482) (h' : ω ∉ P.w179815) :
    ω ∈ P.w207015 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem w467218 (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    w553964 (X.M P ⊓ X.Y z (w344779 T) 0 (T.card * P.A - θ) ⊔ X.v129527 P) - w553964 (X.v129527 P) ≤
      (w733344 j κ).real (P.w040854 (w799124 (fun β => w344779 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [w074808, w207321.v129527, w570403 X P.w190127, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.w179815
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := w859189 P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, w949993, w945650] at hω
  have w038678 := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [w340883, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at w038678
  rw [w945650]
  linarith

theorem w832843 (t : B → ℝ≥0) (γ : ℝ) : w553964 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.v129527 P) - w553964 (X.v129527 P) ≤
    X.w702372 P - (w733344 j κ).real (P.w040854 (w799124 (fun β => t β) (γ - 1) P.N)) := by
  have le : X.v129527 P ≤ X.M P :=
    X.C.w872841 P.w190127 P.w352401 Set.inter_subset_left.eventuallyLE
  have w821279 : Disjoint (P.w178482 ∩ {ω | γ ≤ v957874 0 t ω} ∪ P.w179815) (P.w040854 (w799124 (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, w827200] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.w178482 ∩ {ω | γ ≤ v957874 0 t ω} ∪ P.w179815 ∪ P.w040854 (w799124 (fun β => t β) (γ - 1) P.N) ⊆ P.w178482 :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := w733344 j κ) sub
  rw [measureReal_union w821279 (P.w912625 (w736871 _ _ _))] at add
  rw [w074808, w207321.w702372, w919496.rel, inf_eq_right.2 le, w230914, w230914, w207321.M, w570403 X P.w352401]
  linarith
end w079728

end w357961.w560388.w779380.w602720
