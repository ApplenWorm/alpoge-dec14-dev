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
theorem w847327.v003453 {E F : Set Ω} (hE : w847327 C g E) (hF : w847327 C g F) :
    w847327 C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.w391559 _ _ hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem w847327.v005054 {E F : Set Ω} (hE : w847327 C g E) (hF : w847327 C g F) :
    w847327 C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.w816944 _ _ hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem w847327.v189769 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, w847327 C g (E β)) :
    w847327 C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by simp [C.w600719]⟩ (fun _ ha _ hb => ha.v003453 hb)
    fun β _ => h β
theorem w847327.v021713 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, w847327 C g (E β)) :
    w847327 C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by simp [C.w476128]⟩ (fun _ ha _ hb => ha.v005054 hb)
    fun β _ => h β
end Fixed

section w079728
variable {B : Type} [Fintype B] [DecidableEq B]
theorem w888395 (β : B) (ω : v080436 B) :
    v957874 (Pi.single β 1) (Pi.single β 1) ω = w340883 ω β := by
  rw [v957874, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [w340883]
theorem w525428 (β : B) (ω : v080436 B) : v957874 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [v957874, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
omit [DecidableEq B] in
theorem w827200 (t : B → ℝ≥0) (ω : v080436 B) : v957874 0 t ω = ∑ β, t β * (ω β).2 := by
  simp [v957874]
omit [DecidableEq B] in
theorem w949993 (s : B → ℝ≥0) (ω : v080436 B) : v957874 s 0 ω = ∑ β, s β * (ω β).1 := by
  simp [v957874]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : w322504.{0} (w646443 p)} {κ : ℝ} (X : w207321 p Ω j κ)
  (P : w478944)

theorem w484661 (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, w553964 (g S) = w553964 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.v129527 P) = X.v129527 P := by
  obtain ⟨g, hlg, hY⟩ := X.move z
  have hfix : ∀ s t c, s ≤ t → w847327 X.C g {ω | c ≤ v957874 s t ω} := fun s t c hst =>
    ⟨w336172 s t c, by rw [← X.w536150, hY, X.fix z s t c hst]⟩
  have w573381 : ∀ c β, w847327 X.C g {ω | c ≤ w340883 ω β} := fun c β => by
    simpa only [w888395] using hfix (Pi.single β 1) (Pi.single β 1) c le_rfl
  have hx : ∀ β, w847327 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [w525428] using hfix 0 (Pi.single β 1) 0 zero_le
  have hn : w847327 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [w827200] using hfix 0 1 P.N zero_le
  have w253493 : w847327 X.C g P.w178482 := by
    convert w847327.v189769 fun β => (w573381 P.A β).v003453 (hx β) using 1
    ext ω
    simp [w478944.w178482]
  have w298347 : w847327 X.C g P.w179815 := by
    convert w253493.v003453 ((w847327.v021713 fun β => w573381 (P.A + P.Δ) β).v005054 hn) using 1
    ext ω
    simp [w478944.w179815]
  exact ⟨g, hlg, hY, w253493.2, w298347.2⟩

theorem w570403 {E : Set (v080436 B)} (hE : MeasurableSet E) : w553964 (X.C.cell E) = (w733344 j κ).real E := by
  rw [← w230914, X.C.w950659 E hE, X.law]

theorem w074808 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    w553964 (X.M P ⊓ X.Y z s t c ⊔ X.v129527 P) =
      (w733344 j κ).real (P.w178482 ∩ {ω | c ≤ v957874 s t ω} ∪ P.w179815) := by
  obtain ⟨g, hlg, hY, hM, hO⟩ := w484661 X P z
  have w253493 := P.w352401 (B := B)
  have hL := w336172 s t c
  rw [← hY, ← hM, ← hO, ← g.map_inf, ← g.map_sup, hlg, X.w536150, w207321.M, w207321.v129527,
    ← X.C.w391559 _ _ w253493 hL,
    ← X.C.w816944 _ _ (w253493.inter hL) P.w190127,
    w570403 X ((w253493.inter hL).union P.w190127)]

omit [DecidableEq B] in
theorem w859189 {ω : v080436 B} (h : ω ∈ P.w178482) (h' : ω ∉ P.w179815) :
    ω ∈ P.w207015 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  simp only [w478944.w179815, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, not_and, not_or,
    not_exists, not_le] at h'
  obtain ⟨h1, h2⟩ := h' h
  exact ⟨fun β => ⟨(h β).1, h1 β⟩, fun β => (h β).2, h2⟩

theorem w467218 (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    w553964 (X.M P ⊓ X.Y z (w344779 T) 0 (T.card * P.A - θ) ⊔ X.v129527 P) - w553964 (X.v129527 P) ≤
      (w733344 j κ).real (P.w040854 (w799124 (fun β => w344779 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [w074808, w207321.v129527, w570403 X P.w190127, sub_le_iff_le_add]
  refine (measureReal_mono fun ω hω => or_iff_not_imp_right.2 fun hO => ?_).trans
    (measureReal_union_le _ _)
  obtain ⟨hM, hc⟩ := hω.resolve_right hO
  obtain ⟨w046396, hx, hN⟩ := w859189 P hM hO
  refine ⟨w046396, hx, hN, ?_⟩
  have hz := w949993 (w344779 T) ω
  show ∑ β, (w344779 T β : ℝ) * (ω β).2 ≤ _
  rw [w945650] at hz ⊢
  have hs := T.sum_le_card_nsmul (fun β => (ω β).1 + (ω β).2) _
    fun β _ => (w046396 β).2.le
  rw [Finset.sum_add_distrib, nsmul_eq_mul, mul_add] at hs
  have hT : (T.card : ℝ) ≤ Fintype.card B := by exact_mod_cast T.card_le_univ
  linarith [mul_le_mul_of_nonneg_right hT hΔ, hc.out]

theorem w832843 (t : B → ℝ≥0) (γ : ℝ) :
    w553964 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.v129527 P) - w553964 (X.v129527 P) ≤
      X.w702372 P - (w733344 j κ).real (P.w040854 (w799124 (fun β => t β) (γ - 1) P.N)) := by
  have w253493 := P.w352401 (B := B)
  have w298347 := P.w190127 (B := B)
  rw [w074808, w207321.w702372, w919496.rel, w207321.M, w207321.v129527, ← X.C.w391559 _ _ w253493 w298347,
    Set.inter_eq_right.2 (fun _ h => h.1 : P.w179815 ⊆ _), w230914, w230914, w570403 X w298347,
    w570403 X w253493]
  set R := P.w178482 ∩ {ω | γ ≤ v957874 0 t ω} ∪ P.w179815
  set K := P.w040854 (w799124 (fun β => t β) (γ - 1) P.N)
  have hdisj : Disjoint R K := Set.disjoint_left.2 fun ω h1 h2 => by
    obtain ⟨w046396, -, hN, hs⟩ := h2
    rcases h1 with ⟨-, hγ⟩ | ⟨-, ⟨β, hβ⟩ | hβ⟩
    · linarith [w827200 t ω, hγ.out]
    · linarith [(w046396 β).2, hβ]
    · linarith [hβ.out]
  have hsub : R ∪ K ⊆ P.w178482 := Set.union_subset
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    fun ω h β => ⟨(h.1 β).1, h.2.1 β⟩
  have hK := P.w912625 (w736871 (fun β => (t β : ℝ)) (γ - 1) P.N)
  have h1 := measureReal_union (μ := w733344 j κ) hdisj hK
  have h2 := measureReal_mono (μ := w733344 j κ) hsub
  linarith
end w079728

end w357961.w560388.w779380.w602720
