import P.M57609
import P.M07586
import P.M79861

open MeasureTheory
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052 w357961.w560388.w779380

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : w322504.{0} (w646443 p)} {κ : ℝ}

private def w671544 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) : Set (v080436 B) :=
  {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w813108 (P : w478944) (D : ℕ) {ω : v080436 B} (hω : ω ∈ P.w682062) :
    ∃ h : B → ℕ, ∀ β, w207321.v616128 (p := p) P D ω β = h β := by
  refine ⟨fun β => (w207321.v616128 (p := p) P D ω β).toNat, fun β => ?_⟩
  have w573381 := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [w340883] at w573381
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [w207321.v616128]
  omega

private theorem w980039 (X : w207321 p Ω j κ) (P : w478944) {E : Set (v080436 B)}
    (hE : MeasurableSet E) :
    X.e E ∈ w743428 (X.v436134 P) (X.M P) :=
  ⟨(X.w789414.2.2.2.2 _).1 (X.C.w840473 P.w352401) E hE,
    (X.w789414.2.2.2.2 _).1 (X.C.w840473 (P.w352401.diff P.w041753)) E hE⟩

private def w949714 (X : w207321 p Ω j κ) (P : w478944) (E : Set (v080436 B)) : (X.w427199 P).tov747052.w775052 :=
  w769042.v089970 (X.w598573 P) (X.e E)

private theorem w794420 (X : w207321 p Ω j κ) (P : w478944) {E : Set (v080436 B)}
    (hE : MeasurableSet E) :
    Sub.v945542 (w949714 X P E) ⊤ = X.v159054 P (X.C.cell (E ∩ P.w178482)) := by
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have cut : (X.M P).v945542 (X.e E) = X.C.cell (E ∩ P.w178482) := by
    rw [w207321.M, ← X.w789414.2.2.2.1 P.w178482 hM, ← Sub.w135733, ← X.w789414.2.1 E P.w178482 hE hM,
      X.w789414.2.2.2.1 _ (hE.inter hM)]
  rw [← w769042.w746122 (X.w598573 P), w949714,
    w769042.w949909 (w980039 X P hE) le_rfl, cut]

private theorem w248439 (X : w207321 p Ω j κ) (P : w478944) {S : Ω.Sub Unit}
    (hS : X.C.w911999 S) {E : Set (v080436 B)} (hE : MeasurableSet E) :
    (X.v159054 P S).v945542 (w949714 X P E) ≤ X.v159054 P S := by
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have key : ∀ T : Ω.Sub Unit, X.C.w911999 T → T.v945542 (X.e E) ≤ T := fun T hT =>
    (X.w789414.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).v945542 (X.e E) ≤ X.M P := key _ (X.C.w840473 hM)
  have w284538 : (X.v436134 P).v945542 (X.e E) ≤ X.v436134 P :=
    key _ (X.C.w840473 (hM.diff P.w041753))
  have hSM : (S ⊓ X.M P).v945542 (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((w904066.w316784 _ inf_le_left).trans (key S hS))
      ((w904066.w316784 _ inf_le_right).trans hMk)
  rw [w207321.v159054, ← w769042.w354963 (X.w598573 P) S, w949714,
    w769042.w949909 (w980039 X P hE) (sup_le inf_le_right (X.w598573 P))]
  exact (w991543 (X.w598573 P) Unit).mono
    ((Sub.w702029 (X.e E)).l_sup.trans_le (sup_le_sup hSM w284538))

theorem w150068 : w012185 := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have hK : MeasurableSet (P.w178482 \ P.w682062 : Set (v080436 B)) := hM.diff P.w041753
  have w578199 : Measurable (w207321.v616128 (p := p) P D : v080436 B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have w423081 : ∀ H : Set (B → ℕ), MeasurableSet (w671544 (p := p) P D H) := fun H =>
    w578199 (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := w671544 (p := p) P D {i}
  set F := w671544 (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := w423081 _
  have hF : MeasurableSet F := w423081 _
  have one : w949714 X P E + w949714 X P Eᶜ = 1 := by
    rw [w949714, w949714,
      ← w769042.w228837 (w980039 X P hE) (w980039 X P hE.compl),
      ← X.w789414.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.w789414.1,
      w769042.v834731]
  have w646776 : Sub.v945542 (w949714 X P E) ⊤ ≤ G.v121055 {i} := by
    rw [w794420 X P hE, hG]
    exact (w991543 (X.w598573 P) Unit).mono
      (X.C.w872841 (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  have sub : Eᶜ ∩ P.w178482 ⊆ F ∩ P.w178482 ∪ P.w178482 \ P.w682062 := by
    rintro ω ⟨hω, w221219⟩
    by_cases hR : ω ∈ P.w682062
    · obtain ⟨h, w766643⟩ := w813108 (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, w766643⟩, w221219⟩
      rw [w766643 β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨w221219, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.w178482) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.v436134 P := by
    rw [w207321.M, w207321.v436134, ← X.C.w391559 _ _ hF hM, ← X.C.w816944 _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.w872841 (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have w704406 : Sub.v945542 (w949714 X P Eᶜ) ⊤ ≤ G.v121055 {i}ᶜ := by
    rw [w794420 X P hE.compl, hG, w769042.w448424]
    exact cells
  have w612514 : G.v780494 ∅ = 0 := by simp [w420888.v780494]
  have w958323 : G.π i * w949714 X P Eᶜ = 0 := by
    rw [← w904066.w924329, ← le_bot_iff, Sub.w135733]
    refine (w904066.w316784 _ w704406).trans (le_of_eq ?_)
    rw [w420888.v121055, ← Sub.w135733, ← G.w861796, G.w051792, Set.inter_compl_self, w612514,
      w904066.w924329]
  have w500465 : G.v780494 {i}ᶜ * w949714 X P E = 0 := by
    rw [← w904066.w924329, ← le_bot_iff, Sub.w135733]
    refine (w904066.w316784 _ w646776).trans (le_of_eq ?_)
    rw [w420888.v121055, ← Sub.w135733, G.w051792, Set.compl_inter_self, w612514,
      w904066.w924329]
  have split : G.π i + G.v780494 {i}ᶜ = 1 := by
    rw [← G.w861796, ← G.w513361 disjoint_compl_right, Set.union_compl_self, G.w482045]
  have eq : G.π i = w949714 X P E :=
    calc G.π i = G.π i * (w949714 X P E + w949714 X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * w949714 X P E := by rw [mul_add, w958323, add_zero]
      _ = (G.π i + G.v780494 {i}ᶜ) * w949714 X P E := by rw [add_mul, w500465, add_zero]
      _ = w949714 X P E := by rw [split, one_mul]
  rw [eq]
  exact w248439 X P hS hE

end w439130.w873140
