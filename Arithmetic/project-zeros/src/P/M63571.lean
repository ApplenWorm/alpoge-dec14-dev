module
public import P.M91173

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem w567967 {R : Type} [CommRing R] {M : v747052.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (A : M.Sub ι) :
    A.v663963 s = (A ⊓ (⊥ : M.Sub ι).v663963 (1 - s * t)).map t := by
  ext y
  simp only [v747052.Sub.w790898, v747052.Sub.v279948, v747052.Sub.v105341, v747052.Sub.v254729, Submodule.mem_comap,
    Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · intro hy
    refine ⟨v089970 M.W s y, ⟨hy, ?_⟩, ?_⟩
    · rw [w234840, v834731, ← w240270, w240270 t s, h, v834731, sub_self]
    · rw [w240270, h, v834731]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [w234840, v834731, sub_eq_zero] at hx0
    rw [w240270, ← hx0]
    exact hx

theorem w490216.w270936 {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} (B : w490216 T ω f) {κ : Type}
    [Fintype κ] {X : T.Sub (κ × D)} (h : B.w231743 X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, w018247⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h2 : T.rel (T.w857491 (-φ) (B.u κ)) (B.u κ) ≠ ∞ := by
    have e := v556251.w530617 φ (T.w647272 (-φ) _ (B.w206807 (κ := κ))) (B.w206807 (κ := κ))
    rw [← v556251.w571527 _ _ B.w206807, add_neg_cancel, v556251.w033000 B.w206807] at e
    rw [← e, (B.pure κ).w530617 w018247]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, h2⟩) (T.w668624 _ _ _)

namespace w194402
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} (w382319 : w823327 T ω f) (B : w490216 T ω f)

def w176785 (κ : Type) [Fintype κ] : Sublattice (w382319.Q.tov747052.Sub κ) where
  carrier := {A | w382319.J κ A ∈ T.C (κ × D) ∧ B.w231743 (w382319.J κ A)}
  supClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [w382319.w013170]
    exacts [(T.C _).sup_mem hA.1 hA'.1, w490216.w231743.v479243 B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [w382319.w654963]
    exacts [(T.C _).inf_mem hA.1 hA'.1, w490216.w231743.mono B hA.2 inf_le_left]

def w164282 (κ : Type) [Fintype κ] : Sublattice (w382319.Q.tov747052.Sub κ) where
  carrier := {A | A ∈ w176785 w382319 B κ ∧ T.rel (B.u κ) (w382319.J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' => by
    refine ⟨(w176785 w382319 B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [w382319.w013170]
    exact ne_top_of_le_ne_top hA.2 (w292405 _ le_sup_left)
  infClosed' := fun A hA A' hA' => by
    refine ⟨(w176785 w382319 B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [w382319.w654963]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (w632762 _ _ _)

def w144581 (r : ℝ) {κ : Type} [Fintype κ] (A : w382319.Q.tov747052.Sub κ) : w382319.Q.tov747052.Sub κ := w382319.w958161 (T.w857491 r (w382319.J κ A))

variable {w382319 B}

theorem w596045 {κ : Type} [Fintype κ] {A : w382319.Q.tov747052.Sub κ} (hA : A ∈ w176785 w382319 B κ) (r : ℝ) :
    w382319.J κ (w144581 w382319 r A) = T.w857491 r (w382319.J κ A) := by
  classical
  exact w382319.w112363 (w509531 hA.1 (w382319.w899903 A) r)

theorem w808050 {κ : Type} [Fintype κ] {A : w382319.Q.tov747052.Sub κ} (hA : A ∈ w176785 w382319 B κ) (r : ℝ) :
    w144581 w382319 r A ∈ w176785 w382319 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [w596045 hA]
  exacts [T.w647272 _ _ hA.1, w490216.w231743.w857491 B hA.1 hA.2 r]

theorem w138793 (κ : Type) [Fintype κ] : (w382319.w619113 B).pow κ ∈ w176785 w382319 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [w382319.w568007]
  exacts [B.w206807, w490216.w601464 B]

theorem w618873 (κ : Type) [Fintype κ] : (w382319.w619113 B).pow κ ∈ w164282 w382319 B κ :=
  ⟨w138793 κ, by rw [w382319.w568007, T.w644840 le_rfl]; exact ENNReal.zero_ne_top⟩

theorem w838581 (κ : Type) [Fintype κ] (r : ℝ) :
    w382319.J κ (w144581 w382319 r ((w382319.w619113 B).pow κ)) = T.w857491 r (B.u κ) := by
  rw [w596045 (w138793 κ), w382319.w568007]

end w194402

end w883580.Field
