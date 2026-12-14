module
public import P.M42866
import P.M69127
import P.M81318
import P.M74183
import P.M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w975569
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w784947

theorem w541197 (E : w541013 L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) (ω : w131897) :
    E.w943211 (w818103 μ) r X none ω = E.v163401 r (X none) ω := by
  simp [w541013.w943211, w818103, Fintype.sum_option]

theorem w157275 (E : w541013 L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) (k : μ) (ω : w131897) :
    E.w943211 (w818103 μ) r X (some k) ω = E.v163401 r (X none) ω + E.v163401 r (X (some k)) ω := by
  simp [w541013.w943211, w818103, Fintype.sum_option]

end w784947

open w784947

theorem top : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    ∃ W : Option (Fin F.M) → w131897 → w778835 E.w.D E.top, E.w295295 W ∧
      (∀ i, v780494 (fun ω => E.v163401 (2 * F.r) (W i) ω ≠ E.w943211 (w818103 (Fin F.M)) (2 * F.r) F.w110366 i ω) ≤
        E.sc.τ / 16) ∧
      ∀ j, v780494 (fun ω => E.v163401 (2 * F.r) (E.w947723 F.X (F.w220291 j)) ω ≠ E.v163401 (2 * F.r) (W (some j)) ω) ≤
        E.sc.τ / 8 := by
  classical
  obtain ⟨c₁, h₁⟩ := w481474.v377980 (L := L)
  obtain ⟨c₂, h₂⟩ := w641658 (L := L)
  obtain ⟨c₃, h₃⟩ := w753741 (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (by omega)
  have w463963 : E.v364617 c₂ := hE.mono (by omega)
  have w530396 : E.v364617 c₃ := hE.mono (by omega)
  obtain ⟨-, w910240, -, -⟩ := h₂ E w463963 F
  have w126441 : ∀ i, E.v886155 F.m (2 * F.r) (F.w397086 i) := by
    intro i
    cases i with
    | none => exact w910240 F.q (by simp)
    | some _ => exact w910240 F.q₁ (by simp)
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hr : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
    have h2 := F.w032480
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (2 : ℝ) * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hZ2 (by linarith)
    push_cast
    linarith
  obtain ⟨-, -, -, w001524⟩ := w180326 F
  obtain ⟨w220291, hXs, w427468⟩ := h₁ E w371426 F.m (2 * F.r) F.w397086 F.w110366 hr w126441 w001524
  obtain ⟨hW, hWr⟩ := w481474.w104478 E (w818103 (Fin F.M)) w220291 (Or.inr rfl) hXs
  have key : ∀ i ω, E.v163401 (2 * F.r) (fun ω => ∑ j, w818103 (Fin F.M) i j • w220291 j ω) ω =
      E.w943211 (w818103 (Fin F.M)) (2 * F.r) w220291 i ω := fun i ω => congrFun (hWr (2 * F.r) hr i) ω
  have hτ : 0 ≤ E.sc.τ / 32 := (v724198.w814336 _).trans (w427468 none)
  refine ⟨fun i ω => ∑ j, w818103 (Fin F.M) i j • w220291 j ω, hW, fun i => ?_, fun j => ?_⟩
  · beta_reduce
    simp only [key]
    cases i with
    | none =>
      simp only [w541197]
      linarith [w427468 none]
    | some k =>
      simp only [w157275]
      refine (v724198.w268309 (B := fun ω => E.v163401 (2 * F.r) (w220291 none) ω ≠ E.v163401 (2 * F.r) (F.w110366 none) ω)
        (C := fun ω => E.v163401 (2 * F.r) (w220291 (some k)) ω ≠ E.v163401 (2 * F.r) (F.w110366 (some k)) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        push_neg at h1 h2
        exact h3 (by rw [h1, h2])
      · linarith [w427468 none, w427468 (some k)]
  · beta_reduce
    simp only [key, w157275]
    have hq₁ : F.q₁ * E.Υ ≤ F.q := by
      rw [F.q₁_eq]
      exact Nat.div_mul_le_self _ _
    have hU : w369767 (fun o => (F.X o, F.w220291 j o)) := by
      let f : (w778835 E.w.D F.q × (Fin F.M → w778835 E.w.D F.q₁)) →+ (w778835 E.w.D F.q × w778835 E.w.D F.q₁) :=
        AddMonoidHom.prodMap (AddMonoidHom.id _) (Pi.evalAddMonoidHom (fun _ => w778835 E.w.D F.q₁) j)
      have hs : Function.Surjective f := fun x => ⟨(x.1, fun _ => x.2), rfl⟩
      exact w369767.comp F.w405995 (w904530 f hs)
    have w069565 := (h₃ E w530396 (2 * F.r) F.q F.q₁ F.X (F.w220291 j) hU hq₁).2
    have w347809 : v780494 (fun ω => E.v163401 (2 * F.r) (w220291 none) ω ≠ E.v163401 (2 * F.r) F.X ω) ≤ E.sc.τ / 32 := w427468 none
    have w789047 : v780494 (fun ω => E.v163401 (2 * F.r) (w220291 (some j)) ω ≠ E.v163401 (2 * F.r) (F.w220291 j) ω) ≤ E.sc.τ / 32 :=
      w427468 (some j)
    have hC : v780494 (fun ω => E.v163401 (2 * F.r) (w220291 none) ω ≠ E.v163401 (2 * F.r) F.X ω ∨
        E.v163401 (2 * F.r) (w220291 (some j)) ω ≠ E.v163401 (2 * F.r) (F.w220291 j) ω) ≤ E.sc.τ / 32 + E.sc.τ / 32 := by
      refine (v724198.w268309 (B := fun ω => E.v163401 (2 * F.r) (w220291 none) ω ≠ E.v163401 (2 * F.r) F.X ω)
        (C := fun ω => E.v163401 (2 * F.r) (w220291 (some j)) ω ≠ E.v163401 (2 * F.r) (F.w220291 j) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        rcases h3 with h3 | h3
        · exact h1 h3
        · exact h2 h3
      · linarith
    refine (v724198.w268309 (B := fun ω => E.v163401 (2 * F.r) (E.w947723 F.X (F.w220291 j)) ω ≠
        E.v163401 (2 * F.r) F.X ω + E.v163401 (2 * F.r) (F.w220291 j) ω)
        (C := fun ω => E.v163401 (2 * F.r) (w220291 none) ω ≠ E.v163401 (2 * F.r) F.X ω ∨
          E.v163401 (2 * F.r) (w220291 (some j)) ω ≠ E.v163401 (2 * F.r) (F.w220291 j) ω) ?_).trans ?_
    · intro ω h1 h2 h3
      push_neg at h1 h2
      apply h3
      rw [h1, h2.1, h2.2]
    · linarith

end w920300.w541013.w975569

end
