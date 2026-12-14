module
public import P.M11735

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace w194402
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} {w382319 : w823327 T ω f} {B : w490216 T ω f}

theorem w401153 (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ w176785 w382319 B ι, ∀ S' ∈ w176785 w382319 B ι,
    w382319.Q.rel S S' = ⨆ φ : ℕ, w382319.Q.rel (S ⊔ S' ⊔ w144581 w382319 (φ : ℝ) ((w382319.w619113 B).pow ι))
      (S' ⊔ w144581 w382319 (φ : ℝ) ((w382319.w619113 B).pow ι)) := by
  intro S hS S' hS'
  have key : ∀ φ : ℕ, T.rel (w382319.J ι S ⊔ w382319.J ι S' ⊔ T.w857491 (φ : ℝ) (T.o.pow (ι × D)))
      (w382319.J ι S' ⊔ T.w857491 (φ : ℝ) (T.o.pow (ι × D))) =
      T.rel (w382319.J ι (S ⊔ S' ⊔ w144581 w382319 (φ : ℝ) ((w382319.w619113 B).pow ι)))
        (w382319.J ι (S' ⊔ w144581 w382319 (φ : ℝ) ((w382319.w619113 B).pow ι))) := by
    intro φ
    have hu : B.w231743 (T.w857491 (φ : ℝ) (B.u ι)) := w490216.w231743.w857491 B B.w206807 (w490216.w601464 B) _
    rw [w382319.w013170, w382319.w013170, w382319.w013170, w838581, B.w103770]
    simp only [← sup_assoc]
    exact B.w658667 (w490216.w231743.v479243 B (w490216.w231743.v479243 B hS.2 hS'.2) hu)
      (w490216.w231743.v479243 B hS'.2 hu) _
  rw [w382319.v557380 hf S S', T.w317171 (w382319.J ι S) hS.1 (w382319.J ι S') hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ => ?_
  rw [w382319.v557380 hf, key φ]

theorem w727293 (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ w164282 w382319 B ι, Tendsto (fun φ : ℝ =>
    w382319.Q.rel A (w144581 w382319 (-φ) ((w382319.w619113 B).pow ι)) + w382319.Q.rel (w144581 w382319 φ ((w382319.w619113 B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hXC : w382319.J ι A ∈ T.C (ι × D) := hA.1.1
  have hXI : B.w231743 (w382319.J ι A) := hA.1.2
  have hZC : w382319.J ι A ⊔ B.u' ι ∈ T.C (ι × D) := (T.C _).sup_mem hXC B.w381319
  have w533373 : w382319.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [v556251.w440715 hZC, ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (w338162 _ _ _)
    rw [T.w644840 (le_sup_right : B.u' ι ≤ w382319.J ι A ⊔ B.u' ι), add_zero]
    exact ne_top_of_le_ne_top hA.2 (w292405 _ le_sup_left)
  have h2 : Tendsto (fun φ : ℝ => T.rel (T.w857491 φ (B.u ι)) (w382319.J ι A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ w533373)
      (fun _ => zero_le) (fun φ => ?_)
    show T.rel (T.w857491 φ (B.u ι)) (w382319.J ι A) ≤ _
    calc T.rel (T.w857491 φ (B.u ι)) (w382319.J ι A)
        = T.rel (T.w857491 φ (B.u ι) ⊔ T.w857491 0 (B.u' ι)) (w382319.J ι A ⊔ T.w857491 0 (B.u' ι)) :=
          (B.w658667 (w490216.w231743.w857491 B B.w206807 (w490216.w601464 B) φ) hXI 0).symm
      _ = T.rel (T.w857491 φ (B.u ι)) (w382319.J ι A ⊔ B.u' ι) := by
          rw [v556251.w033000 B.w381319, w722360 _ le_sup_right]
      _ ≤ T.rel (T.w857491 φ (T.o.pow (ι × D))) (w382319.J ι A ⊔ B.u' ι) := by
          apply w610480
          rw [B.w103770]
          exact le_sup_left
      _ ≤ _ := le_add_self
  have h1 : Tendsto (fun φ : ℝ => T.rel (w382319.J ι A) (T.w857491 (-φ) (B.u ι))) atTop (𝓝 0) := hXI
  have e1 := w382319.w670453 hf (fun _ : ℝ => A) (fun φ : ℝ => w144581 w382319 (-φ) ((w382319.w619113 B).pow ι))
    (by simpa only [w838581] using h1)
  have e2 := w382319.w670453 hf (fun φ : ℝ => w144581 w382319 φ ((w382319.w619113 B).pow ι)) (fun _ : ℝ => A)
    (by simpa only [w838581] using h2)
  simpa only [add_zero] using e1.add e2

end w194402

end w883580.Field
