module
public import P.M11735
public import P.M57117

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem w912317 [IsDedekindDomain O] {T : v556251} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (w107972 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal O), w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N)
    {f : ℕ} (B : w490216 T ω f) (hu : w581611 T ω ε B.u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) (hst : w937777 T ω X) (hIn : B.w231743 X) (a : O) (ha : a ≠ 0) :
    w711097 T ω a X = T.w857491 (val a : ℝ) X := by
  have hC : ∀ φ : ℝ, X ⊓ T.w857491 (-φ) (B.u κ) ∈ T.C (κ × D) := fun φ =>
    (T.C _).inf_mem hX (T.w647272 _ _ B.w206807)
  have hS : ∀ φ : ℝ, w937777 T ω (X ⊓ T.w857491 (-φ) (B.u κ)) := fun φ =>
    w655325 (h := hst) (h' := w509531 B.w206807 (B.w050415 κ) _)
  have w890153 : ∀ φ : ℝ, w711097 T ω a (X ⊓ T.w857491 (-φ) (B.u κ)) = T.w857491 (val a : ℝ) (X ⊓ T.w857491 (-φ) (B.u κ)) :=
    fun φ => w433587 T ω hT hε 𝔓 val w107972 hP w316566 hε0 hu _ (hC φ) (hS φ) φ inf_le_right a ha
  have hlim : Tendsto (fun φ : ℝ => T.rel X (X ⊓ T.w857491 (-φ) (B.u κ))) atTop (𝓝 0) :=
    hIn.congr (fun φ => (T.w961613 _ _).symm)
  have w537358 : ∀ φ : ℝ, w711097 T ω a (X ⊓ T.w857491 (-φ) (B.u κ)) ≤ w711097 T ω a X := fun φ =>
    v747052.Sub.v146988 _ inf_le_left
  have w390048 : ∀ φ : ℝ, w711097 T ω a (X ⊓ T.w857491 (-φ) (B.u κ)) ≤ T.w857491 (val a : ℝ) X := fun φ => by
    rw [w890153 φ]
    exact (v556251.w369498 _ (hC φ) hX).2 inf_le_left
  have w593734 : ∀ φ : ℝ, T.rel (w711097 T ω a X) (T.w857491 (val a : ℝ) X) ≤ T.rel X (X ⊓ T.w857491 (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (w711097 T ω a X) (T.w857491 (val a : ℝ) X)
          ≤ T.rel (w711097 T ω a X) (w711097 T ω a (X ⊓ T.w857491 (-φ) (B.u κ)))
            + T.rel (w711097 T ω a (X ⊓ T.w857491 (-φ) (B.u κ))) (T.w857491 (val a : ℝ) X) :=
            w924590.w668624 _ _ _ _
        _ = T.rel (w711097 T ω a X) (w711097 T ω a (X ⊓ T.w857491 (-φ) (B.u κ))) := by
            rw [T.w644840 (w390048 φ), add_zero]
        _ ≤ T.rel X (X ⊓ T.w857491 (-φ) (B.u κ)) := w924590.w112482 _ _ _ _
  have w362322 : ∀ φ : ℝ, T.rel (T.w857491 (val a : ℝ) X) (w711097 T ω a X) ≤ T.rel X (X ⊓ T.w857491 (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (T.w857491 (val a : ℝ) X) (w711097 T ω a X)
          ≤ T.rel (T.w857491 (val a : ℝ) X) (w711097 T ω a (X ⊓ T.w857491 (-φ) (B.u κ)))
            + T.rel (w711097 T ω a (X ⊓ T.w857491 (-φ) (B.u κ))) (w711097 T ω a X) :=
            w924590.w668624 _ _ _ _
        _ = T.rel (T.w857491 (val a : ℝ) X) (T.w857491 (val a : ℝ) (X ⊓ T.w857491 (-φ) (B.u κ))) := by
            rw [T.w644840 (w537358 φ), add_zero, w890153 φ]
        _ = T.rel X (X ⊓ T.w857491 (-φ) (B.u κ)) := v556251.w530617 _ hX (hC φ)
  have h1 : T.rel (w711097 T ω a X) (T.w857491 (val a : ℝ) X) ≤ 0 := ge_of_tendsto' hlim w593734
  have h2 : T.rel (T.w857491 (val a : ℝ) X) (w711097 T ω a X) ≤ 0 := ge_of_tendsto' hlim w362322
  exact le_antisymm (T.strict (le_antisymm h1 bot_le)) (T.strict (le_antisymm h2 bot_le))

end w883580.Field
