import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι]
  {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] in
private theorem w964244 (β : w036615 dep) : v929462 K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ : ∃ c, top K τ (G.w036615.v153197 β) = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
  show w473205 K dep τ β (top K τ (G.w036615.v153197 β)) = _
  rw [hc, w473205, hc, Nat.sub_self]
  rfl

omit [Fintype ι] in
private theorem w742644 (u : ℤ) (β : w036615 dep) (w : w529675 K dep → ℤ) :
    w318681 K dep τ u w (.inl (β, 0)) = (∑ k ∈ Finset.range (top K τ (G.w036615.v153197 β)),
      u ^ (top K τ (G.w036615.v153197 β) - (k + 1)) * w (w473205 K dep τ β (k + 1))) + u ^ top K τ (G.w036615.v153197 β) * w (.inr (β, false)) :=
  (if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))).trans (Finset.sum_range_succ' _ _)

section w346616
variable [DecidableEq ι]

private theorem w013198 (y : ι → K.C → ℤ) (v : w529675 K dep × K.C → ℤ) (x : w001217 K dep)
    (c : K.C) :
    w950052 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [w950052, w759218]

private theorem w328340 (y : ι → K.C → ℤ) (v : w529675 K dep × K.C → ℤ)
    (β : w036615 dep) (c : K.C) :
    w950052 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.w036615.v153197 β) c * v (.inr (β, true), ∅) := by
  simp [w950052, w759218]

private theorem w665368 (y : ι → K.C → ℤ) (v : w529675 K dep × K.C → ℤ)
    (β : w036615 dep) (c : K.C) :
    w950052 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [w950052, w759218]

private theorem w708633 (hR : w240415 K dep τ) (z : ι → K.C → ℤ)
    (v : w529675 K dep × K.C → ℤ) :
    w642389 K dep τ z v ∘ Prod.map (v929462 K dep τ) id =
      w093002 K dep z (v ∘ Prod.map (v929462 K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, w642389, w093002, w759218, hR.w999859.eq_iff]
  rfl

private theorem w020037 (u : ℤ) (y : ι → K.C → ℤ) (v : w529675 K dep × K.C → ℤ) (hy : ∀ l I, I ≠ ∅ → y l I = 0) :
    w812860 (w318681 K dep τ u) (w950052 K dep y v) ∘ Prod.map (v929462 K dep τ) id =
      w093002 K dep (fun l I => y l I * u ^ top K τ l) (w812860 (w318681 K dep τ u) v ∘ Prod.map (v929462 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    have hsum : ∀ β' : w036615 dep, ((β', false) : w536022 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, w812860, w093002, w759218, hsum, w964244, w742644,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = ∅
    · simp only [hc, ite_true, w473205, w013198, w328340, v929462, w318681]
      ring
    · simp [hc, w013198, hy _ c hc]
  | true =>
    simp only [Function.comp_apply, Prod.map, id, w812860, w093002, w759218, v929462, w318681, w665368]
    simp

end w346616

theorem w642009 : w958162 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : w240415 K dep τ := hR K dep τ hN hS
  exact ⟨w708633 h, fun y v x c => w013198 y v x c, w020037, fun u β =>
    ⟨fun w => ∑ k ∈ Finset.range (top K τ (G.w036615.v153197 β)), u ^ (top K τ (G.w036615.v153197 β) - (k + 1)) *
      w (β, Fin.ofNat _ (top K τ (G.w036615.v153197 β) - (k + 1))), fun v => w964244 (K := K) (τ := τ) β ▸ w742644 u β v⟩⟩

end w439130.w906888.w682013.v992012
