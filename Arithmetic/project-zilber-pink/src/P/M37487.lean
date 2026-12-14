import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι]
  {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w074236 (hR : w240415 K dep τ) (β : w036615 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), v153280 K τ (G.w036615.v153197 β) = (i : ℕ) + 1 ∧
      v929462 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.w036615.v153197 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.w825512 (G.w036615.v153197 β)).2.1
  unfold v153280 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem w742644 (u : ℤ) (β : w036615 dep) {i : Fin (K.Q ^ 13 + 1)}
    (w227885 : v153280 K τ (G.w036615.v153197 β) = (i : ℕ) + 1) (hb : v929462 K dep τ (β, false) = .inl (β, i))
    (w : w529675 K dep → ℤ) :
    w318681 K dep τ u w (v929462 K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (w473205 K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, w318681, w227885, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [w473205, Nat.sub_zero]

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

private theorem w020037 (hR : w240415 K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : w529675 K dep × K.C → ℤ) :
    w038678 (w318681 K dep τ u) (w950052 K dep y v) ∘ Prod.map (v929462 K dep τ) id =
      w093002 K dep (fun l I => y l I * u ^ v153280 K τ l)
        (w038678 (w318681 K dep τ u) v ∘ Prod.map (v929462 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, w227885, hb⟩ := w074236 hR β
    have hsum : ∀ β' : w036615 dep, ((β', false) : w536022 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, w038678, w093002, w759218, hsum]
    rw [w742644 u β w227885 hb, w742644 u β w227885 hb]
    simp only [w473205, w013198, w328340, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, w227885]
    simp only [v929462, w318681]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, w038678, w093002, w759218, v929462, w318681, w665368]
    simp

end w346616

private theorem w817924 (hR : w240415 K dep τ) (u : ℤ) (β : w036615 dep) :
    ∃ f : (w001217 K dep → ℤ) → ℤ, ∀ v, w318681 K dep τ u v (v929462 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ v153280 K τ (G.w036615.v153197 β) * v (.inr (β, false)) := by
  obtain ⟨i, w227885, hb⟩ := w074236 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [w742644 u β w227885 hb, w227885]
  rfl

theorem w642009 : w958162 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : w240415 K dep τ := hR K dep τ hN hS
  exact ⟨w708633 h, fun y v x c => w013198 y v x c, w020037 h,
    w817924 h⟩

end w439130.w906888.w682013.v992012
