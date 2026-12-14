import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem w074236 (hR : w240415 K dep τ) (β : w036615 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), v153280 K τ (G.w036615.v153197 β) = (i : ℕ) + 1 ∧ v929462 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.w036615.v153197 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.w825512 (G.w036615.v153197 β)).2.1
  unfold v153280 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem w105104 (β : w036615 dep) : v929462 K dep τ (β, true) = .inr (β, true) := rfl

theorem w013198 (y : ι → ℤ) (v : w529675 K dep → ℤ) (x : w001217 K dep) : w950052 K dep y v (.inl x) = v (.inl x) := by
  simp [w950052, w628006]

theorem w328340 (y : ι → ℤ) (v : w529675 K dep → ℤ) (β : w036615 dep) :
    w950052 K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.w036615.v153197 β) * v (.inr (β, true)) := by
  simp [w950052, w628006]

theorem w708633 (hR : w240415 K dep τ) (z : ι → ℤ) (v : w529675 K dep → ℤ) :
    w642389 K dep τ z v ∘ v929462 K dep τ = G.v099498 dep z (v ∘ v929462 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : w036615 dep, v929462 K dep τ (b, false) = v929462 K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.w999859 h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, w642389, w628006, hinj, G.v099498, smul_eq_mul]
    simp [w105104]
  · have w713276 : ∀ b : w036615 dep, v929462 K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := w074236 hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, w642389, w628006, G.v099498, w105104]
    simp [w713276]

theorem w020037 (hR : w240415 K dep τ) (u : ℤ) (y : ι → ℤ) (v : w529675 K dep → ℤ) :
    w318681 K dep τ u (w950052 K dep y v) ∘ v929462 K dep τ =
      G.v099498 dep (fun l => y l * u ^ v153280 K τ l) (w318681 K dep τ u v ∘ v929462 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, w227885, hb⟩ := w074236 hR β
    simp only [Function.comp_apply, G.v099498, smul_eq_mul, hb, w105104, w318681, w227885, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', w473205, w013198, w328340, Nat.sub_zero]
    ring
  · simp [w105104, w318681, w950052, w628006, G.v099498]

theorem w817924 (hR : w240415 K dep τ) (u : ℤ) (β : w036615 dep) :
    ∃ f : (w001217 K dep → ℤ) → ℤ, ∀ v, w318681 K dep τ u v (v929462 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ v153280 K τ (G.w036615.v153197 β) * v (.inr (β, false)) := by
  obtain ⟨i, w227885, hb⟩ := w074236 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, w318681, w227885, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', w473205, Nat.sub_zero, Function.comp_apply]

theorem w642009 : w958162 := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : w240415 K dep τ := hR K dep τ hN hS
  exact ⟨w708633 h, w013198, w020037 h, w817924 h⟩

end w439130.E.w816080
