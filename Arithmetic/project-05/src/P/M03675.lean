module

public import P.M87171

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w157387
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : w913560} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → w453644} {z : ρ → ℕ → ℝ}

theorem w812689 (h : R.v490046 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.v322820 (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.v490046 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (w913560.w189246 h α f hf ⟨1, w913560.w045432.mono' hs.v746011 (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, w913560.w508728.eventually_gt_atTop 0] with i hi w513829
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ w513829, ← Real.exp_log w513829, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem w355265 (h : R.v490046 V z) {α γ : ρ} (w713276 : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.v490046 (update V α (V α + V γ)) z :=
  w812689 h α (fun _ x => x γ) (fun _ _ _ e => e γ w713276.symm) (h.w905906 γ) hle

theorem w590687 (W : w678855 R) (h : w678855.w889322 R V) {α γ : ρ} (w713276 : α ≠ γ)
    (hs : ∃ s, R.v322820 (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, w499190 (fun j => b (α, j)) l ≤ w499190 (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.w941383 V α γ 1 1 b w713276 h.1 h.2 (w913560.w058786 1) (w913560.w058786 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure w991617 (R : w913560) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  w577127 : α ≠ p
  w345471 : α ≠ q
  w832785 : α ≠ γ
  w837989 : p ≠ q
  w015134 : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem w245233 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (w913560.w508728.eventually_ge_atTop 1).mono fun _ w513829 => Real.log_nonneg w513829

theorem w762782 {x y w : ℕ → ℝ} (hy : R.w300071 y) (hw : R.w300071 w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.w300071 x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem w991617.w692352 (s : w991617 R u z α p q γ) (h : R.v490046 V z) : R.w300071 fun i => z p i + Real.log (u i) := by
  refine w762782 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, w245233] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem w991617.w278090 (s : w991617 R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, w245233] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem w991617.w905906 (s : w991617 R u z α p q γ) (hu : (v921748.inf u).v364617 R) (h : R.v490046 V z) :
    R.v322820 (w220534 u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.w837989, absurd e.symm s.w837989, rfl]⟩
  have w140197 : R.w206550 (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → w453644) (z p) (z q) Empty.elim u :=
    { w024166 := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      w037897 := s.pair.mono fun _ h => h.1
      w619415 := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      w412954 := h.2.1 q
      size := s.w692352 h }
  exact w140197.w093031 ()

theorem w991617.w958769 (s : w991617 R u z α p q γ) (hu : (v921748.inf u).v364617 R) (h : R.v490046 V z) :
    R.v490046 (update V α (V α + (w220534 u • V p + V q))) z :=
  w812689 h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.w577127.symm, e q s.w345471.symm])
    (s.w905906 hu h) s.top

variable {a b c : ℕ → ℕ} (W : w370565 R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem w497250 (hn : 0 < R.n) (hu : (v921748.inf u).v364617 R) (s : w991617 R u z α p q γ) (h : R.v490046 V z)
    (hpq : w004246 (fun j => w (p, j)) fun j => w (q, j)) (w070626 : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (w220534 u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.w958769 hu h
  have w694462 := W.w995138 hn hu (hu.2.2 u rfl) h s.w837989 s.pair (s.w692352 h) w hpq
  have back := W.w995138 hn hu (hu.2.2 u rfl) h' s.w837989 s.pair (s.w692352 h) w hpq
  have w002935 : w678855.w889322 R (update V p (w220534 u • V p + V q)) := by
    have := (w678855.w889322.w845256 h).w381272 s.w837989 (β := w220534 u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.w905906 hu h⟩
    simpa only [one_smul] using this
  have flat := w590687 W.tow678855 w002935 s.w577127 (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.w577127] using h'.w905906 α⟩ fun l => by simp only [w070626, le_refl]
  simp only [v921748.v489398, update_of_ne s.w577127.symm, update_of_ne s.w345471.symm] at w694462 back
  rw [update_self, update_of_ne s.w577127, update_comm s.w577127.symm] at flat
  rw [← back, flat, w694462]

theorem w342002 (hn : 0 < R.n) (hu : (v921748.inf u).v364617 R) (s : w991617 R u z α p q γ) (h : R.v490046 V z)
    (hpq : w004246 (fun j => w (p, j)) fun j => w (q, j)) (w070626 : ∀ j, w (α, j) = w (p, j))
    (w236468 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → w453644}, R.v490046 V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    w590687 W.tow678855 (.w845256 h') s.w015134
      ⟨_, by simpa only [update_self] using (w355265 h' s.w015134 s.low).w905906 q⟩ fun l => by simp only [w236468, le_refl]
  have h' := w355265 h s.w832785 s.w278090
  rw [← w497250 W hn hu s h' hpq w070626, ← low (s.w958769 hu h'), ← low h,
    ← w497250 W hn hu s (w355265 h s.w015134 s.low) hpq w070626]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.w577127.symm, update_of_ne s.w345471.symm, update_of_ne s.w832785.symm,
    update_of_ne s.w345471, update_of_ne s.w837989, update_comm s.w345471]
  congr 1
  abel

end w357961.w075803.w157387
