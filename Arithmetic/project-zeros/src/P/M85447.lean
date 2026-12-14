module

public import P.M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w618544

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem w333056 (g : w328301) (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : w131897 → ∀ α, ZMod (Q α)) (hA : Loc A) :
    g • w922794 (w := w) P ρ₀ A = w922794 (w := w) P ρ₀ (w205776 g A) := by
  unfold w922794
  rw [w497732, w093033, smul_comm, w700113 g hA]
  congr 2
  funext i
  rw [w700113 g (Z := fun o => w242337 i (A o)) (hA.comp (w242337 i))]
  rfl

theorem w292899 {X : Type} [MetricSpace X] [w903466 X] [MulAction w328301 X] [IsIsometricSMul w328301 X] (g : w328301)
    (x : X) (h0 : g • (0 : X) = 0) : w225675 (g • x) = w225675 x := by
  have h := dist_smul g x 0
  rw [h0] at h
  simpa [w225675] using h

theorem w151713 (P : Nat.Primes) (ρ₀ : ℝ≥0) (X : w131897 → ∀ α, ZMod (Q' α)) (A₁ A₂ : w131897 → ∀ α, ZMod (Q α))
    (h₁ : w369767 (v908891 X A₁)) (h₂ : w369767 (v908891 X A₂)) {I I₁ : Finset v642603} (hd : Disjoint I I₁)
    (hI : DependsOn (v908891 X A₁) (I : Set v642603)) (hI₁ : DependsOn A₂ (I₁ : Set v642603)) :
    dist (w922794 (w := w) P ρ₀ A₁) (w922794 (w := w) P ρ₀ A₂) ≤
      Real.sqrt 2 * w225675 (w922794 (w := w) P ρ₀ A₁) := by
  have hA₁ : w369767 A₁ := w369767.snd h₁
  have hA₂ : w369767 A₂ := w369767.snd h₂
  have hL₁ : Loc A₁ := hA₁.1
  obtain ⟨g, hg⟩ := w369767.conj hA₁ hA₂
  set y₁ := w922794 (w := w) P ρ₀ A₁ with hy₁
  set y₂ := w922794 (w := w) P ρ₀ A₂ with hy₂
  have hgy : g • y₁ = y₂ := by rw [hy₁, w333056 g P ρ₀ A₁ hL₁, hg]
  have hn : w225675 y₂ = w225675 y₁ := by rw [← hgy]; exact w292899 g y₁ (w834850 g)
  have hfix : v050344 A₁ y₁ := fun g' hg' => by rw [hy₁, w333056 g' P ρ₀ A₁ hL₁, hg']
  have hind : Indep (v908891 X A₁) A₂ := w188743 hI hI₁ hd
  have hsnd : w704569 A₁ (v908891 X A₁) := fun _ _ h => congrArg Prod.snd h
  have w908846 : ∀ i, w530770 y₁ (w851296 (w.core P).W' fun o => w242337 i (A₂ o)) = 0 := fun i =>
    (w075432 (hind.mono hsnd (fun _ _ h => congrArg (w242337 i) h)) hfix).2
  have hlast : w530770 y₁ (w851296 (w.core P).W' A₂) = 0 := (w075432 (hind.mono hsnd (fun _ _ h => h)) hfix).2
  have hip : 0 ≤ w530770 y₁ y₂ := by
    have e1 := w828581 y₁ (w381257 (Finset.range r) fun i => w851296 (w.core P).W' fun o => w242337 i (A₂ o))
      (ρ₀ • w851296 (w.core P).W' A₂)
    have e2 := w357961.w080701.w667358 y₁ (Finset.range r) fun i => w851296 (w.core P).W' fun o => w242337 i (A₂ o)
    have w694113 : w530770 y₁ (ρ₀ • w851296 (w.core P).W' A₂) = 0 := by
      have := w335579 1 ρ₀ y₁ (w851296 (w.core P).W' A₂)
      rw [one_smul, hlast] at this
      simpa using this
    have w033666 : ∑ i ∈ Finset.range r, w530770 y₁ (w851296 (w.core P).W' fun o => w242337 i (A₂ o)) = 0 :=
      Finset.sum_eq_zero fun i _ => w908846 i
    have w574061 : y₂ = (w381257 (Finset.range r) fun i => w851296 (w.core P).W' fun o => w242337 i (A₂ o)) ⊞₂
      ρ₀ • w851296 (w.core P).W' A₂ := rfl
    rw [w574061]
    linarith
  have w469865 := v758105 y₁ y₂
  have hsq : dist y₁ y₂ ^ 2 ≤ (Real.sqrt 2 * w225675 y₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), w469865, hn]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (w603083 _))).2

end w920300.v173046.w618544
