module

public import P.M60266
public import P.M23067
public import P.M24057
public import P.M07095

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w767634

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383 w920300.w047857 w920300.Filter

section Classes

variable {Γ β : Type} [Fintype Γ]

def w661496 (f : Γ → β) (x : Γ) : Finset Γ :=
  @Finset.filter Γ (fun y => f y = f x) (fun _ => Classical.propDecidable _) Finset.univ

theorem w175725 (f : Γ → β) (a b : Γ) : w661496 f a = w661496 f b ↔ f a = f b := by
  constructor
  · intro h
    have ha : a ∈ w661496 f a := by simp [w661496]
    rw [h] at ha
    simpa [w661496] using ha
  · intro h
    ext y
    simp [w661496, h]

end Classes

variable {w : w883580.w178017}

theorem w688009 {Γ β : Type} [Fintype Γ] (f : Γ → β) (X : w131897 → Γ) :
    w851296 w.A.tow058570 (fun o => w661496 f (X o)) = w851296 w.A.tow058570 (fun o => f (X o)) := by
  have hk : Setoid.ker (fun o => w661496 f (X o)) = Setoid.ker (fun o => f (X o)) :=
    Setoid.ext fun a b => w175725 f (X a) (X b)
  unfold w851296
  rw [hk]

theorem w954858 {Y : Type} [MetricSpace Y] [w903466 Y] [v767560 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w883580.w175431.w156876 _ _).trans (add_le_add le_rfl ih)

theorem w409153 {Θ : Type} {Z : w131897 → Θ} (w512847 : Loc Z) {σ : ℝ} (hσ : 0 ≤ σ) (hH : H Z ≤ σ ^ 2) :
    w225675 (w851296 w.A.tow058570 Z) ≤ σ := by
  have h2 := w761826 (W := w.A.tow058570) w512847
  have h0 : 0 ≤ w225675 (w851296 w.A.tow058570 Z) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  nlinarith

section w662055

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def w328132 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) : Γ → Finset Γ :=
  w661496 fun x => w694338 v i (T x)

theorem w983256 (v : v617641) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : w694338 v j x = w694338 v j y) : w694338 v i x = w694338 v i y := by
  funext p
  exact congrFun h (p.1, ⟨p.2.1, le_trans p.2.2 hij⟩)

theorem w217672 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {X : w131897 → Γ} (hX : Loc X) :
    Loc fun o => w328132 v T i (X o) := by
  obtain ⟨I, hI⟩ := hX
  refine ⟨I, fun x y hxy => ?_⟩
  show w328132 v T i (X x) = w328132 v T i (X y)
  rw [hI hxy]

theorem w435675 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {σ : ℝ}
    (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) (X : w131897 → Γ) (hX : w369767 X) :
    H (fun o => w328132 v T i (X o)) ≤ σ ^ 2 := by
  have h1 : H (fun o => w328132 v T i (X o)) ≤ H X :=
    w899499 hX.1 fun ω ω' h => by simp only [h]
  rw [w369767.H hX] at h1
  exact h1.trans hH

def v273582 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) : ℕ → w889322 w Γ
  | 0 => v477383.v665726
  | k + 1 => w062687 1 (w328132 v T k) (v273582 v T k)

theorem w880129 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) (hX : w369767 X) (k : ℕ) :
    (v273582 (w := w) v T k).Y X =
      w381257 (Finset.range k) fun i => w851296 w.A.tow058570 fun o => w328132 v T i (X o) := by
  obtain ⟨𝒦, w209780, hmem⟩ := w920300.v173046.w798822.w017083 (w := w) X hX (w328132 v T) (by
    intro i j hij a b hab
    simp only [w328132, w175725] at hab ⊢
    exact w983256 v hij hab)
  induction k with
  | zero =>
    show (0 : w.A.M.F) = _
    rw [Finset.range_zero, w368836.w715694]
  | succ k ih =>
    rw [w368836.w447227 w209780 (fun i _ => hmem i), ← ih]
    show (v273582 (w := w) v T k).Y X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => w328132 v T k (X o)) = _
    rw [one_smul]

theorem w436710 (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) :
    (v211162 (w := w) m v T).Y X =
      w381257 (Finset.range m) fun i => w851296 w.A.tow058570 fun o => w328132 v T i (X o) := by
  show w184575 (w := w) v T X = _
  unfold w184575
  congr 1
  funext i
  exact (w688009 (w := w) (fun x => w694338 v i (T x)) X).symm

theorem w399890 {S S₁ δ σ : ℝ} (hr : w142918 S S₁ δ) (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {a b : ℝ}
    (ha : a = 20 * σ * (1 + Real.log (σ / δ)) + 1) (hb : b = S₁ ^ 6 * Real.log S) (ha0 : 0 ≤ a)
    (w055743 : 0 ≤ b) (k : ℕ) (hk : k * a ≤ S₁) (w777486 : k * b ≤ S / 10 ^ 9) :
    v542217 (v273582 (w := w) v T k) (k * a) (k * b) (k * (3 * δ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    intro X _
    exact ⟨0, IsRat.v665726 w.w727006, by simp [v273582, v477383.v665726]⟩
  | succ k ih =>
    have hk' : (k : ℝ) * a ≤ S₁ := le_trans (by push_cast at hk ⊢; nlinarith) hk
    have w131320 : (k : ℝ) * b ≤ S / 10 ^ 9 := le_trans (by push_cast at w777486 ⊢; nlinarith) w777486
    have h1 : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by
      have := hr.w890057
      simp only [NNReal.coe_one]
      linarith
    have step := w927296 hr 1 h1 (w328132 v T k) hσ w249129 (w435675 v T k hH) hk' w131320 (ih hk' w131320)
    refine w975957 step (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · rw [ha]; push_cast; ring
    · rw [hb]; push_cast; ring
    · push_cast; ring

theorem w714962 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : w883580.w178017) {Γ Φ : Type} [Fintype Γ] {m : ℕ} {S S₁ δ : ℝ},
    w142918 S S₁ δ → ∀ (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) (σ : ℝ), 1 ≤ σ → σ ≤ S₁ →
    Real.log (Fintype.card Γ) ≤ σ ^ 2 →
    C * (m + 1) * σ * (1 + Real.log (σ / δ)) ≤ S₁ →
    C * (m + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 →
    v542217 (v211162 (w := w) m v T) (C * (m + 1) * σ * (1 + Real.log (σ / δ)))
            (C * (m + 1) * S₁ ^ 6 * Real.log S) (C * (m + 1) * δ) ∧
      w117493 (v211162 (w := w) m v T) ≤ m * σ := by
  refine ⟨21, by norm_num, ?_⟩
  intro w Γ Φ _ m S S₁ δ hr v T σ hσ w249129 hH hR hD
  have hS₁ := hr.w890057
  have w522544 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hr.w458423
  have hL : 0 ≤ Real.log (σ / δ) :=
    Real.log_nonneg ((one_le_div w522544).mpr (le_trans hr.w922889 hσ))
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.w414919])
  have w055743 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) w702144
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 20 * σ * (1 + Real.log (σ / δ)) + 1 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by nlinarith
  have ha0 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) + 1 := by positivity
  have w960052 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)) + 1) ≤ 21 * (m + 1) * σ * (1 + Real.log (σ / δ)) := by
    have w671926 : 0 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by positivity
    nlinarith
  have hmb : (m : ℝ) * (S₁ ^ 6 * Real.log S) ≤ 21 * (m + 1) * S₁ ^ 6 * Real.log S := by nlinarith
  have hacc := w399890 (w := w) hr v T hσ w249129 hH rfl rfl ha0 w055743 m (w960052.trans hR) (hmb.trans hD)
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [w436710, ← w880129 (w := w) v T X hX m]
    refine w975957 hacc w960052 hmb ?_ X hX
    nlinarith
  · by_cases hex : ∃ X : w131897 → Γ, w369767 X
    · obtain ⟨X, hX⟩ := hex
      rw [w865476 _ X hX, w436710]
      calc w225675 (w381257 (Finset.range m) fun i => w851296 w.A.tow058570 fun o => w328132 v T i (X o))
          ≤ ∑ i ∈ Finset.range m, w225675 (w851296 w.A.tow058570 fun o => w328132 v T i (X o)) :=
            w954858 _ _
        _ ≤ ∑ _i ∈ Finset.range m, σ := Finset.sum_le_sum fun i _ =>
            w409153 (w217672 v T i hX.1) (by linarith) (w435675 v T i hH X hX)
        _ = m * σ := by simp
    · unfold w117493
      rw [dif_neg hex]
      exact mul_nonneg hm0 (by linarith)

end w662055

end w920300.Base.w767634
