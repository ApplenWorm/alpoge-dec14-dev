module

public import P.M23699
public import P.M74690
public import P.M30961
public import P.M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w917003

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v193216.w774468
  w920300.v173046.w770605

variable {w : w883580.w178017}

section w623087

variable {Γ : Type} [Fintype Γ]

theorem w773520 {y y' : w889322 w Γ} {e : ℝ} (h : w623087 y y' e) : w623087 y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

theorem w503970 {y y' y'' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e) (h' : w623087 y' y'' e') :
    w623087 y y'' (e + e') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem w922032 {y y' : w889322 w Γ} (h : ∀ X, w369767 X → y.Y X = y'.Y X) : w623087 y y' 0 :=
  fun X hX => by rw [h X hX, dist_self]

theorem w258680 {t t' : ℕ → w889322 w Γ} (h : ∀ i, w623087 (t i) (t' i) 0) (n : ℕ) :
    w623087 (v113546 t n) (v113546 t' n) 0 := by
  induction n with
  | zero => exact w922032 fun _ _ => rfl
  | succ n ih =>
    have := w623087.add ih (h n)
    rw [add_zero] at this
    exact this

end w623087

theorem w715882 {Γ Δ Δ' : Type} (X : w131897 → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    w851296 w.A.tow058570 (fun o => f (X o)) = w851296 w.A.tow058570 (fun o => f' (X o)) := by
  unfold w851296
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem w502178 {m : ℕ} (Z : Fin (m + 1) → ℤ) : w786356 (0 : ℤ) Z = Z := by
  funext i
  simp only [w786356, w846005, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp h)]
      simp
    · have : (l : ℕ) - i ≠ 0 := by
        have := Fin.lt_def.mp h
        omega
      rw [zero_pow this]
      simp
  · simp

section w289150

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem w771821 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) {ι : Type} (s : ι → Φ × Fin (r + 1))
    {w223361 : Type} (ψ : Γ → w223361) (g : w223361 → ι → ℤ) (hg : ∀ γ j, w927692 v (T γ) (s j) = g (ψ γ) j)
    {τ H : ℝ} (w242663 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        w061942 v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ))
    (hH : Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        w061942 v T p.1 p.2).card) ≤ H) :
    Le (w637814 v T) (w223211 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j))
      (w223211 1 ψ : w889322 w Γ) (2 * w001460 τ H) := by
  refine ⟨w952977 v T, fun A X w611673 => ?_⟩
  simp only [w885705, one_smul]
  exact w920300.v193216.w779465.w490728 (w952977 v T)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j)) ψ (w061942 v T)
    (fun e u x j => x j + ((u (s j) - g e j : ℤ) : ZMod (q (s j))))
    (fun e u x y hxy => funext fun j => by simpa using congrFun hxy j)
    (fun a d => by
      funext j
      simp only [w637814, w177996, w061942, Pi.add_apply, Pi.sub_apply]
      rw [← hg]
      push_cast
      ring)
    0 _ (fun a d => Finset.mem_image_of_mem _ (Finset.mem_univ (a, d))) w242663 hτ hH A X w611673

def w429065 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) (q q' : Φ × Fin (r + 1) → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (τ H : ℝ) : Prop :=
  0 ≤ τ ∧
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        w061942 v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ) ∧
    Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        w061942 v T p.1 p.2).card) ≤ H

theorem w456178 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) {Θ : ℕ → Type}
    (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i) (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ)
    (hg : ∀ i x, w694338 v i x = g i (h i x)) {τ H : ℝ} (hR : w429065 v T q q' τ H) :
    Le (w637814 v T)
      (v113546 (fun i => w223211 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w242337 i p.2) r)
      (v113546 (fun i => w223211 1 fun γ => h i (T γ)) r : w889322 w Γ) (r * (2 * w001460 τ H)) := by
  have := w544287 (w952977 v T) r fun i _ =>
    w771821 (w := w) v T (fun j : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (j.1, j.2.1))
      (fun γ => h i (T γ)) (g i) (fun γ j => by rw [← hg]; rfl) hR.1 hR.2.1 hR.2.2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem w925194 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) (ρ₀ : ℝ≥0) {τ H : ℝ}
    (hR : w429065 v T q q' τ H) :
    Le (w637814 v T) (w223211 ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      (w223211 ρ₀ T : w889322 w Γ) (ρ₀ * (2 * w001460 τ H)) := by
  have h1 := w196144 (w771821 (w := w) v T (q := q) (q' := q') (fun j => j) T
    (fun e j => w927692 v e j) (fun _ _ => rfl) hR.1 hR.2.1 hR.2.2) ρ₀
  have h2 := w958393 (w257263 h1 (w922032 (y' := w223211 ρ₀
    fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2) fun X _ => by
      simp only [w889322.smul, w885705, one_smul]))
    (w922032 (y' := w223211 ρ₀ T) fun X _ => by simp only [w889322.smul, w885705, one_smul])
  simpa using h2

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q' α)] in
theorem w082344 (i : ℕ) (A B : ∀ α, ZMod (q α)) :
    w242337 i A = w242337 i B ↔ w694338 (some 0) i (lift A) = w694338 (some 0) i (lift B) := by
  have e : ∀ C : ∀ α, ZMod (q α), w694338 (some 0) i (lift C) = fun j => ((C (j.1, j.2.1)).val : ℤ) := by
    intro C
    funext j
    change w786356 (0 : ℤ) (fun l => lift C (j.1, l)) j.2 = _
    rw [w502178]
    rfl
  rw [e, e]
  constructor
  · intro hAB
    funext j
    have : A (j.1, j.2.1) = B (j.1, j.2.1) := congrFun hAB j
    rw [this]
  · intro hAB
    funext j
    have := congrFun hAB j
    exact ZMod.val_injective _ (by exact_mod_cast this)

theorem w731537 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    {Θ : ℕ → Type} (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i)
    (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ) (hg : ∀ i x, w694338 v i x = g i (h i x))
    {τ H : ℝ} (hR : w429065 v T q q' τ H) :
    Le (w637814 v T) (w822288 (q' := q') v ρ₀ Y)
      (add (v113546 (fun i => w223211 1 fun γ => h i (T γ)) r) (w223211 ρ₀ T) : w889322 w Γ)
      ((r + ρ₀) * (2 * w001460 τ H)) := by
  have w908846 : ∀ i, w623087 (w := w)
      (w223211 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w242337 i p.2)
      (w223211 1 fun p => w694338 (some 0) i (lift p.2)) 0 := fun i => w922032 fun X _ => by
    simp only [w885705]
    rw [w715882 X _ _ fun a a' => w082344 i a.2 a'.2]
  have hC := w503970 (w258680 w908846 r)
    (w773520 (w654650 r (some 0) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2))
  rw [add_zero] at hC
  have w831488 := w623087.add (w922032 (y := w629133 (q' := q') v Y) fun _ _ => rfl)
    (w623087.add hC (w922032 (y := w223211 ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      fun _ _ => rfl))
  have hL2 : w623087 (add (w629133 (q' := q') v Y) (add (v211162 r (some 0)
      fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2) (w223211 ρ₀ fun p => p.2)))
      (w822288 v ρ₀ Y) 0 := w922032 fun X _ => by
    simp only [add, w889322.w883630, w629133, w889322.v663963, v929462, w822288, w667609, v211162, w184575, w885705]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    exact w715882 X _ _ fun a a' => (w082344 i a.2 a'.2).symm
  have w043364 : w623087 (add (v665726 : w889322 w Γ) (add (v113546 (fun i => w223211 1 fun γ => h i (T γ)) r) (w223211 ρ₀ T)))
      (add (v113546 (fun i => w223211 1 fun γ => h i (T γ)) r) (w223211 ρ₀ T)) 0 :=
    w922032 fun X _ => by simp [add, w889322.w883630, v665726]
  have hle := v637389 (w723150 v T Y) (v637389 (w456178 v T h g hg hR) (w925194 v T ρ₀ hR))
  have := w958393 (w257263 hle (w503970 w831488 hL2)) w043364
  exact w879698 this (le_of_eq (by ring))

end w289150

end w920300.v173046.w917003
