module
public import P.M23836
public import P.M89056
public import P.M47972
public import P.M58996

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017)

theorem w178017.w358116 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    (w350689 : ∀ m μ, a m μ ≤ 1) {E E' : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (w745764 : w369767 E') {τ₀ T : ℝ}
    (hτ : v780494 (fun ω => E ω ≠ E' ω) ≤ τ₀) (w242663 : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.v439092 P n a E) (w.v439092 P n a E') ≤ 4 * w176568 τ₀ T := by
  unfold w178017.v439092
  split_ifs with h7
  · rw [(w.core P).w188693.dist_eq]
    have hm := Cone.w575372 (w.sys P h7) ha (ϱ := 1) (fun μ _ => w350689 0 μ) hE w745764
    have w820612 : Loc fun ω => E ω - E' ω := by
      obtain ⟨I, hI⟩ := hE.1
      obtain ⟨I', hI'⟩ := w745764.1
      refine ⟨I ∪ I', fun x y hxy => ?_⟩
      have h1 := hI fun i hi => hxy i (by simp [hi])
      have h2 := hI' fun i hi => hxy i (by simp [hi])
      show E x - E' x = E y - E' y
      rw [h1, h2]
    have hpr : (v780494 fun ω => E ω - E' ω ≠ 0) = v780494 fun ω => E ω ≠ E' ω := by
      congr 1
      funext ω
      exact propext sub_ne_zero
    have hF := w304879 w820612 (0 : ZMod ((P : ℕ) ^ n))
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    have w452736 : 0 ≤ v780494 fun ω => E ω ≠ E' ω := measureReal_nonneg
    have hb : Real.binEntropy (v780494 fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨w452736, by linarith⟩ ⟨w452736.trans hτ, by linarith⟩ hτ
    have w463900 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (v780494 fun ω => E ω ≠ E' ω) * (n * Real.log P) ≤ τ₀ * T :=
      mul_le_mul hτ hT w463900 (w452736.trans hτ)
    calc dist (w255659 (w.sys P h7) n a E) (w255659 (w.sys P h7) n a E')
        ≤ 4 * ((1 : ℝ≥0) : ℝ) * √(H fun ω => E ω - E' ω) := hm
      _ ≤ 4 * w176568 τ₀ T := by
        rw [NNReal.coe_one, mul_one, w176568]
        gcongr
        linarith
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem w178017.w851305.w124723 {ω : v052466} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (w350689 : ∀ m μ, a m μ ≤ 1)
    {q : ℕ} [NeZero q] {X : w131897 → ZMod q} {x : w.A.M.F} {e τ τ' ε T : ℝ} (h : w.w851305 ω n a X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : w131897 → ZMod ((P : ℕ) ^ n), w239044 τ E (w136914 X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.w851305 ω n a X x (e + 4 * w176568 (τ + τ') T) τ' ε := by
  unfold w178017.w851305 at h ⊢
  refine v052466.w953472.mono ω h le_rfl fun P hP hQ E' w745764 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.w358116 P ha w350689 hE.w405995 w745764.w405995 (hE.w652197 w745764) hτ (hT P hP)
  calc dist (w.A.w420401 P x) (w.v439092 P n a E')
      ≤ dist (w.A.w420401 P x) (w.v439092 P n a E) + dist (w.v439092 P n a E) (w.v439092 P n a E') := dist_triangle _ _ _
    _ ≤ e + 4 * w176568 (τ + τ') T := add_le_add (hQ E hE) hd

end w883580
