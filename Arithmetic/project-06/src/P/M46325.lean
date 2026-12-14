import P.M18618
import P.M84837
import P.M77512

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803
open w439130.E (v936915 w931289 w932892 w060389 w395727 v949032 w403694 w635305 w155230 w667539)
open w439130.E.w816080 (v987712)

namespace w932280

variable {𝒜 : Type}

def w074871 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → v936915) (t : Finset 𝒜) : 𝒜 → v936915 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem w232231 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → v936915) : w074871 f Z ∅ = Z := by
  funext α ω
  simp [w074871]

theorem w835045 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → v936915) :
    w074871 f Z Finset.univ = v987712 (fun v => v + f v) Z := by
  funext α ω
  simp [w074871, v987712]

theorem w816905 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (w029106 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → v936915) (t : Finset 𝒜) (ω : w131897) {β : 𝒜} (hβ : β ∉ s) : w074871 f Z t β ω = Z β ω := by
  simp [w074871, w029106 _ β hβ]

theorem w795162 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (w596599 : ∀ α, DependsOn (fun v => f v α) sᶜ) (w029106 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → v936915) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    w074871 f Z (insert a t) = Function.update (w074871 f Z t) a
      (fun ω => w074871 f Z t a ω + f (fun β => w074871 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => w074871 f Z t β ω) a = f (fun β => Z β ω) a :=
    w596599 a fun β hβ => w816905 w029106 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [w074871, ha]
  · simp [w074871, h]

theorem w816082 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (w596599 : ∀ α, DependsOn (fun v => f v α) sᶜ) (w029106 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (w596599 a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [w029106 v a ha, w029106 w a ha]

theorem w234122 [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : w155230) {Z : 𝒜 → v936915} {z : 𝒜 → ℝ} {x : ℝ}
    (w512847 : w931289 Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (w596599 : ∀ α, DependsOn (fun v => f v α) sᶜ) (w029106 : ∀ v, ∀ α ∉ s, f v α = 0)
    (w046396 : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : w931289 (w074871 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [w232231] using w512847
  | insert a t ha ih =>
    have h := hAdd (w074871 f Z t) z _ ih a (fun v => f v a)
      (w816082 w596599 w029106 a) (Real.exp (z a - x)) fun v w573381 => w046396 v w573381 a
    rw [← w795162 w596599 w029106 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem w205747 {p : ℕ} (hp : 0 < p) {w794754 : ℝ} (h : Real.log p ≤ w794754) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * w794754) := by
  have h1 : (p : ℝ) ≤ Real.exp w794754 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem w590359 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end w932280

open w932280 in
theorem w295218 : w619251 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, w208019, w597254, -, -, -, -, -, -, -, -, -, -, -,
    -, -, w188876⟩ := w439130.E.w730737
  intro 𝒜 _ _ Z z x w512847
  refine ⟨fun {A} {n} S hx => ?_, fun s f w596599 w029106 w046396 => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := w208019 Z z 0 w512847 (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : v949032 Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.w794754 - x)) := by
      unfold v949032 at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact w590359 hx (w205747 hp (S.hP P hP).2 n)
    exact w597254 _ Z _ w512847.1 hR'
  · obtain ⟨g, hg⟩ := w188876 Z _ z 0 _ w512847 (w234122 hAdd w512847 w596599 w029106 w046396 Finset.univ)
    refine ⟨g, ?_⟩
    rw [w835045] at hg
    unfold w932892 at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end w439130.w906888.w682013
