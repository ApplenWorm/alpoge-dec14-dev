module
public import P.M26065
public import P.M02455
import P.M42432
import P.M80052
import P.M01645
import P.M90789
import P.M50049
import P.M79874
import P.M70893
import P.M13429

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w883580 w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

section Local

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

private theorem w805686 {f : ℝ → ℕ} (hfm : Measurable f) (w044520 : ∀ μ, f μ ≤ n) : w883580.w849085 n (v795985.v777704 f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold v795985.v777704
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold v795985.v777704
    split_ifs <;> simp
  · unfold v795985.v777704
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := w044520 μ
    simp only [v795985.v777704, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem w666406 {f : ℝ → ℕ} (hfm : Measurable f) (w044520 : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ)
    (t : ℝ≥0) : w192414 n (t • v795985.w683893 c f) := fun i => by
  have : (t • v795985.w683893 c f) i = (t * (c i : ℝ≥0)) • v795985.v777704 f := by
    funext j μ
    simp [v795985.w683893, nsmul_eq_mul, mul_assoc]
  rw [this]
  exact w491507 (w805686 hfm w044520) _

private theorem w714823 {q : ℕ} {a : w228079 q} (ha : w192414 n a) (g : w328301) {E : w131897 → Fin (q + 1) → ZMod (p ^ n)}
    (hE : w369767 E) (u : v617641) : g • w497057 S n a E u = w497057 S n a (w205776 g E) u := by
  cases u with
  | none => exact (w883580.Cone.w339247 S (fun i => ha _)).eqv g E hE
  | some w => exact (w883580.Cone.w339247 S ha).eqv g _ (w137077.w954222 hE _)

private theorem w346030 {ϖ : ℝ≥0} {f : ℝ → ℕ} (hfm : Measurable f) (w044520 : ∀ μ, f μ ≤ n) (m k : ℕ) :
    Eqv (v795985.v475459 S n ϖ m k f) := by
  intro g E hE
  have hT₁ := w666406 hfm w044520 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := w666406 hfm w044520 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold v795985.v475459
  rw [smul_comm g ϖ⁻¹, w862898]
  refine congrArg (fun z => ϖ⁻¹ • v812354 p (v795985.w592841 p) z (v617641.v500975 p (some 0))) (funext fun v => ?_)
  unfold v795985.w741632
  split_ifs
  · exact w714823 S hT₃ g hE _
  · exact w714823 S hT₁ g hE _
  · exact w714823 S hT₁ g hE _

end Local

theorem w190630 (g : w566519) {f : ℕ → ℕ} {n : ℕ} (w044520 : ∀ i, f i ≤ n) (μ : ℝ) : w710799 g f μ ≤ n := by
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.w158275 i → μ ∈ g.w158275 j → i = j := by
    intro i j μ hi hj
    by_contra w713276
    rcases Nat.lt_or_gt_of_ne w713276 with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.w751549.le
        · exact g.w890138.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.w751549.le
        · exact g.w890138.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  unfold w710799
  by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.w158275 i
  · obtain ⟨i, w838541, hμ⟩ := hex
    rw [Finset.sum_eq_single_of_mem i w838541 fun j _ hji => if_neg fun w257032 => hji (hdisj j i μ w257032 hμ)]
    rw [if_pos hμ]
    exact w044520 i
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
    exact Nat.zero_le _

theorem w556148 (g : w566519) (f : ℕ → ℕ) : Measurable (w710799 g f) := by
  unfold w710799
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem w456076 {w : w883580.w178017} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : w566519) {f : ℕ → ℕ} (w044520 : ∀ i, f i ≤ n)
    (P : Nat.Primes) : Eqv (w967363 (w := w) n ϖ m k g f P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [w967363, dif_pos h]
    exact w346030 (w.sys P h) (w556148 g f) (w190630 g w044520) m k γ _ (w505723 hE)
  · simp only [w967363, dif_neg h]
    exact w834850 γ

theorem w624780 {w : w883580.w178017} (n m : ℕ) (hmn : m ≤ n) (g : w566519) (i₀ kl w202795 : ℕ) (P : Nat.Primes) :
    Eqv (fun E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => if h : 7 ≤ (P : ℕ) then
      w883580.Cone.v896483 (w.sys P h) n (fun i => (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else (0 : (w.core P).W'.M.F)) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [dif_pos h]
    exact (w883580.Cone.w339247 (w.sys P h) fun i => w491507 (w172477 g hmn i₀ kl w202795 _) _).eqv γ _
      (w505723 hE)
  · simp only [dif_neg h]
    exact w834850 γ

end w920300.v359527.w664613
