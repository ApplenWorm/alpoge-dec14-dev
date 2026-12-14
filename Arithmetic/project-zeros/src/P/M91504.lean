module

public import P.M80458
public import P.M31659
public import P.M03134
public import P.M41504
public import P.M80649
public import P.M99667

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w170708 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q), E.w323743 m a q → w369767 X →
      w682062 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.w293067 a q X) :=
  w920300.w192360.w170708

theorem w033484 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → w354910 L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, w131897 → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) → (∀ i, w369767 (X i)) → (∀ j, w369767 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.v970510 ((w381257 Finset.univ fun i => s i • E.ℛ.w293067 (a i) (q i) (X i)) ⊞₂
        w381257 Finset.univ fun j => t j • w851296 E.w.W (Y j)) :=
  w920300.w192360.w033484

theorem w909278 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      E.w295295 X →
      dist (E.S.v040221 (E.w158919 a q X)) (w381257 Finset.univ fun i => E.v153280 (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ :=
  w920300.w192360.w909278

theorem w166078 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      E.w295295 X → ∀ n : E.S.X, E.S.w907786 n = 0 → dist n v887503.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.w293067 (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.w158919 a q X) n :=
  w920300.w192360.w166078

theorem v815277 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q) {Γ : Type} [Fintype Γ] (T' : w131897 → Γ)
      (z v : E.w.W.M.F), E.w323743 m a q → w369767 (fun ω => (X ω, T' ω)) → v050344 T' z → v050344 T' v → E.v970510 z →
      E.v970510 v → w530770 (E.S.v040221 (E.ℛ.w293067 a q X ⊞₂ z)) (E.S.v040221 v) ≤ w530770 (E.S.v040221 z) (E.S.v040221 v) + (E.Z ^ k)⁻¹ :=
  w920300.w192360.v815277

theorem w339574 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q) {Γ : Type} [Fintype Γ] (T' : w131897 → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.w323743 m a q → w369767 (fun ω => (X ω, T' ω)) → v050344 T' z → v050344 T' v →
      z.v463997 = 0 → w225675 z ≤ E.Z ^ κ → w682062 E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      w530770 (E.S.v040221 (E.ℛ.w293067 a q X ⊞₂ z)) v ≤ w530770 (E.S.v040221 z) v + w225675 v * (E.Z ^ k)⁻¹ :=
  w920300.w192360.w339574

theorem w722392 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → w354910 L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, w131897 → w778835 E.w.D (q i))
      (X' : ∀ i, w131897 → w778835 E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.w323743 m (a i) (q i)) → (∀ i, E.w323743 m (a i) (q' i)) → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, E.v886155 m r (q' i)) → E.w295295 X → E.w295295 X' →
      (∀ i, v780494 (fun o => E.v163401 r (X i) o ≠ E.v163401 r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 a q' X')) ≤ (E.Z ^ k)⁻¹ :=
  w920300.w192360.w722392

theorem w328791.mono {E : w541013 L} {m m' r r' : ℕ} {δ δ' : ℝ} {a : w354910 L} (hm : m ≤ m') (hr : r ≤ r')
    (hδ : δ ≤ δ') (h : E.w328791 m r δ a) : E.w328791 m' r' δ' a := by
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    have w713276 : E.sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := E.sc.ω.w654244
      rw [hS, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨P, hP⟩ := w713276
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.w899016 P hP
    linarith [(E.sc.w694196 P hP).2]
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have w910240 : ∀ q, E.v886155 m' r' q → E.v886155 m r q := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hm) (by positivity)
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right hP1 hr) le_rfl
  have hres : ∀ {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897),
      E.v163401 r X o = fun j => ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r)) (E.v163401 r' X o j) := by
    intro q X o
    funext j
    simp [w541013.v163401, w909024]
  intro q q' _ _ X X' hq hq' hX hX' hpr
  refine le_trans ?_ hδ
  refine h q q' X X' (w910240 q hq) (w910240 q' hq') hX hX' (le_trans ?_ hpr)
  unfold v780494
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro heq
  apply ho
  rw [hres X o, hres X' o, heq]

end w920300.w541013

end
