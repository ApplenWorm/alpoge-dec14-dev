module

public import P.M22798
public import P.M37800

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w572200 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : w354910 L} (hc : 1 ≤ c)
    (ha : w733139 w sc c B m a) (hq : w668408 w sc m q) (hq' : w668408 w sc m q') {X : w131897 → w778835 w.D q}
    {X' : w131897 → w778835 w.D q'} {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (hXZ : w369767 (v908891 X Z)) (hX' : w369767 X')
    (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0} (w994966 : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (w568087 : Δ → 𝓞 L)
    (h : v780494 (fun o => w.w623945 1 X' o ≠ ε * w.w623945 1 X o + w568087 (Z o)) ≤ sc.τ / 8) :
    dist (R.w293067 a q' X' ⊞₂ s • w851296 w.W Z) (R.w293067 a q X ⊞₂ s • w851296 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hX, -, w731490⟩ := w250976.1 hXZ
  have w512847 : Loc Z := w731490.2.1
  obtain ⟨hm1, hmn, g, ⟨-, -, w875379, w916902⟩, -, w408410⟩ := id ha
  have hn : (w816080.depth sc m).n = m := w816080.w495889 hm1 hmn
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hc1 : 1 ≤ w.w809109 := w110546.trans w.w284840
  have w251034 : w.w809109 ≤ (w816080.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans w916902
  have w660186 : w.w231743 (w816080.depth sc m).ω := w875379.2.1
  have hν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.w487912]
  have hx' := R.w973593 (ν := Unit) m (fun _ => a) (fun _ => q') (fun _ => X') (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  have hx := R.w973593 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have key := w647649.w699238 w w251034 w660186
    (fun i => by rw [hn]; simpa using (w408410 i.2).1) hs (fun i μ => by simpa using w994966 i.2 0 μ) hx' hx w512847 hH
    (fun _ => ε) (fun _ => hε) (fun _ => w568087) (fun _ => h) (fun P hP => by
      have hSp : P ∈ w.w467740 := w660186 hP
      obtain ⟨hb, w158248⟩ := w647649.w949957 w hc ha hq hP
      have w828439 : (P : ℕ) ^ (w816080.depth sc m).n ≤ q := by rw [hn]; exact w158248
      have hb' : (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (w816080.depth sc m).n : ℕ) / q ≤ 7 / 8 * sc.τ := by
        rw [hn]; exact hb
      obtain ⟨E₀, w636585, w503743⟩ := w883580.Field.v690086.w564933.w632481 w hSp _ w828439 hX w512847 w731490
      exact ⟨E₀, ⟨w636585.1, fun α σ => (w636585.2 α σ).trans hb'⟩, w503743⟩)
  simp only [Finset.univ_unique, w068635, one_smul] at key
  exact key

theorem w511651 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) (hq' : w668408 w sc m q') {X : w131897 → w778835 w.D q} {X' : w131897 → w778835 w.D q'} {Δ : Type}
    [Fintype Δ] {Z : w131897 → Δ} (hXZ : w369767 (v908891 X Z)) (hX' : w369767 X') (hH : H Z ≤ sc.T ^ 2) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (w568087 : Δ → 𝓞 L)
    (h : v780494 (fun o => w.w623945 1 X' o ≠ ε * w.w623945 1 X o + w568087 (Z o)) ≤ sc.τ / 8) :
    dist (R.w293067 a q' X' ⊞₂ w851296 w.W Z) (R.w293067 a q X ⊞₂ w851296 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, g, -, -, w408410⟩ := id ha
  have key := w572200 R hc ha hq hq' hXZ hX' hH (s := 1) (fun τ k μ => (w408410 τ).2.2 k μ) le_rfl
    ε hε w568087 h
  simpa only [one_smul] using key

theorem w851863 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) (hq' : w668408 w sc m q') {X : w131897 → w778835 w.D q} {X' : w131897 → w778835 w.D q'} {Δ : Type}
    [Fintype Δ] {Z : w131897 → Δ} (hXZ : w369767 (v908891 X Z)) (hX' : w369767 X') (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0}
    (w994966 : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (w568087 : Δ → 𝓞 L)
    (h : v780494 (fun o => w.w623945 1 X' o ≠ ε * w.w623945 1 X o + w568087 (Z o)) ≤ sc.τ / 8) :
    dist (R.w293067 a q' X' ⊞₂ s • w851296 w.W Z) (R.w293067 a q X ⊞₂ s • w851296 w.W Z) ≤ 3 * (sc.e * sc.T ^ 2) := by
  have key := w572200 R hc ha hq hq' hXZ hX' hH w994966 hs ε hε w568087 h
  have h0 : 0 ≤ sc.e * sc.T ^ 2 := mul_nonneg sc.w126749.le (sq_nonneg _)
  linarith

theorem w632276 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → w354910 L} (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, w733139 w sc c B m (a i))
    (hq : ∀ i, w668408 w sc m (q i)) (hq' : ∀ i, w668408 w sc m (q' i)) {X : ∀ i, w131897 → w778835 w.D (q i)}
    {X' : ∀ i, w131897 → w778835 w.D (q' i)} {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (hXZ : w369767 (v908891 (fun o i => X i o) Z)) (hX' : ∀ i, w369767 (X' i)) (hH : H Z ≤ sc.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε i = k) (w568087 : ν → Δ → 𝓞 L)
    (h : ∀ i, v780494 (fun o => w.w623945 1 (X' i) o ≠ ε i * w.w623945 1 (X i) o + w568087 i (Z o)) ≤ sc.τ / 8) :
    dist ((w381257 Finset.univ fun i => R.w293067 (a i) (q' i) (X' i)) ⊞₂ w851296 w.W Z)
      ((w381257 Finset.univ fun i => R.w293067 (a i) (q i) (X i)) ⊞₂ w851296 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨w404303, -, w731490⟩ := w250976.1 hXZ
  have w512847 : Loc Z := w731490.2.1
  have hX : ∀ i, w369767 (X i) := (w834876.1 w404303).1
  rcases isEmpty_or_nonempty ν with w221587 | ⟨⟨i₀⟩⟩
  · have hb : (w381257 Finset.univ fun i => R.w293067 (a i) (q' i) (X' i)) =
        w381257 Finset.univ fun i => R.w293067 (a i) (q i) (X i) := w660159 fun i _ => isEmptyElim i
    rw [hb, dist_self]
    exact mul_nonneg sc.w126749.le (sq_nonneg _)
  obtain ⟨hm1, hmn, g, ⟨-, -, w875379, w916902⟩, -, -⟩ := id (ha i₀)
  have hn : (w816080.depth sc m).n = m := w816080.w495889 hm1 hmn
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hc1 : 1 ≤ w.w809109 := w110546.trans w.w284840
  have w251034 : w.w809109 ≤ (w816080.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans w916902
  have w660186 : w.w231743 (w816080.depth sc m).ω := w875379.2.1
  have hx' := R.w973593 m a q' X' (fun _ => 1) hν ha hq' hX' (fun _ => le_rfl)
  have hx := R.w973593 m a q X (fun _ => 1) hν ha hq hX (fun _ => le_rfl)
  have key := w647649.w699238 w w251034 w660186 (ϱ := 1)
    (fun i => by
      obtain ⟨-, -, g', -, -, w408410⟩ := id (ha i.1)
      rw [hn]; simpa using (w408410 i.2).1) le_rfl
    (fun i μ => by
      obtain ⟨-, -, g', -, -, w408410⟩ := id (ha i.1)
      simpa using (w408410 i.2).2.2 0 μ) hx' hx w512847 hH ε hε w568087 h
    (fun P hP => by
      have hSp : P ∈ w.w467740 := w660186 hP
      have w828439 : ∀ α, (P : ℕ) ^ (w816080.depth sc m).n ≤ q α := fun α => by
        rw [hn]; exact (w647649.w949957 w hc (ha α) (hq α) hP).2
      have hb' : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (w816080.depth sc m).n : ℕ) / q α ≤ 7 / 8 * sc.τ :=
        fun α => by rw [hn]; exact (w647649.w949957 w hc (ha α) (hq α) hP).1
      exact w647649.w123270 w hSp _ w828439 w404303 w512847 w731490 hb')
  simp only [one_smul] at key
  exact key

end w920300.v476373
