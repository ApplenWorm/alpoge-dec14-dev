module

public import P.M44901
public import P.M38826
public import P.M52190

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w816080.depth (sc : w816080) (m : ℕ) : w816080 where
  ω := sc.ω
  n := max 1 (min m sc.n)
  T := sc.T
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := le_max_left _ _
  w746105 := by
    rcases le_or_gt 0 (Real.log sc.Y) with h | h
    · calc ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ (sc.n : ℝ) * Real.log sc.Y := by
            apply mul_le_mul_of_nonneg_right _ h
            exact_mod_cast max_le sc.w098468 (min_le_right _ _)
        _ ≤ sc.T := sc.w746105
    · have h0 : ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      linarith [sc.w487912]
  w487912 := sc.w487912
  w935568 := sc.w935568
  w126749 := sc.w126749
  w174030 := sc.w174030
  w282656 := sc.w282656
  w840497 := sc.w840497
  w659948 := sc.w659948

theorem w816080.w495889 {sc : w816080} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ sc.n) : (w816080.depth sc m).n = m := by
  show max 1 (min m sc.n) = m
  rw [min_eq_left h2, max_eq_right h1]

theorem w816080.w543995 (sc : w816080) (m : ℕ) :
    (w816080.depth sc m).ω = sc.ω ∧ (w816080.depth sc m).T = sc.T ∧ (w816080.depth sc m).e = sc.e ∧
      (w816080.depth sc m).τ = sc.τ ∧ (w816080.depth sc m).G = sc.G ∧ (w816080.depth sc m).lo = sc.lo ∧
      (w816080.depth sc m).Y = sc.Y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev w354910 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0

def w354910.w662836 (g : w566519) (m : ℕ) (a : w354910 L) : Prop :=
  ∀ τ, w849085 m (a τ) ∧ g.w616240 (a τ) ∧ ∀ k μ, a τ k μ ≤ 1

def w979548 (m : ℕ) (a a' : w354910 L) : ℝ := ∑ τ, w081091 m (a τ) (a' τ)

def w850857 (m : ℕ) (a : w354910 L) : ℝ := ∑ τ, w604244 m (a τ)

def w060503 (m : ℕ) (a a' : w354910 L) : ℝ := w979548 m a a + w979548 m a' a' - 2 * w979548 m a a'

def w733139 (w : v690086.w178017 L) (sc : w816080) (c : ℕ) (B : ℝ) (m : ℕ) (a : w354910 L) : Prop :=
  1 ≤ m ∧ m ≤ sc.n ∧ ∃ g : w566519, w.w451918 c sc g ∧ g.β * sc.T ≤ B ∧ w354910.w662836 g m a

def w668408 (w : v690086.w178017 L) (sc : w816080) (m q : ℕ) : Prop :=
  sc.Y ^ m * sc.lo ≤ q ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

structure v476373 (w : v690086.w178017 L) (sc : w816080) (c : ℕ) (B : ℝ) where
  w293067 : w354910 L → (q : ℕ) → [NeZero q] → (w131897 → w778835 w.D q) → w.W.M.F
  eqv : ∀ {m q : ℕ} [NeZero q] {a : w354910 L}, w733139 w sc c B m a → w668408 w sc m q → Eqv (w293067 a q)
  w252960 : ∀ {m q : ℕ} [NeZero q] {a : w354910 L} (X : w131897 → w778835 w.D q), w733139 w sc c B m a → w668408 w sc m q →
    w369767 X → w521195 (w293067 a q X)
  fix : ∀ {m q : ℕ} [NeZero q] {a : w354910 L} (X : w131897 → w778835 w.D q), w733139 w sc c B m a → w668408 w sc m q →
    w369767 X → v050344 X (w293067 a q X)
  approx : ∀ {m q : ℕ} [NeZero q] {a : w354910 L} (X : w131897 → w778835 w.D q), w733139 w sc c B m a → w668408 w sc m q →
    w369767 X → w.v090508 (w293067 a q X) sc.G sc.G (sc.e / sc.T ^ 2)
  zero : ∀ (q : ℕ) [NeZero q] (X : w131897 → w778835 w.D q), w293067 0 q X = 0
  w973593 : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, w131897 → w778835 w.D (q i)) (κ : ν → ℝ≥0), (Fintype.card ν : ℝ) ≤ sc.T →
    (∀ i, w733139 w sc c B m (a i)) → (∀ i, w668408 w sc m (q i)) → (∀ i, w369767 (X i)) → (∀ i, κ i ≤ 1) →
    w.w937997 (w816080.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.w623945 1 (X i))
      (w381257 Finset.univ fun i => κ i • w293067 (a i) (q i) (X i))

end w920300
