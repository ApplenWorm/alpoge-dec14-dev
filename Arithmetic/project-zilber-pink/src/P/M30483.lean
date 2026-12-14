module
public import P.M33057
public import P.M24752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

structure w514595 (sc : w816080) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.w223076 sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  w131364 : w.w231743 sc.ω
  w321324 : w849085 sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q
  w221366 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

theorem w514595.v746314 {sc sc' : w816080} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y)
    (hT : sc.T ≤ sc'.T) (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ)
    (w046396 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.w514595 sc' β q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ w046396 ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.w252960, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.w131364, J.w321324, J.le_one, J.supp,
    w046396, J.w221366.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hG⟩, hd.trans he⟩
  · have h := J.names X hX
    unfold w851305 v052466.w953472 at h ⊢
    classical
    refine le_trans ?_ (h.trans he)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
    · intro P _ _
      exact sc.ω.nonneg P

variable {sc : w816080} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def v377735 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc β (q α) (a α)) (X : ∀ α, w131897 → w778835 w.D (q α)) :
    w.W.M.F :=
  w381257 Finset.univ fun α => (J α).Y (X α)

def w839363 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc β (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, w131897 → w778835 w.D (q α), w369767 (fun o α => X α o) →
    w.v090508 (w.v377735 J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
def w356504 {ν : Type} [Fintype ν] (P : Nat.Primes) (n : ℕ) (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (V : ν → w131897 → 𝓞 L) : Prop :=
  w369767 (fun o i => E i o) ∧ ∀ α τ', v780494 (fun o => E (α, τ') o ≠ w.w293067 P n (τ' • V α o)) ≤ ε

open Classical in
def w937997 {ν : Type} [Fintype ν] (sc : w816080) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → w131897 → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.v463997 = 0 ∧ w.v090508 x sc.G sc.G sc.e ∧ sc.ω.w953472 (1 / 10) fun P =>
    ∀ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n), w.w356504 P sc.n sc.τ E V →
      dist (w.v040221 P x) (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) ≤ sc.e

end w178017

end w883580.Field.v690086
