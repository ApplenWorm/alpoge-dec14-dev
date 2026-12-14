module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

structure w566519 where
  β : ℝ
  η : ℝ
  K : ℕ
  w751549 : 0 < β
  w890138 : 0 < η
  w551512 : η ≤ 1 / 50

namespace w566519

def w158275 (g : w566519) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end w566519

structure v088177 (g : w566519) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  w438614 : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace v088177
variable {g : w566519} (s : v088177 g)

def w321324 : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.w158275 i).indicator 1 μ else 0

def w870903 (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.w158275 i).indicator 1 μ

def w454197 (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.w158275 i).indicator 1 μ

def w098372 (hi : ℝ) : Prop := ∀ i < g.K, s.φ i ≠ 0 → s.f i ≠ 0 → g.β * Real.exp ((i + 1) * g.η) ≤ hi

end v088177

structure w816080 where
  ω : v052466
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  w694196 : ω.v804745 lo Y
  w098468 : 1 ≤ n
  w746105 : n * Real.log Y ≤ T
  w487912 : 100 ≤ T
  w935568 : T ≤ G
  w126749 : 0 < e
  w174030 : e ≤ 1 / T
  w282656 : 0 < τ
  w840497 : τ ≤ (e / T) ^ 4
  w659948 : (G / e) ^ 20 ≤ ω.Λ

def w386538 (c : ℕ) (sc : w816080) (g : w566519) (T' : ℝ) : Prop :=
  (g.K : ℝ) ≤ T' ∧ Real.exp (g.K * g.η) ≤ T' ∧ T' ^ c ≤ g.β ∧ (g.β * T') ^ c ≤ sc.lo ∧
    (g.β * T') ^ c ≤ sc.ω.Λ ∧ sc.lo = (⌊sc.lo⌋₊ : ℝ) ∧ sc.ω.v820467 ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ sc.Y ≤ 2 * sc.lo

def w111917 (c : ℕ) (sc : w816080) (g : w566519) : Prop := (sc.e ≤ (sc.T ^ c)⁻¹ ∧ g.β⁻¹ ≤ sc.τ) ∧ w386538 c sc g sc.T

structure v298554 (g : w566519) (L : ℕ) where
  w785716 : ℕ → ℕ
  anti : Antitone w785716
  flat : ∀ i < L, w785716 i = w785716 0
  zero : ∀ i, g.K ≤ i → w785716 i = 0

namespace v298554
variable {g : w566519} {L : ℕ} (t : v298554 g L)

def n : ℕ := t.w785716 0

def w721853 (i : ℕ) : ℕ := t.w785716 i - t.w785716 (i + L)

def w024352 (μ : ℝ) : ℝ :=
  if μ ≤ g.β then (t.w785716 0 : ℝ) else ∑ i ∈ Finset.range g.K, (t.w785716 i : ℝ) * (g.w158275 i).indicator 1 μ

def w114037 (iA : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range iA, if m < t.w721853 i then (g.w158275 i).indicator 1 μ else 0

end v298554

def w566519.w771401 (g : w566519) (i₀ i₁ : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  if m = 0 then ∑ i ∈ Finset.Ico i₀ i₁, (g.w158275 i).indicator 1 μ else 0

namespace w178017
variable (w : w178017)

structure w514595 (sc : w816080) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.w223076 sc.ω q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  w321324 : w849085 sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * sc.Y ^ sc.n ≤ sc.τ * q
  w221366 : Real.log q ≤ sc.T

theorem w514595.v746314 {sc sc' : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ) (w046396 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.w514595 sc' q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ w046396 ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.w321324, J.le_one, J.supp, w046396,
    J.w221366.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy.mono hG hG, hd.trans he⟩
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

variable {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def v377735 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α)) (X : ∀ α, w131897 → ZMod (q α)) : w.A.M.F :=
  w381257 Finset.univ fun α => (J α).Y (X α)

def w839363 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, w131897 → ZMod (q α), w369767 (fun ω α => X α ω) →
    w.v090508 (w.v377735 J X) R D (ε * Real.sqrt (Fintype.card σ))

def w937997 (sc : w816080) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → ℤ) (x : w.A.M.F) : Prop :=
  x.v463997 = 0 ∧ w.v090508 x sc.G sc.G sc.e ∧ sc.ω.w953472 (1 / 10) fun P =>
    ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) →
      (∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (V α) ω) ≤ sc.τ) →
      dist (w.A.w420401 P x) (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E α)) ≤ sc.e

end w178017

end w883580
