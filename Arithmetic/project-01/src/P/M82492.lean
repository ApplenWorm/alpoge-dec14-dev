import P.M21442
import P.M64239
import P.M86430
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

theorem v048733 [IsAlgClosed k] [Algebra k Ω] (E : IntermediateField k Ω) [PerfectField E] (y : ι → Ω) (n : ℕ)
    (hn : v159054 k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), w001567 E y' = w001567 E y → w082618 O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b :=
  w801913.v048733 E y n hn

variable [IsAlgClosed k] [CharZero k]

theorem w187355 [Algebra k Ω] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0) (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d)
    [FiniteDimensional (adjoin k (v343061 a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → w874281 O (φ ∘ a) = w874281 O a ^ d * O.valuation g) :
    ∃ (T : w911996 k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (v343061 q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.v987712 q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ w874281 O a ^ r :=
  w390718 φ a ha g hg d hd h

namespace w911996
variable (S : w911996 k) [Algebra k Ω]
theorem w050328 : S.w733139 := fun p hp h => absurd (Nat.cast_eq_zero.1 h) hp.ne_zero

theorem w105633 {y : S.ι → Ω} (hy : S.v893965 y) (φ : S.w397363 y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.v987712 y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (v343061 y) : Set Ω))
    (hst : ∀ a : S.w397363 y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ w001567 k (Sum.elim y q) ∧ v159054 k (s : Set Ω) + 1 = Q.T.n ∧
      v159054 k (v343061 q) + 1 = Q.T.n ∧ ∀ a ∈ v343061 q, IsAlgebraic (adjoin k (s : Set Ω)) a :=
  w288298.w105633 S hy φ hφ s hs hst

theorem w497078 [IsAlgClosed Ω] (w : ℕ → S.ι → Ω) (hw : ∀ u, S.w662836 (w u) ∧ w u ≠ 0 ∧ S.v987712 (w (u + 1)) = w u)
    (w532567 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → w418408 {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ w418408 s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (w592256 : ∀ u ∈ s, v159054 (E u) (v343061 (w u)) = m)
    (w005232 : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (v343061 (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, w418408 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ w418408 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ w001567 k (Sum.elim (w u) q) ∧ (∀ a ∈ v343061 q, IsAlgebraic (E u) a) ∧ (S.v893965 (w u) → v343061 q ⊆ E u) :=
  w288298.w497078 S w hw w532567 s hs E m β w592256 w005232 hb hle
end w911996

namespace Quot
variable {S : w911996 k} (Q : Quot S)
theorem v379560 {x : S.ι → k} (hx : S.v527894 x) : ∃ (A : Finset (ℕ × (Q.T.ι → k))) (n₀ : ℕ), (∀ p ∈ A, Q.T.v527894 p.2) ∧
    ∀ n ≥ n₀, ∀ q : Q.T.ι → k, q ≠ 0 → Q.D ≤ w001567 k (Sum.elim (S.v987712^[n] x) q) →
      ∃ p ∈ A, ∃ (j : ℕ) (c : k), n = p.1 + Q.b * j ∧ q = c • Q.T.v987712^[j] p.2 :=
  v675595.v379560 Q hx

theorem v048733 : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), w001567 k (Sum.elim y q) = Q.D → S.v445937 D → D ∉ C → w082618 O y D →
    (∃ a ∈ adjoin k (v343061 q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      w972657 O (S.w397363 y) (adjoin k (v343061 q)) ∧ w972657 O (adjoin k (v343061 q)) (S.w397363 y) :=
  w801913.w751869 Q

end Quot

end
end w955610
