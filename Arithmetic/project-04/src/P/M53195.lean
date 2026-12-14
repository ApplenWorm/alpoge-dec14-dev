import P.M89480
import P.M19154
import P.M54753
import P.M86051
set_option autoImplicit false
noncomputable section
namespace w803620.w725252
open GT w955610 w740347.w196953.J Set

theorem w701277 {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) (D : σ → Derivation k K K) (w : τ → K) :
    w707046 D (w ∘ ε.symm) = w707046 (D ∘ ε) w := by
  unfold w707046
  rw [← Matrix.det_submatrix_equiv_self ε]
  congr 1
  ext a b
  simp

theorem w868614 : w803620.w068642 := by
  intro w676138 fn w236842 k K _ _ _ _ ac fg
  obtain ⟨N, ξ, hξ⟩ := w083519 fg
  obtain ⟨n, y, hy⟩ := w763032 fg
  obtain ⟨D, hD, -⟩ := (w676138 k K fg (Fin n) y hy).1
  choose m₀ hm using w236842
  obtain ⟨m, le⟩ : ∃ m, ∀ d ≤ n, m₀ d ≤ m := ⟨(Finset.range (n + 1)).sup m₀, fun d h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨δ, δ0, c₀, r, μ, hμ⟩ := fn k K fg (Fin n) y D hD (Fin N) ξ
  refine ⟨Submodule.span k {(δ ^ (m + 2 * n * m + 1))⁻¹} * (Submodule.span k (insert 1 (range y)) ^ (c₀ * (m + 2 * n * m + 1)) * v657442 k μ),
    (Submodule.fg_span_singleton _).mul (((Submodule.fg_span ((finite_range y).insert 1)).pow _).mul (w346913 μ)), fun W gt => ?_⟩
  obtain ⟨w213160, d, z, D₀, -, -, hz, du, -⟩ := id gt
  obtain ⟨l, s, sub, hs⟩ := w580646 ξ hξ W
  have w148793 := w398686 hz hs
  have e := w074208 hy w148793
  obtain ⟨ε⟩ : Nonempty (Fin d ⊕ Fin l ≃ Fin n) := ⟨finSumFinEquiv.trans (finCongr e)⟩
  have w085608 : w387038 z D₀ := ⟨w213160, hz, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have f1 : w387038 (y ∘ ε) (D ∘ ε) := ⟨fg, hy.comp_equiv ε, fun a b => (hD.dual (ε a) (ε b)).trans (by simp)⟩
  obtain ⟨⟨D', f2, -⟩, w750784⟩ := w676138 k K fg _ _ w148793
  obtain ⟨J, w847787, ch⟩ : ∃ J : K, J ≠ 0 ∧ ∀ u, w707046 (D ∘ ε) u = J * w707046 D' u := ⟨_, (w750784 _ _ f1).1, (w750784 _ _ f1).2 D' f2⟩
  refine ⟨_, Submodule.span_le.2 ?_, v343061 W (v703907 D₀ m) (hm d m (le d (by omega)) k W z D₀ w281695 gt hz du) (pow_ne_zero m w847787)⟩
  rintro _ ⟨g, hg, rfl⟩
  have G : w161820 D m (fun O => ht ξ O ^ (2 * n * m)) ((g : K) * J ^ m) := fun O o => by
    obtain ⟨a, ha, u, hu, eg⟩ : ∃ a : W, algebraMap W K a ∈ O ∧ ∃ u : Fin d → W, (∀ i, algebraMap W K (u i) ∈ O) ∧ g = a * w707046 D₀ u ^ m := by
      rcases w695254.w271831 O o.1 (algebraMap W K) with h | h
      · exact ⟨g, h g, z, fun i => h _, by rw [w707046, du, Matrix.det_one, one_pow, mul_one]⟩
      · obtain ⟨a, u, e⟩ := hg _ h fun c => o.2 c
        exact ⟨a, a.2, fun i => u i, fun i => (u i).2, e⟩
    have hb : ∀ j, O.valuation (s j) ≤ ht ξ O := fun j => (w647261 s O j).trans (w942054 sub)
    choose v w573381 c hc hd using fun j => w725252.v308409 (k := k) O (s j) (w017923 ξ O) (hb j)
    have b : w707046 D' (Sum.elim (algebraMap W K ∘ u) v) = algebraMap W K (w707046 D₀ u) * ∏ j, c j :=
      w683382 (algebraMap W K) _ _ c (fun i j => (w085608.v929462 f2 (u j)).1 i) (fun i j => (w085608.v929462 f2 (u j)).2 i) fun i j =>
        (hd j (D' (.inr i))).trans (congrArg (c j * ·) ((f2.dual (.inr i) (.inr j)).trans (by simp)))
    have m1 : ∀ o, Sum.elim (algebraMap W K ∘ u) v o ∈ O := Sum.forall.2 ⟨hu, w573381⟩
    have e1 : (g : K) = algebraMap W K a * algebraMap W K (w707046 D₀ u) ^ m := by
      rw [← map_pow, ← map_mul, ← eg]
      rfl
    refine ⟨Sum.elim (algebraMap W K ∘ u) v ∘ ε.symm, fun i => m1 _, ?_⟩
    rw [w701277, ch, b, e1]
    exact w596958 O c (w017923 ξ O) hc (by omega) ha _ J
  have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := k) (δ ^ (m + 2 * n * m + 1))⁻¹) (hμ m _ _ G)
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ δ0)] at this
end w803620.w725252
