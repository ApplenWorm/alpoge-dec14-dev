module

public import P.M77164

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w163986
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open v287062

theorem w415697 {G : Type} [Group G] {M N : w322504.{0} K} {a : w696799 G M} {b : w696799 G N} {i j : w024512 a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := v747052.Hom.ext h
  rfl

theorem w999856 (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, w030636 p m (l n) := by
  have dense : Dense {l : ℝ≥0 | w030636 p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((w238115 (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem w700077 {σ : w342987 K p} {Y P γ δ} (hY : σ.v753664 Y γ) (hP : σ.v753664 P δ) (hc : v874542 Y P) (hu : P.w775541)
    (h : w970258 (σ.B.w740982 γ) (σ.B.w740982 δ)) : w970258 Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (w603083 _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = w938749 Y P ^ 2
  rw [σ.w235344 hY, ← σ.B.w027139 σ.S.tgt.one, h.eq, w621962 h.compat, w621962 hc, (hY.w133764.v670676 hP.w133764 hc).2,
    hY.w133764.1, hP.w133764.1, w202324.w392085, w202324.w392085, w305770, w305770]

structure Over (σ τ : w342987 K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.w386463 E.i
  w740982 : ∀ γ, τ.B.w740982 γ = (σ.B.w740982 γ).w386463 E.i'
theorem w801483 (σ : w342987 K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.w448779 σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.w994966 {σ τ : w342987 K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.v753664 Y γ) :
    τ.v753664 (Y.w386463 E.i) γ :=
  ⟨h.X ▸ (w592739 E.i).2 hY.compat, h.w740982 γ ▸ E.w619630 hY.w133764⟩

theorem w650244 (s : ℕ → w342987 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : w342987 K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : v287062 (s n).S.src.a), (Y.w386463 (E n).i).w386463 (L (n + 1)).i = Y.w386463 (L n).i := by
  obtain ⟨T, L, hL⟩ := w811712 (fun n => (s n).S) E
  have src : ∀ n (Y : v287062 (s n).S.src.a), (Y.w386463 (E n).i).w386463 (L (n + 1)).i = Y.w386463 (L n).i := fun n Y =>
    congrArg Y.w386463 (w415697 (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : v287062 (s n).S.tgt.a), (Y.w386463 (E n).i').w386463 (L (n + 1)).i' = Y.w386463 (L n).i' := fun n Y =>
    congrArg Y.w386463 (w415697 (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact w801483 _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.w740982, (h n).w740982, tgt]⟩

end w357961.w080701.w163986
