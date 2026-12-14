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
theorem w415697 {G : Type} [Group G] {M N : w322504.{0} K} {a : w696799 G M} {b : w696799 G N}
    {i j : w024512 a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
theorem w999856 (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, w030636 p m (l n) := by
  obtain ⟨t, w082701, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    (w238115 (p := p) m) fun x _ => dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n => not_not.1 fun h => Set.mem_iInter₂.1 (w082701 ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem w700077 {σ : w342987 K p} {Y P γ δ} (hY : σ.v753664 Y γ) (hP : σ.v753664 P δ) (hc : v874542 Y P)
    (hu : P.w775541) (h : w970258 (σ.B.w740982 γ) (σ.B.w740982 δ)) : w970258 Y P := by
  have e := hY.w133764.v670676 hP.w133764 hc
  have n : ∀ {Z γ}, σ.v753664 Z γ → w225675 ((σ.B.w740982 γ).f 0) ^ 2 = w225675 (Z.f 0) ^ 2 := fun h =>
    (w206583 _).symm.trans ((h.w133764.v670676 h.w133764 (w863753 _)).2.trans (w206583 _))
  have hS : Y.S = (σ.B.w740982 γ).S := (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1
    ((σ.w235344 hY).trans (σ.B.w027139 σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← w938749, ← w938749, w621962 hc, w621962 e.1, e.2, n hY, n hP]
structure Over (σ τ : w342987 K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.w386463 E.i
  w740982 : ∀ γ, τ.B.w740982 γ = (σ.B.w740982 γ).w386463 E.i'
theorem w801483 (σ : w342987 K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.w448779 σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.w994966 {σ τ : w342987 K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.v753664 Y γ) :
    τ.v753664 (Y.w386463 E.i) γ :=
  ⟨by rw [h.X]; exact (w592739 E.i).2 hY.compat, by rw [h.w740982]; exact E.w619630 hY.w133764⟩
theorem w650244 (s : ℕ → w342987 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : w342987 K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : v287062 (s n).S.src.a), (Y.w386463 (E n).i).w386463 (L (n + 1)).i = Y.w386463 (L n).i := by
  obtain ⟨T, L, hL⟩ := w811712 (fun n => (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨w415697 (hL n).1, w415697 (hL n).2⟩
  have hX n : (s n).X.w386463 (L n).i = (s 0).X.w386463 (L 0).i ∧
      ∀ γ, ((s n).B.w740982 γ).w386463 (L n).i' = ((s 0).B.w740982 γ).w386463 (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ => by rw [(h n).w740982, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n => ⟨(hX n).1.symm, fun γ =>
    ((s 0).B.w448779 (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y => congrArg Y.w386463 (k n).1⟩

end w357961.w080701.w163986
