import P.M26430

noncomputable section

open Module Submodule Set
open scoped NNReal

namespace w439130.w902588.w535816

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0)

def w808210 {ι : Type} [Fintype ι] (e : ι → V) : Prop :=
  ∀ a : ι → Ω, ν (∑ i, a i • e i) = Finset.univ.sup fun i => b (a i)

variable {b ν}

theorem w328630 {r : ℕ} (e : Fin r → V) : w430315 b ν e ↔ w808210 b ν e := Iff.rfl

theorem w808210.v986267 {ι ι' : Type} [Fintype ι] [Fintype ι'] {e : ι → V}
    (h : w808210 b ν e) (σ : ι' ≃ ι) : w808210 b ν (e ∘ σ) := by
  intro a
  have key := h (a ∘ σ.symm)
  rw [← Equiv.sum_comp σ] at key
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at key
  simp only [Function.comp_apply]
  rw [key]
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ (σ.symm i))
  · exact Finset.sup_le fun j _ => by
      simpa using Finset.le_sup (f := fun i => b (a (σ.symm i))) (Finset.mem_univ (σ j))

theorem w672124 {ι : Type} [Fintype ι] (q x : ι → Ω) (k : ι) (hq : q k = 0) (hk : x k = 1)
    (hx : ∀ i, b (x i) ≤ 1) (c : Ω) :
    (Finset.univ.sup fun i => b (q i + c * x i)) = b c ⊔ Finset.univ.sup fun i => b (q i) := by
  have hcx : ∀ i, b (c * x i) ≤ b c := fun i => by
    rw [b.map_mul]
    exact mul_le_of_le_one_right' (hx i)
  have hc : b c ≤ Finset.univ.sup fun i => b (q i + c * x i) := by
    simpa [hq, hk] using Finset.le_sup (f := fun i => b (q i + c * x i)) (Finset.mem_univ k)
  apply le_antisymm
  · refine Finset.sup_le fun i _ => (b.map_add _ _).trans (max_le ?_ ?_)
    · exact le_sup_of_le_right (Finset.le_sup (f := fun i => b (q i)) (Finset.mem_univ i))
    · exact le_sup_of_le_left (hcx i)
  · refine sup_le hc (Finset.sup_le fun i _ => ?_)
    calc b (q i) = b ((q i + c * x i) - c * x i) := by rw [add_sub_cancel_right]
      _ ≤ max (b (q i + c * x i)) (b (c * x i)) := b.map_sub _ _
      _ ≤ _ := max_le (Finset.le_sup (f := fun i => b (q i + c * x i)) (Finset.mem_univ i))
          ((hcx i).trans hc)

theorem w275610 {n : ℕ} (e : Fin (n + 1) → V) (k : Fin (n + 1)) (p : Fin n → Ω) :
    ∑ i, Fin.insertNth (α := fun _ => Ω) k 0 p i • e i = ∑ j, p j • e (k.succAbove j) := by
  rw [Fin.sum_univ_succAbove _ k]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem w615343 {n : ℕ} (k : Fin (n + 1)) (p : Fin n → Ω) :
    (Finset.univ.sup fun i => b (Fin.insertNth (α := fun _ => Ω) k 0 p i)) =
      Finset.univ.sup fun j => b (p j) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
    · simp
    · rw [Fin.insertNth_apply_succAbove]
      exact Finset.le_sup (f := fun j => b (p j)) (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := fun i => b (Fin.insertNth (α := fun _ => Ω) k 0 p i))
      (Finset.mem_univ (k.succAbove j))
    simpa [Fin.insertNth_apply_succAbove] using this

theorem w048651 {n : ℕ} {e : Fin (n + 1) → V} (he : w430315 b ν e) (k : Fin (n + 1)) :
    w430315 b ν (e ∘ k.succAbove) := by
  intro p
  have := he (Fin.insertNth (α := fun _ => Ω) k 0 p)
  rw [w275610, w615343] at this
  exact this

theorem w603963 {n : ℕ} (e : Fin (n + 1) → V) (k : Fin (n + 1)) (q : Fin (n + 1) → Ω)
    (hq : q k = 0) : ∑ i, q i • e i ∈ span Ω (range (e ∘ k.succAbove)) := by
  rw [Fin.sum_univ_succAbove _ k, hq, zero_smul, zero_add]
  exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)

theorem w359888 {n : ℕ} {e : Fin (n + 1) → V} (he : w430315 b ν e) (k : Fin (n + 1))
    (x : Fin (n + 1) → Ω) (hk : x k = 1) (hx : ∀ i, b (x i) ≤ 1) :
    ∀ u ∈ span Ω (range (e ∘ k.succAbove)), ∀ c : Ω,
      ν (c • ∑ i, x i • e i + u) = b c ⊔ ν u := by
  intro u hu c
  obtain ⟨p, rfl⟩ := (mem_span_range_iff_exists_fun Ω).mp hu
  set q := Fin.insertNth (α := fun _ => Ω) k 0 p with w072005
  have hq : q k = 0 := by simp [w072005]
  have hsum : c • ∑ i, x i • e i + ∑ j, p j • (e ∘ k.succAbove) j = ∑ i, (q i + c * x i) • e i := by
    simp only [Function.comp_apply]
    rw [← w275610 e k p, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, add_smul, add_comm]
  have hu' : ν (∑ j, p j • (e ∘ k.succAbove) j) = Finset.univ.sup fun i => b (q i) := by
    simp only [Function.comp_apply]
    rw [← w275610 e k p]
    exact he q
  rw [hsum, he, hu', w672124 q x k hq hk hx c]

theorem w096141 {ι κ : Type} [Fintype ι] [Fintype κ] {w : V} {f : ι → V} {f' : κ → V}
    (h : w808210 b ν (Sum.elim f f'))
    (hw : ∀ u ∈ span Ω (range (Sum.elim f f')), ∀ c : Ω, ν (c • w + u) = b c ⊔ ν u) :
    w808210 b ν (Sum.elim (Sum.elim (fun _ : Unit => w) f) f') := by
  intro a
  have hu := h (Sum.elim (fun i => a (.inl (.inr i))) fun j => a (.inr j))
  have hmem : ∑ i, a (.inl (.inr i)) • f i + ∑ j, a (.inr j) • f' j ∈ span Ω (range (Sum.elim f f')) :=
    add_mem (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨.inr j, rfl⟩))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hu hmem ⊢
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum] at hu
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton, Finset.sup_singleton] at hu ⊢
  rw [add_assoc, hw _ hmem, hu, sup_assoc]

theorem w836634 {n : ℕ} {e : Fin n → V} (he : w430315 b ν e) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (f : ι → V) (f' : κ → V),
      span Ω (range f) = ⊥ ∧ span Ω (range (Sum.elim f f')) = span Ω (range e) ∧
        w808210 b ν (Sum.elim f f') := by
  have hcomp : (Sum.elim (Empty.elim : Empty → V) e) = e ∘ Equiv.emptySum Empty (Fin n) := by
    funext x
    rcases x with x | x
    · exact x.elim
    · rfl
  refine ⟨Empty, Fin n, inferInstance, inferInstance, Empty.elim, e, ?_, ?_, ?_⟩
  · rw [range_eq_empty, span_empty]
  · rw [Set.Sum.elim_range, range_eq_empty, empty_union]
  · rw [hcomp]
    exact ((w328630 e).mp he).v986267 _

theorem w116988 (n : ℕ) : ∀ (e : Fin n → V), w430315 b ν e → ∀ W' : Submodule Ω V,
    W' ≤ span Ω (range e) →
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (f : ι → V) (f' : κ → V),
        span Ω (range f) = W' ∧ span Ω (range (Sum.elim f f')) = span Ω (range e) ∧
          w808210 b ν (Sum.elim f f') := by
  induction n with
  | zero =>
    intro e he W' hW'
    have : W' = ⊥ := by
      rw [range_eq_empty, span_empty] at hW'
      exact le_bot_iff.mp hW'
    subst this
    exact w836634 he
  | succ n ih =>
    intro e he W' hW'
    by_cases hbot : W' = ⊥
    · subst hbot
      exact w836634 he
    obtain ⟨w, w293587, hw0⟩ := exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun Ω).mp (hW' w293587)
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => b (a i)) Finset.univ_nonempty
    have hak : a k ≠ 0 := by
      intro h0
      apply hw0
      refine Finset.sum_eq_zero fun i _ => ?_
      have : a i = 0 := by simpa [h0] using hk i (Finset.mem_univ i)
      rw [this, zero_smul]
    set x : Fin (n + 1) → Ω := fun i => a i * (a k)⁻¹ with w099048
    have hxk : x k = 1 := mul_inv_cancel₀ hak
    have hx : ∀ i, b (x i) ≤ 1 := fun i => by
      calc b (x i) = b (a i) * b (a k)⁻¹ := b.map_mul _ _
        _ ≤ b (a k) * b (a k)⁻¹ := by gcongr; exact hk i (Finset.mem_univ i)
        _ = 1 := by rw [← b.map_mul, mul_inv_cancel₀ hak, b.map_one]
    set w' := ∑ i, x i • e i with w773162
    have hw' : w' = (a k)⁻¹ • ∑ i, a i • e i := by
      rw [w773162, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm]
    have w027014 : w' ∈ W' := hw' ▸ smul_mem _ _ w293587
    have w840514 : w' ∈ span Ω (range e) := sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
    set U := span Ω (range (e ∘ k.succAbove)) with w119769
    have w494636 : U ≤ span Ω (range e) := span_mono (range_comp_subset_range _ _)
    have w554030 : ∀ v ∈ span Ω (range e), ∃ c : Ω, v - c • w' ∈ U := by
      intro v w573381
      obtain ⟨p, rfl⟩ := (mem_span_range_iff_exists_fun Ω).mp w573381
      refine ⟨p k, ?_⟩
      have hsub : ∑ i, p i • e i - p k • w' = ∑ i, (p i - p k * x i) • e i := by
        rw [w773162, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, sub_smul]
      rw [hsub]
      exact w603963 e k _ (by rw [hxk, mul_one, sub_self])
    obtain ⟨ι, κ, _, _, f, f', h1, h2, h3⟩ :=
      ih (e ∘ k.succAbove) (w048651 he k) (W' ⊓ U) inf_le_right
    refine ⟨Unit ⊕ ι, κ, inferInstance, inferInstance, Sum.elim (fun _ => w') f, f', ?_, ?_, ?_⟩
    · rw [Set.Sum.elim_range, range_const, span_union, h1]
      apply le_antisymm
      · exact sup_le (span_le.mpr (singleton_subset_iff.mpr w027014)) inf_le_left
      · intro v w573381
        obtain ⟨c, hc⟩ := w554030 v (hW' w573381)
        exact mem_sup.mpr ⟨c • w', smul_mem _ _ (mem_span_singleton_self w'), v - c • w',
          mem_inf.mpr ⟨sub_mem w573381 (smul_mem _ _ w027014), hc⟩, add_sub_cancel _ _⟩
    · rw [Set.Sum.elim_range, Set.Sum.elim_range, range_const, union_assoc, ← Set.Sum.elim_range,
        span_union, h2]
      apply le_antisymm
      · exact sup_le (span_le.mpr (singleton_subset_iff.mpr w840514)) w494636
      · intro v w573381
        obtain ⟨c, hc⟩ := w554030 v w573381
        exact mem_sup.mpr ⟨c • w', smul_mem _ _ (mem_span_singleton_self w'), v - c • w', hc,
          add_sub_cancel _ _⟩
    · refine w096141 h3 ?_
      rw [h2]
      exact fun u hu c => w359888 he k x hxk hx u hu c

theorem w813829 {ι κ α : Type} [Fintype ι] [Fintype κ] (f : ι → α) (f' : κ → α) :
    Fin.append (f ∘ (Fintype.equivFin ι).symm) (f' ∘ (Fintype.equivFin κ).symm) =
      Sum.elim f f' ∘ (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

end w439130.w902588.w535816

namespace w439130.w902588

open w535816

theorem w267310 : w990386 := by
  intro Ω V _ _ _ b ν W W' hW hW'
  obtain ⟨n, e, w477261, he⟩ := hW
  obtain ⟨ι, κ, _, _, f, f', h1, h2, h3⟩ := w116988 n e he W' (w477261 ▸ hW')
  refine ⟨Fintype.card ι, Fintype.card κ, f ∘ (Fintype.equivFin ι).symm,
    f' ∘ (Fintype.equivFin κ).symm, ?_, ?_, ?_⟩
  · rw [(Equiv.surjective _).range_comp, h1]
  · rw [w813829, (Equiv.surjective _).range_comp, h2, w477261]
  · rw [w813829, w328630]
    exact h3.v986267 _

end w439130.w902588
