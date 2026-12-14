import P.M70260
import P.M59349

noncomputable section

namespace w439130.w902588.Pair.w111220

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}

theorem w430315.v190449 (hf : w430315 b ν f) (a : Fin r → Ω) (i : Fin r) : b (a i) ≤ ν (∑ l, a l • f l) := by
  rw [hf]
  exact Finset.le_sup (f := fun l => b (a l)) (Finset.mem_univ i)

theorem w494465 (hf : w430315 b ν f) (hf' : w430315 b ν' f') {p : V × V'}
    (h1 : p.1 ∈ Submodule.span Ω (Set.range f)) (h2 : p.2 ∈ Submodule.span Ω (Set.range f')) {s : ℝ≥0}
    (hs : ν p.1 ⊔ ν' p.2 ≤ s) (hs1 : s ≤ 1) :
    ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧ ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ s := by
  obtain ⟨a, ha⟩ := w430315.v361618 p.1 h1
  obtain ⟨x, hx⟩ := w430315.v361618 p.2 h2
  refine ⟨a, x, Prod.ext ha hx, fun i => ?_⟩
  have hai : b (a i) ≤ s := by
    have := w430315.v190449 hf a i
    rw [← ha] at this
    exact this.trans (le_sup_left.trans hs)
  have hxi : b (x i) ≤ s := by
    have := w430315.v190449 hf' x i
    rw [← hx] at this
    exact this.trans (le_sup_right.trans hs)
  exact ⟨hxi.trans hs1, (b.map_sub _ _).trans (max_le hai hxi)⟩

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : v752461 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : w267866 L t → V → ℝ≥0} {ν' : w267866 L t → V' → ℝ≥0} {e : Fin r → V}

theorem w021613 {b : w267866 L t} {p : V × V'} :
    p ∈ v772921 N σ j ν ν' e b ↔ (p.1 ∈ v343061 N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1) ∨
      (p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
        ((ν b p.1 ⊔ ν' b p.2 : ℝ≥0) : ℝ) ≤ Real.exp (-w824133 N σ b)) :=
  Iff.rfl

theorem w219652 : v343061 N e ⊆ Submodule.span Ω (Set.range e) := by
  rintro _ ⟨g, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem w020353 (w895881 : w905897 N σ j ν ν' e) {v : V} (w573381 : v ∈ Submodule.span Ω (Set.range e)) :
    j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp w573381
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [w895881.w144029]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem w455355 (w895881 : w905897 N σ j ν ν' e) (b : w267866 L t) :
    v772921 N σ j ν ν' e b ⊆ both Ω j e := by
  intro p hp
  rcases w021613.mp hp with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · have w573381 := w219652 h1
    exact Submodule.mem_prod.mpr ⟨w573381, h2 ▸ w020353 w895881 w573381⟩
  · exact Submodule.mem_prod.mpr ⟨h1, h2⟩

theorem w591892 {b : w267866 L t} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}
    (w596599 : Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e))
    (w965367 : Submodule.span Ω (Set.range f') = Submodule.span Ω (Set.range (j ∘ e)))
    (w354342 : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-w824133 N σ b)) (hlg : w553964 (b.1 w) = w824133 N σ b)
    (key : Submodule.span Ω (v772921 N σ j ν ν' e b) =
        (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      v885827 b.1 (v386819 b.1 (v772921 N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (v386819 b.1 (v772921 N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * w553964 (b.1 w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν b p.1 ⊔ ν' b p.2 ≤ v386819 b.1 (v772921 N σ j ν ν' e b) p ∧
          b.1 w * v386819 b.1 (v772921 N σ j ν ν' e b) p ≤ ν b p.1 ⊔ ν' b p.2) :
    Submodule.span Ω (v772921 N σ j ν ν' e b) = both Ω j e ∧ v885827 b.1 (w103188 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (w103188 N σ j ν ν' e b) (both Ω j e) = r * w824133 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ w103188 N σ j ν ν' e b p ∧
        Real.exp (-w824133 N σ b) * w103188 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have w358084 : both Ω j e = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
    rw [w596599, w965367]
    rfl
  obtain ⟨w456038, w475049, w303567, w824431⟩ := key
  rw [w358084]
  unfold w103188
  refine ⟨w456038, w475049, ?_, fun p hp => ⟨(w824431 p hp).1, ?_⟩⟩
  · rw [← hlg]
    exact w303567
  · rw [← w354342]
    exact_mod_cast (w824431 p hp).2

end w439130.w902588.Pair.w111220
