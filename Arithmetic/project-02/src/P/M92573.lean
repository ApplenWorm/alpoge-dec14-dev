import P.M06392

noncomputable section

namespace w439130.w902588.Pair

open Module IntermediateField w819672
open scoped NNReal

theorem w881921 : w173558 := by
  intro hA hG w436837 w094007 w272167 w820612 w563901 L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT hH
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB (V × V') (Fin r → Ω) (Fin r → Ω)
  obtain ⟨w105903, -⟩ := w272167 L Ω t hB N σ V V' r j ν ν' e hT
  have w066180 := w820612 L Ω t hB N σ V V' r j ν ν' e hT
  have w816495 := w563901 L Ω t hB N σ V V' r j ν ν' e hT
  obtain ⟨C, hC⟩ := w638511 hT.ind
  obtain ⟨C', w975611⟩ := w638511 w105903
  have hC' : ∀ a : Fin r → Ω, C' (∑ i, a i • j (e i)) = a := w975611
  set f : V × V' →ₗ[Ω] (Fin r → Ω) := C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V' with hf
  have w131560 : ∀ p, f p = C p.1 - C' p.2 := fun p => rfl
  have w475601 : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ Submodule.span Ω (Set.range e) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have w924582 : ∀ a : Fin r → Ω, ∑ i, a i • j (e i) ∈ Submodule.span Ω (Set.range (j ∘ e)) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have w701051 : ∀ a : Fin r → Ω,
      ∑ i, a i • (e i, j (e i)) ∈ Submodule.span Ω (Set.range fun i => (e i, j (e i))) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have w667505 : both Ω j e ⊓ LinearMap.ker f = Submodule.span Ω (Set.range fun i => (e i, j (e i))) := by
    apply le_antisymm
    · rintro p ⟨hp, hk⟩
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
      obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
      simp only [Function.comp_apply] at ha'
      have hk' : f p = 0 := LinearMap.mem_ker.mp hk
      rw [w131560, ← ha, ← ha', hC, hC', sub_eq_zero] at hk'
      have hp' : p = ∑ i, a i • (e i, j (e i)) := by
        rw [w109522]
        exact Prod.ext ha.symm (by rw [hk', ha'])
      rw [hp']
      exact w701051 a
    · intro p hp
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
      rw [w109522]
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨w475601 a, w924582 a⟩, LinearMap.mem_ker.mpr ?_⟩
      rw [w131560, hC, hC', sub_self]
  have w826361 : Submodule.span Ω (Set.range fun i => (e i, j (e i))) ≤ both Ω j e := w667505 ▸ inf_le_left
  refine ⟨?_, ?_⟩
  · have hsurj : (both Ω j e).map f = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine Submodule.mem_map.mpr ⟨(∑ i, y i • e i, 0),
        Submodule.mem_prod.mpr ⟨w475601 y, Submodule.zero_mem _⟩, ?_⟩
      rw [w131560, hC, map_zero, sub_zero]
    have w968356 : (fun b => w553964 (w508760 N σ b)) = w824133 N σ := funext fun b => w575234 b
    have hle := hD.map_le (w103188 N σ j ν ν' e) (fun b x => v232916 b.1 x) f (both Ω j e)
      (fun b => w508760 N σ b) w816495.1 (by rw [hsurj]; exact w567035)
      (fun b => w478765 b) (by rw [w968356]; exact (w436837 L Ω t hB N).1 σ hT.w727026)
      (fun b v w573381 => w472304 hM hG hT hH hC hC' b (w066180 b).1 v w573381)
    rw [hsurj, w023055 hA hB, finrank_top, Module.finrank_fin_fun, w667505, w968356, w816495.2.1] at hle
    linarith
  · intro W' hW'
    have w703229 : W' ≤ both Ω j e := hW'.trans w826361
    have w469651 := (w094007 L Ω t hB (V × V') (w103188 N σ j ν ν' e) W' (hD.sub _ _ _ w816495.1 w703229)).2.2.1 0 ?_
    · simpa using w469651
    intro v w573381 w713276
    have hvb := w703229 w573381
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hW' w573381)
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra hc
      apply w713276
      simp [not_exists] at hc
      simp [hc]
    have w706694 := (hD.line (w103188 N σ j ν ν' e) (both Ω j e) _ w816495.1 hvb w713276).1
    have w728137 := hM.product (a k) hk
    refine (hM.w327158.mono hM.both w706694 w728137.1 fun b => ?_).trans_eq w728137.2
    refine w599189 (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hk)) ?_
    calc b.1 (a k) ≤ ν b (∑ l, a l • e l) := hH b a k
      _ = ν b (∑ i, a i • (e i, j (e i))).1 := by rw [w109522]
      _ ≤ ν b (∑ i, a i • (e i, j (e i))).1 ⊔ ν' b (∑ i, a i • (e i, j (e i))).2 := le_sup_left
      _ ≤ w103188 N σ j ν ν' e b (∑ i, a i • (e i, j (e i))) := ((w066180 b).2.2.2 _ hvb).1

end w439130.w902588.Pair
