module
public import P.M54281

@[expose] public section

namespace w439130.v262029.v131027

open Matrix

namespace w290414

variable {p : ℕ} [Fact p.Prime]

theorem w237069 (u₁ w188269 u₃ : Fin 3 → ZMod p) (h₁ : u₁ ≠ 0)
    (h₂ : ∀ a : ZMod p, w188269 ≠ a • u₁) (h₃ : ∀ a b : ZMod p, u₃ ≠ a • u₁ + b • w188269) :
    LinearIndependent (ZMod p) ![u₁, w188269, u₃] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : ∀ j, g 0 * u₁ j + g 1 * w188269 j + g 2 * u₃ j = 0 := fun j => by
    have := congrFun hg j
    simpa [Fin.sum_univ_three] using this
  by_cases hg2 : g 2 = 0
  · by_cases hg1 : g 1 = 0
    · have hg0 : g 0 = 0 := by
        by_contra hg0
        apply h₁
        ext j
        have := hc j
        rw [hg1, hg2] at this
        simp only [zero_mul, add_zero] at this
        exact (mul_eq_zero.mp this).resolve_left hg0
      intro i
      fin_cases i <;> simp [hg0, hg1, hg2]
    · exact absurd (by
        ext j
        have := hc j
        rw [hg2] at this
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination this) (h₂ (-g 0 / g 1))
  · exact absurd (by
      ext j
      have := hc j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this) (h₃ (-g 0 / g 2) (-g 1 / g 2))

theorem w792538 (u : Fin 3 → Fin 3 → ZMod p) (v v' : Fin 3 → ZMod p)
    (hu : ∀ i, ∃ a b : ZMod p, u i = a • v + b • v') : ¬ LinearIndependent (ZMod p) u := by
  intro hli
  have hle : Submodule.span (ZMod p) (Set.range u) ≤
      Submodule.span (ZMod p) (Set.range ![v, v']) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, b, h⟩ := hu i
    rw [h]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h1 := finrank_span_eq_card hli
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_range_le_card (R := ZMod p) ![v, v']
  simp only [Fintype.card_fin, Set.finrank] at h1 h3
  omega

theorem w403369 (hp : p ≠ 2) (hind : w136342)
    (ν : ZMod p → Fin 3 → ZMod p) (hν : ∀ t, ν t ≠ 0 ∧ ν t ⬝ᵥ ν t = 0)
    (w713276 : ∀ t t' (a : ZMod p), t ≠ t' → ν t' ≠ a • ν t) (v v' : Fin 3 → ZMod p)
    (S : Finset (ZMod p)) (hS : ∀ t ∈ S, ∃ a b : ZMod p, ν t = a • v + b • v') : S.card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨t₁, h₁, t₂, h₂, t₃, h₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h
  apply w792538 ![ν t₁, ν t₂, ν t₃] v v'
  · intro i
    fin_cases i
    · exact hS t₁ h₁
    · exact hS t₂ h₂
    · exact hS t₃ h₃
  · exact w237069 _ _ _ (hν t₁).1 (fun a => w713276 t₁ t₂ a h12)
      (hind p hp _ _ _ (hν t₁).2 (hν t₂).2 (hν t₃).2 (fun a => w713276 t₁ t₂ a h12)
        (fun a => w713276 t₁ t₃ a h13) (fun a => w713276 t₂ t₃ a h23))

end w290414

open w290414 in
theorem w504258 : w290414 := by
  intro w750111 hind p _ hp V hV
  classical
  have hp2 : p ≠ 2 := by omega
  obtain ⟨ν, hν, w713276⟩ := w750111 p hp2
  let B : Finset (ZMod p) := (V ×ˢ V).biUnion fun q =>
    Finset.univ.filter fun t => ∃ a b : ZMod p, ν t = a • q.1 + b • q.2
  have hB : B.card < p := by
    have w528567 : V.card * V.card ≤ 36 * 36 := Nat.mul_le_mul hV hV
    calc B.card ≤ ∑ q ∈ V ×ˢ V,
          (Finset.univ.filter fun t => ∃ a b : ZMod p, ν t = a • q.1 + b • q.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ V ×ˢ V, 2 := Finset.sum_le_sum fun q _ =>
          w403369 hp2 hind ν hν w713276 q.1 q.2 _ fun t ht => by
            simpa using ht
      _ = 2 * (V.card * V.card) := by simp [Finset.card_product, mul_comm]
      _ < p := by omega
  obtain ⟨t, ht⟩ : ∃ t, t ∉ B := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset (ZMod p)) ⊆ B)
    rw [Finset.card_univ, ZMod.card] at this
    omega
  have w082701 : t ≠ t + 1 := fun h => one_ne_zero (by linear_combination -h : (1 : ZMod p) = 0)
  set w := ν (t + 1)
  set c := ν t ⬝ᵥ w with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have hiso : (ν t + w) ⬝ᵥ (ν t + w) = 0 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w (ν t), ← hc, h0,
        (hν t).2, (hν (t + 1)).2]
      simp
    refine hind p hp2 (ν t) w (ν t + w) (hν t).2 (hν (t + 1)).2 hiso (fun a => w713276 t (t + 1) a w082701)
      (fun a h => w713276 t (t + 1) (a - 1) w082701 ?_) (fun a h => w713276 (t + 1) t (a - 1) w082701.symm ?_) 1 1 ?_
    · rw [sub_smul, one_smul, ← h]
      abel
    · rw [sub_smul, one_smul, ← h]
      abel
    · simp
  refine ⟨ν t, ν t ⨯₃ w, (hν t).1, (hν t).2, dot_self_cross _ _, ?_, ?_, ?_⟩
  · rw [cross_dot_cross, (hν t).2, (hν (t + 1)).2, dotProduct_comm w (ν t), ← hc]
    simpa using hc0
  · intro w' h1 h2
    have w862153 : ν t ⨯₃ (ν t ⨯₃ w) = c • ν t := by
      rw [cross_cross_eq_smul_sub_smul', (hν t).2, ← hc]
      simp
    have w579418 : c • (w' ⨯₃ ν t) = 0 := by
      have : w' ⨯₃ (ν t ⨯₃ (ν t ⨯₃ w)) = 0 := by
        rw [cross_cross_eq_smul_sub_smul', h2, dotProduct_comm (ν t) w', h1]
        simp
      rw [w862153, map_smul] at this
      exact this
    have w168253 : w' ⨯₃ ν t = 0 := (smul_eq_zero.mp w579418).resolve_left hc0
    have w354342 := cross_cross_eq_smul_sub_smul w' (ν t) w
    rw [w168253, ← hc] at w354342
    simp only [map_zero, LinearMap.zero_apply] at w354342
    refine ⟨c⁻¹ * (w' ⬝ᵥ w), ?_⟩
    rw [mul_smul, sub_eq_zero.mp w354342.symm, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · intro v w573381 v' hv' a b h
    apply ht
    simp only [B, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(v, v'), ⟨w573381, hv'⟩, a, b, h⟩

end w439130.v262029.v131027
