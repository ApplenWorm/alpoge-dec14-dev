import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.v819083

open Module w902588
open scoped NNReal Classical

variable {Ω : Type} [Field Ω] {r : ℕ}

def v232916 (b : Valuation Ω ℝ≥0) (v : Fin r → Ω) : ℝ≥0 := Finset.univ.sup fun k => b (v k)

theorem w718626 (b : Valuation Ω ℝ≥0) : v232916 b (0 : Fin r → Ω) = 0 := by
  simp [v232916]

theorem w002784 (b : Valuation Ω ℝ≥0) {v : Fin r → Ω} (h : v232916 b v = 0) : v = 0 := by
  funext k
  have hk : b (v k) ≤ v232916 b v := Finset.le_sup (f := fun k => b (v k)) (Finset.mem_univ k)
  rw [h, nonpos_iff_eq_zero] at hk
  simpa using hk

theorem w099967 (b : Valuation Ω ℝ≥0) : v885827 b (v232916 b) (⊤ : Submodule Ω (Fin r → Ω)) := by
  refine ⟨r, fun k => Pi.single k 1, ?_, ?_⟩
  · rw [← (Pi.basisFun Ω (Fin r)).span_eq]
    congr 2
    funext k
    simp
  · intro a
    have e : (∑ i, a i • (Pi.single i (1 : Ω) : Fin r → Ω)) = a := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    rfl

theorem v973109 (b : Valuation Ω ℝ≥0) (hN : w241710 Ω (Fin r → Ω) (Fin r → Ω) b) {W : Type}
    [AddCommGroup W] [Module Ω W] (ev : W →ₗ[Ω] Fin r → Ω) (ψ : W →ₗ[Ω] Ω)
    (hψ : ∀ w, b (ψ w) ≤ v232916 b (ev w)) :
    ∃ c : Fin r → Ω, (∀ k, b (c k) ≤ 1) ∧ ∀ w, ψ w = ∑ k, c k * ev w k := by
  obtain ⟨r₁, s₁, e, e', w038984, w477261, w041700⟩ := hN.sub (v232916 b) ⊤ (LinearMap.range ev) (w099967 b) le_top
  set f := Fin.append e e' with hf
  have hli : LinearIndependent Ω f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := w041700 g
    rw [hg, w718626] at h0
    have hi : b (g i) ≤ Finset.univ.sup fun i => b (g i) := Finset.le_sup (f := fun i => b (g i)) (Finset.mem_univ i)
    rw [← h0, nonpos_iff_eq_zero] at hi
    simpa using hi
  let B : Basis (Fin (r₁ + s₁)) Ω (Fin r → Ω) := Basis.mk hli (by rw [w477261])
  have hB : ∀ i, B i = f i := fun i => Basis.mk_apply hli _ i
  have hpre : ∀ j, ∃ w, ev w = e j := by
    intro j
    have : e j ∈ LinearMap.range ev := by
      rw [← w038984]
      exact Submodule.subset_span (Set.mem_range_self j)
    exact this
  choose pre hpre using hpre
  have hunit : ∀ j, v232916 b (e j) = 1 := by
    intro j
    have h := w041700 (Pi.single (Fin.castAdd s₁ j) 1)
    have hs : (∑ i, (Pi.single (Fin.castAdd s₁ j) (1 : Ω) : Fin (r₁ + s₁) → Ω) i • f i) = e j := by
      rw [Finset.sum_eq_single (Fin.castAdd s₁ j)]
      · simp [hf]
      · intro i _ hi
        simp [hi]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      by_cases hi : i = Fin.castAdd s₁ j
      · subst hi
        simp
      · simp [hi]
    · have := Finset.le_sup (f := fun i => b ((Pi.single (Fin.castAdd s₁ j) (1 : Ω) : Fin (r₁ + s₁) → Ω) i))
        (Finset.mem_univ (Fin.castAdd s₁ j))
      simpa using this
  let lam : Fin (r₁ + s₁) → Ω := Fin.append (fun j => ψ (pre j)) 0
  have w605702 : ∀ i, b (lam i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lam, Fin.append_left]
      have := hψ (pre j)
      rwa [hpre j, hunit j] at this
    · simp [lam]
  let Λ : (Fin r → Ω) →ₗ[Ω] Ω := B.constr Ω lam
  have w886179 : ∀ i, Λ (f i) = lam i := by
    intro i
    rw [← hB i]
    exact B.constr_basis Ω lam i
  have hΛ : ∀ v, b (Λ v) ≤ v232916 b v := by
    intro v
    have w573381 : v ∈ Submodule.span Ω (Set.range f) := by rw [w477261]; trivial
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp w573381
    rw [w041700 g, map_sum]
    refine Valuation.map_sum_le b fun i _ => ?_
    rw [map_smul, w886179, smul_eq_mul, Valuation.map_mul]
    calc b (g i) * b (lam i) ≤ b (g i) * 1 := mul_le_mul' le_rfl (w605702 i)
      _ = b (g i) := mul_one _
      _ ≤ Finset.univ.sup fun i => b (g i) := Finset.le_sup (f := fun i => b (g i)) (Finset.mem_univ i)
  have w855606 : ∀ w, Λ (ev w) = ψ w := by
    intro w
    have hw : ev w ∈ Submodule.span Ω (Set.range e) := by rw [w038984]; exact LinearMap.mem_range_self ev w
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
    have w441061 : ev (w - ∑ j, a j • pre j) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hpre]
      rw [ha, sub_self]
    have h0 := hψ (w - ∑ j, a j • pre j)
    rw [w441061, w718626, nonpos_iff_eq_zero, Valuation.zero_iff, map_sub, sub_eq_zero] at h0
    rw [h0, ← ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    congr 1
    have := w886179 (Fin.castAdd s₁ j)
    simpa [hf, lam] using this
  refine ⟨fun k => Λ (Pi.single k 1), fun k => ?_, fun w => ?_⟩
  · refine (hΛ _).trans (Finset.sup_le fun j _ => ?_)
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  · rw [← w855606 w]
    conv_lhs => rw [show ev w = ∑ k, ev w k • (Pi.single k (1 : Ω) : Fin r → Ω) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

end w439130.w893729.v024315.v819083
