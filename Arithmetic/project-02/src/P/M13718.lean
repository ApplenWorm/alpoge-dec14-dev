import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

namespace w987889

open Module w902588
open scoped NNReal Classical

variable {Ω F : Type} {ρ : ℕ}

def w127888 (d : Finset (w702225 Ω F ρ)) : Fin (w410163 d).card → Fin ρ → Ω := fun j => ((w410163 d).equivFin.symm j : Fin ρ → Ω)

theorem w404417 (d : Finset (w702225 Ω F ρ)) (j : Fin (w410163 d).card) : w127888 d j ∈ (w410163 d : Set (Fin ρ → Ω)) :=
  ((w410163 d).equivFin.symm j).2

theorem w245743 (d : Finset (w702225 Ω F ρ)) : Set.range (w127888 d) = (w410163 d : Set (Fin ρ → Ω)) := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact w404417 d j
  · intro w573381
    exact ⟨(w410163 d).equivFin ⟨v, w573381⟩, by simp [w127888]⟩

variable {L : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {n : ℕ}

def v232916 (d : Finset (w702225 Ω F ρ)) (b : Valuation Ω ℝ≥0) (a : Fin n → Ω) : ℝ≥0 :=
  (d.sup fun i => b i.c) * Finset.univ.sup fun j => b (a j)

theorem v719382 (a : Fin n → Ω) : ∑ j, a j • (Pi.single j 1 : Fin n → Ω) = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem w916563 (c : Ω) (a : Fin n → Ω) :
    ∑ j, a j • (c • Pi.single j 1 : Fin n → Ω) = fun k => a k * c := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem v277216 (b : Valuation Ω ℝ≥0) {d : Finset (w702225 Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    ∃ i ∈ d, (d.sup fun i => b i.c) = b i.c ∧ i.c ≠ 0 := by
  obtain ⟨i₁, hi₁, hc₁⟩ := hc
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup d ⟨i₁, hi₁⟩ fun i => b i.c
  refine ⟨i, hi, he, fun h0 => ?_⟩
  have h1 : b i₁.c ≤ d.sup fun i => b i.c := Finset.le_sup (f := fun i => b i.c) hi₁
  rw [he, h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
  exact hc₁ h1

theorem w437623 (b : Valuation Ω ℝ≥0) {d : Finset (w702225 Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    v885827 b (v232916 (n := n) d b) ⊤ := by
  obtain ⟨i, -, he, hi⟩ := v277216 b hc
  refine ⟨n, fun j => i.c⁻¹ • Pi.single j 1, ?_, ?_⟩
  · refine Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2
      ⟨fun j => a j * i.c, ?_⟩
    rw [w916563]
    funext k
    simp [mul_assoc, mul_inv_cancel₀ hi]
  · intro a
    rw [w916563, v232916, he, NNReal.mul_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [map_mul, map_inv₀, mul_left_comm, mul_inv_cancel₀ ((Valuation.ne_zero_iff b).2 hi), mul_one]

theorem w567035 (w544947 : w476863 L t) {d : Finset (w702225 Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    w092911 (fun b : w267866 L t => v232916 (n := n) d b.1) ⊤ := by
  refine ⟨fun b => w437623 b.1 hc, ?_⟩
  obtain ⟨N, -, hN, -⟩ := w544947.level v752461.v906890 (d.image w702225.c)
  refine ⟨N, n, fun j => Pi.single j 1, ?_, ?_, ?_⟩
  · exact Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨a, v719382 a⟩
  · intro γ b b' hm a
    simp only [v719382, v232916]
    congr 1
    · refine Finset.sup_congr rfl fun i hi => ?_
      rw [show b'.1 i.c = b.1 (γ i.c) from hm i.c,
        show γ i.c = i.c from γ.commutes ⟨i.c, hN _ (Finset.mem_image_of_mem _ hi)⟩]
    · exact Finset.sup_congr rfl fun j _ => hm (a j)
  · refine w633383 (w441816 w544947 (d.image w702225.c)) fun b hb a => ?_
    obtain ⟨i, hi, -, w802658⟩ := v277216 b.1 hc
    have h2 : b.1 i.c = 1 := (hb _ (Finset.mem_image_of_mem _ hi)).2 w802658
    have h1 : (d.sup fun i => b.1 i.c) = 1 := le_antisymm
      (Finset.sup_le fun i' hi' => (hb _ (Finset.mem_image_of_mem _ hi')).1)
      (h2.symm.le.trans (Finset.le_sup (f := fun i => b.1 i.c) hi))
    simp only [v719382, v232916, h1, one_mul]

theorem w287042 {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0)
    (f : V →ₗ[Ω] V') (a : V) : v687809 ν f ⊤ (f a) ≤ ν a :=
  csInf_le (OrderBot.bddBelow _) ⟨a, Submodule.mem_top, rfl, rfl⟩

end w987889

open w902588 w987889 in
theorem w158705 : w859002 := by
  intro k
  unfold w987889 v084879.w106247
  intro L Ω _ _ _ t hb F ρ d hc hs
  have w544947 := k.w453110 hb
  set f := Fintype.linearCombination Ω (w127888 d) with hf
  have hr : (⊤ : Submodule Ω (Fin (w410163 d).card → Ω)).map f = ⊤ := by
    rw [Submodule.map_top, hf, Fintype.range_linearCombination, w245743, hs]
  have hμ : w092911 (fun b : w267866 L t => v232916 (n := (w410163 d).card) d b.1) ⊤ := w567035 w544947 hc
  have hq := ((k.w246212.degree L Ω t hb (Fin (w410163 d).card → Ω) (Fin ρ → Ω) (Fin ρ → Ω)).w720259 _ f ⊤ hμ).1
  rw [hr] at hq
  refine ⟨fun b => v687809 (v232916 d b.1) f ⊤, hq, fun b v => ?_⟩
  constructor
  · intro (h : v687809 (v232916 d b.1) f ⊤ v ≤ 1) i hi
    obtain ⟨a, -, ha, he⟩ := ((k.w246212.norm Ω _ (Fin ρ → Ω) b.1).w799526 (v232916 d b.1) f ⊤
      (hμ.1 b)).2 v (hr ▸ Submodule.mem_top)
    have hle : ∀ j, b.1 (i.c * a j) ≤ 1 := fun j => by
      refine le_trans ?_ (he ▸ h)
      rw [map_mul, v232916]
      exact mul_le_mul' (Finset.le_sup (f := fun i => b.1 i.c) hi)
        (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ j))
    have w573381 : i.c • v = ∑ j, (⟨i.c * a j, hle j⟩ : b.1.integer) • w127888 d j := by
      rw [← ha, hf, Fintype.linearCombination_apply, Finset.smul_sum]
      simp [Subring.smul_def, smul_smul]
    rw [w573381]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (w404417 d j))
  · intro h
    obtain ⟨i, hi, he, w802658⟩ := v277216 b.1 hc
    have hm := h i hi
    rw [← w245743, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨o, ho⟩ := hm
    simp only [Subring.smul_def] at ho
    have w741467 : f (fun j => i.c⁻¹ * o j) = v := by
      rw [hf, Fintype.linearCombination_apply]
      simp_rw [← smul_smul]
      rw [← Finset.smul_sum, ho, smul_smul, inv_mul_cancel₀ w802658, one_smul]
    have hC : b.1 i.c ≠ 0 := (Valuation.ne_zero_iff _).2 w802658
    rw [← w741467]
    refine (w287042 _ f _).trans ?_
    rw [v232916, he]
    calc b.1 i.c * Finset.univ.sup (fun j => b.1 (i.c⁻¹ * o j)) ≤ b.1 i.c * (b.1 i.c)⁻¹ := by
          refine mul_le_mul' le_rfl (Finset.sup_le fun j _ => ?_)
          rw [map_mul, map_inv₀]
          exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 (o j).2)
      _ = 1 := mul_inv_cancel₀ hC

end w439130.w893729.v024315
