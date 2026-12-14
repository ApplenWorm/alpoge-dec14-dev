import Mathlib
import P.M90262

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w172678

open Finset

noncomputable abbrev w097175 : MonomialOrder (Fin 8) := MonomialOrder.lex

theorem w135705 (v : Fin 8 → ℤ) (a b : Fin 8 → ℕ) : w595827 v (a + b) = w595827 v a * w595827 v b := by
  simp only [w595827, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem w974438 (G : MvPolynomial (Fin 8) ℂ) (v : Fin 8 → ℤ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) G = ∑ d ∈ G.support, G.coeff d * w595827 v ⇑d := by
  rw [MvPolynomial.eval_eq']; rfl

theorem w136151 (w421579 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ)
    (hS : v750023 z δ (w421579 : Set ℂ) x) (β : Fin 8 → ℕ) (hβ : ∑ j, β j = D) :
    (fun u : w421579 => w595827 (x u) β) ∈ Submodule.span ℂ
      (((v035323 z δ D).image (fun γ => fun u : w421579 => w595827 (x u) γ) : Finset (w421579 → ℂ)) :
        Set (w421579 → ℂ)) := by
  set V := Submodule.span ℂ
    (((v035323 z δ D).image (fun γ => fun u : w421579 => w595827 (x u) γ) : Finset (w421579 → ℂ)) :
      Set (w421579 → ℂ)) with hV
  suffices main : ∀ s : w097175.syn, ∀ b : Fin 8 →₀ ℕ, w097175.toSyn b = s → ∑ j, b j = D →
      (fun u : w421579 => w595827 (x u) ⇑b) ∈ V by
    have := main _ (Finsupp.equivFunOnFinite.symm β) rfl (by simpa using hβ)
    simpa using this
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro b hbs hb
  by_cases hR : (⇑b) ∈ v035323 z δ D
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨_, hR, rfl⟩
  · have w619423 : z + 1 ≤ (univ.filter (fun j => δ ≤ b j)).card := by
      simp only [v035323, mem_filter, Finset.Nat.mem_antidiagonalTuple, not_and, not_le] at hR
      exact hR hb
    obtain ⟨J, w023720, w513829⟩ := Finset.exists_subset_card_eq w619423
    obtain ⟨G, w736210, w941003, w391614, w405861⟩ := hS J w513829
    set γ := w097175.degree G with w228540
    have hγ : γ ∈ G.support := (w097175.degree_mem_support_iff G).mpr w736210
    have w795580 : ∀ d ∈ G.support, ∑ j, d j = δ := by
      intro d hd
      have := w941003 (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsupp : ∀ d ∈ G.support, ∀ j, j ∉ J → d j = 0 := by
      intro d hd j hj
      by_contra w713276
      have : j ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr w713276⟩
      exact hj (MvPolynomial.mem_supported.mp w391614 this)
    have w341837 : γ ≤ b := by
      rw [Finsupp.le_def]
      intro j
      by_cases hj : j ∈ J
      · have h1 : γ j ≤ δ := w795580 γ hγ ▸
          Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (mem_univ j)
        have h2 := w023720 hj
        simp only [mem_filter, mem_univ, true_and] at h2
        omega
      · rw [hsupp γ hγ j hj]; exact Nat.zero_le _
    set b₁ := b - γ with w398912
    have hb₁ : b₁ + γ = b := tsub_add_cancel_of_le w341837
    have w703883 : ∑ j, b₁ j + δ = D := by
      have := congrArg (fun c : Fin 8 →₀ ℕ => ∑ j, c j) hb₁
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at this
      rw [w795580 γ hγ] at this
      omega
    have w213212 : ∀ d ∈ G.support.erase γ, (fun u : w421579 => w595827 (x u) ⇑(b₁ + d)) ∈ V := by
      intro d hd
      have w356450 : d ≠ γ := ne_of_mem_erase hd
      have hd' := mem_of_mem_erase hd
      have hlt : w097175.toSyn d < w097175.toSyn γ :=
        lt_of_le_of_ne (w097175.le_degree hd') (fun h => w356450 (w097175.toSyn.injective h))
      refine ih (w097175.toSyn (b₁ + d)) ?_ (b₁ + d) rfl ?_
      · rw [← hbs, ← hb₁, map_add, map_add]; exact add_lt_add_of_le_of_lt le_rfl hlt
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]; rw [w795580 d hd']; omega
    have w579418 : ∑ d ∈ G.support, G.coeff d • (fun u : w421579 => w595827 (x u) ⇑(b₁ + d)) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.coe_add,
        w135705]
      have := w405861 u u.2
      rw [w974438] at this
      calc ∑ d ∈ G.support, G.coeff d * (w595827 (x u) ⇑b₁ * w595827 (x u) ⇑d)
          = w595827 (x u) ⇑b₁ * ∑ d ∈ G.support, G.coeff d * w595827 (x u) ⇑d := by
            rw [Finset.mul_sum]; exact sum_congr rfl (fun d _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    rw [← Finset.add_sum_erase _ _ hγ, hb₁] at w579418
    have hc : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have key : G.coeff γ • (fun u : w421579 => w595827 (x u) ⇑b) ∈ V := by
      rw [eq_neg_of_add_eq_zero_left w579418]
      exact neg_mem (sum_mem (fun d hd => Submodule.smul_mem _ _ (w213212 d hd)))
    exact (Submodule.smul_mem_iff V hc).mp key

end w099071.H.w172678

namespace w099071.H

theorem w429102 : v342601 := by
  intro n τ w421579 x z δ D _ hS
  have hle : w133640 τ w421579 x D 0 ∅ ≤ Submodule.span ℂ
      (((v035323 z δ D).image (fun γ => fun u : w421579 => w595827 (x u) γ) : Finset (w421579 → ℂ)) :
        Set (w421579 → ℂ)) := by
    rw [w133640, Submodule.span_le]
    rintro f ⟨β, hβ, a, _, ha, rfl⟩
    have ha0 : a = 0 := funext fun k => Nat.le_zero.mp (ha k)
    subst ha0
    have : (fun u : w421579 => mono τ x β 0 (u : ℂ)) = fun u : w421579 => w595827 (x u) β := by
      funext u; simp [mono]
    rw [this]
    exact w172678.w136151 w421579 x z δ D hS β (Finset.Nat.mem_antidiagonalTuple.mp hβ)
  calc Module.finrank ℂ (w133640 τ w421579 x D 0 ∅) ≤ _ := Submodule.finrank_mono hle
    _ ≤ ((v035323 z δ D).image (fun γ => fun u : w421579 => w595827 (x u) γ)).card :=
        finrank_span_finset_le_card _
    _ ≤ (v035323 z δ D).card := Finset.card_image_le

end w099071.H
