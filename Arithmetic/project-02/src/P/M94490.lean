import P.M60893

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w042432 {R : Type} [CommRing R] {k : ℕ} {φ f : R⸨X⸩} (hφ : w371391 k φ) (hf : w371391 (k + 1) f) :
    ∃ e : v167553 k → R, ∀ (ρ : R →+* ℂ) (A : Subalgebra ℂ ℂ⸨X⸩) (φ' f' : A) (c : v167553 k → ℂ), φ'.1 = φ.map ρ →
      f'.1 = f.map ρ → v294300 c φ' f' = 0 → c = ρ ∘ e := by
  obtain ⟨e, he⟩ := w387862 (s := Finset.univ) w643323.injOn
    (fun p _ => w915372 hφ hf p) (f ^ k - φ ^ (k + 1))
  refine ⟨e, fun ρ A φ' f' c h₁ h₂ h₃ => funext fun p => (sub_eq_zero.1 ?_).symm⟩
  have h₄ := (w808340 c φ' f').symm.trans (congrArg Subtype.val h₃)
  rw [h₁, h₂] at h₄
  refine w406282 (s := Finset.univ) (m := -1) (c := fun p => (ρ ∘ e) p - c p) w643323.injOn
    (fun p _ => w915372 (hφ.map ρ) (hf.map ρ) p) (fun q hq _ => ?_) p (Finset.mem_univ p) (by omega)
  have h₅ : ∑ j : v167553 k, ((ρ ∘ e) j - c j) • (φ.map ρ ^ (j.1.1 : ℕ) * f.map ρ ^ (j.1.2 : ℕ)) =
      v878620 ρ (f ^ k - φ ^ (k + 1) + ∑ j : v167553 k, e j • (φ ^ (j.1.1 : ℕ) * f ^ (j.1.2 : ℕ))) := by
    simp only [map_add, map_sub, map_sum, w244130, map_mul, map_pow, sub_smul, Finset.sum_sub_distrib,
      Function.comp_apply]
    simp only [v435909]
    rw [eq_neg_of_add_eq_zero_left h₄]
    abel
  rw [h₅, v435909, HahnSeries.map_coeff, he q hq, map_zero]

end w439130.w705092.w742786
