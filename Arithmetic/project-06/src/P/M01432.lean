module
public import P.M91553

@[expose] public section
namespace w387988

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

theorem w854121 {l : ℕ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ w470203 S l) :
    x * y ∈ w470203 S l := by
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨x * c, S.mul_mem hx hc, by ring⟩

theorem w047692.add (hP : w047692 N I P) (hQ : w047692 N I Q) :
    w047692 N I fun τ => P τ + Q τ := by
  intro m
  have key : ∀ τ, (P τ + Q τ).coeff m = (P τ).coeff m + (Q τ).coeff m := fun τ => by simp
  simpa only [key] using (hP m).add (hQ m)

theorem w047692.v121055 (hP : w047692 N I P) (hQ : w047692 N I Q) :
    w047692 N I fun τ => P τ - Q τ := by
  intro m
  simpa only [MvPolynomial.coeff_sub] using (hP m).v121055 (hQ m)

theorem w047692.v078602 {ι : Type*} (s : Finset ι) {P : ι → ℍ → MvPolynomial σ ℂ}
    (h : ∀ i ∈ s, w047692 N I (P i)) : w047692 N I fun τ => ∑ i ∈ s, P i τ := by
  intro m
  simpa only [MvPolynomial.coeff_sum] using w431735.v078602 s fun i hi => h i hi m

theorem w373945 (i : σ) : w047692 N S.toAddSubgroup fun _ => MvPolynomial.X i := by
  intro m
  classical
  simp only [MvPolynomial.coeff_X]
  split_ifs
  · exact w431735.const S.one_mem
  · exact w431735.const S.zero_mem

theorem w341045 {f : ℍ → ℂ} (hf : w431735 N I f) :
    w047692 N I fun τ => (MvPolynomial.C (f τ) : MvPolynomial σ ℂ) := by
  intro m
  classical
  simp only [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact w431735.const I.zero_mem

theorem w047692.w396044 (l : ℕ) (hP : w047692 N S.toAddSubgroup P) :
    w047692 N (w470203 S l) fun τ => (l : MvPolynomial σ ℂ) * P τ := by
  intro m
  obtain ⟨A, β, hβ, w424745, hsum⟩ := hP m
  have key : ∀ τ, ((l : MvPolynomial σ ℂ) * P τ).coeff m = l * (P τ).coeff m := fun τ => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℂ)) l, MvPolynomial.coeff_C_mul]
  refine ⟨A, fun n => l * β n, fun n => ⟨β n, hβ n, rfl⟩, ?_, fun τ => ?_⟩
  · simp only [key]
    exact mdifferentiable_const.mul w424745
  · simp only [key]
    convert (hsum τ).mul_left (l : ℂ) using 1
    · ext n; ring
    · ring

theorem w047692.rename {σ' : Type*} {e : σ → σ'} (he : Function.Injective e)
    (hP : w047692 N I P) :
    w047692 N I fun τ => MvPolynomial.rename e (P τ) := by
  intro m
  by_cases hm : ∃ u, Finsupp.mapDomain e u = m
  · obtain ⟨u, rfl⟩ := hm
    simpa only [MvPolynomial.coeff_rename_mapDomain e he] using hP u
  · push Not at hm
    have h0 : ∀ τ, (MvPolynomial.rename e (P τ)).coeff m = 0 := fun τ =>
      MvPolynomial.coeff_rename_eq_zero e (P τ) m fun u hu => absurd hu (hm u)
    simp only [h0]
    exact w431735.const I.zero_mem

end w387988
