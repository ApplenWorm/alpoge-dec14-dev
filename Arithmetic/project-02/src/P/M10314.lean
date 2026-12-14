import P.M51030

noncomputable section

open MvPolynomial Matrix

namespace w439130.w705092.w151119.w438592.v647082.w711170

open w424712

variable {R : Type*} [CommRing R]

private theorem w752782 {α μ : Fin 3 →₀ ℕ} {j : Fin 3}
    (hμ : ∑ i, μ i = ∑ i, α i + 1) (h : w144928 α μ = j) : α j < μ j := by
  unfold w144928 at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hμ
  split_ifs at h with h0 h1 <;> subst h
  · exact h0
  · exact h1
  · simp only [not_lt] at h0 h1
    show α 2 < μ 2
    omega

private theorem w608486 {n : ℕ} {α : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    (w637940 n α F j).IsHomogeneous (n - (α j + 1)) := by
  unfold w637940
  refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  split_ifs with h
  · rw [Finset.mem_finsuppAntidiag] at hμ
    have hlt := w752782 (hμ.1.trans hα.symm) h
    refine isHomogeneous_monomial _ ?_
    have hsum := hμ.1
    rw [Fin.sum_univ_three] at hsum
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    rw [Fin.sum_univ_three] at hα
    fin_cases j <;> simp at hlt ⊢ <;> omega
  · exact isHomogeneous_zero _ _ _

private theorem w234410 {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R)}
    {d : Fin 3 → ℕ} (h : ∀ i j, (M i j).IsHomogeneous (d j)) :
    M.det.IsHomogeneous (d 0 + d 1 + d 2) := by
  have e : ∀ {p : MvPolynomial (Fin 3) R} {a b : ℕ}, p.IsHomogeneous a → a = b →
      p.IsHomogeneous b := fun h e => e ▸ h
  rw [det_fin_three]
  refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact e (((h _ _).mul (h _ _)).mul (h _ _)) (by omega)

theorem w258473 {δ : ℕ} (hδ : 2 ≤ δ) {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (r : w530066 δ) :
    (w678364 δ G r).IsHomogeneous (2 * δ - 4) := by
  rcases r with ⟨i, β, hβ⟩ | ⟨α, hα⟩
  · unfold w858932 at hβ
    split_ifs at hβ with h3
    · rw [Finset.mem_finsuppAntidiag] at hβ
      have := (isHomogeneous_monomial (1 : R)
        (show β.degree = δ - 3 by rw [Finsupp.degree_eq_sum]; exact hβ.1)).mul (hG.pderiv (i := i))
      simp only [w678364]
      convert this using 1
      omega
    · simp at hβ
  · rw [Finset.mem_finsuppAntidiag] at hα
    have hα' : ∑ i, α i = δ - 2 := hα.1
    have hα3 : α 0 + α 1 + α 2 = δ - 2 := by rw [← Fin.sum_univ_three]; exact hα'
    simp only [w678364]
    have := w234410 (M := w326265 (δ - 1) α fun i => pderiv i G)
      (d := fun j => δ - 1 - (α j + 1)) (fun i j => w608486 (by omega) _ j)
    convert this using 1
    omega

private def w078959 (k : ℕ) (p : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) :
    Prop :=
  ∀ γ, (p.coeff γ).IsHomogeneous k

variable {p q : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)} {k l : ℕ}

private theorem w078959.add (hp : w078959 k p) (hq : w078959 k q) :
    w078959 k (p + q) := fun γ => (hp γ).add (hq γ)

private theorem w078959.v121055 (hp : w078959 k p) (hq : w078959 k q) :
    w078959 k (p - q) := fun γ => by
  rw [MvPolynomial.coeff_sub]; exact (hp γ).sub (hq γ)

private theorem w078959.mul (hp : w078959 k p) (hq : w078959 l q) :
    w078959 (k + l) (p * q) := fun γ => by
  rw [MvPolynomial.coeff_mul]; exact IsHomogeneous.sum _ _ _ fun x _ => (hp x.1).mul (hq x.2)

private theorem w802120 {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))
    (h : ∀ i ∈ s, w078959 k (f i)) : w078959 k (∑ i ∈ s, f i) := fun γ => by
  rw [MvPolynomial.coeff_sum]; exact IsHomogeneous.sum _ _ _ fun i hi => h i hi γ

private theorem w271878 {s : Fin 3 →₀ ℕ} {a : MvPolynomial (Fin 3 →₀ ℕ) ℤ}
    (ha : a.IsHomogeneous k) : w078959 k (monomial s a) := fun γ => by
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [ha, isHomogeneous_zero _ _ _]

private theorem w078959.v282541 (hp : w078959 k p) (i : Fin 3) :
    w078959 k (pderiv i p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine w802120 _ _ fun s _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine w271878 ?_
  rw [← nsmul_eq_mul', ← mem_homogeneousSubmodule]
  exact nsmul_mem ((mem_homogeneousSubmodule _ _).2 (hp s)) _

private theorem w078959.w637940 (hp : w078959 k p) (n : ℕ)
    (α : Fin 3 →₀ ℕ) (j : Fin 3) : w078959 k (w637940 n α p j) := by
  unfold w424712.w637940
  refine w802120 _ _ fun μ _ => ?_
  split_ifs
  · exact w271878 (hp μ)
  · exact fun _ => isHomogeneous_zero _ _ _

private theorem w930356
    {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))}
    (h : ∀ i j, w078959 1 (M i j)) : w078959 3 M.det := by
  rw [det_fin_three]
  refine w078959.v121055 (w078959.add (w078959.add
    (w078959.v121055 (w078959.v121055 ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact ((h _ _).mul (h _ _)).mul (h _ _)

private theorem w808622 (δ : ℕ) : w078959 1 (w688034 δ) :=
  w802120 _ _ fun _ _ => w271878 (isHomogeneous_X _ _)

private def w998731 {δ : ℕ} : w530066 δ → ℕ
  | .inl _ => 1
  | .inr _ => 3

private theorem w679925 (δ : ℕ) (r : w530066 δ) :
    w078959 (w998731 r) (w678364 δ (w688034 δ) r) := by
  rcases r with ⟨i, β⟩ | α
  · have := (w271878 (s := β.1) (isHomogeneous_one _ _)).mul
      ((w808622 δ).v282541 i)
    simpa [w678364, w998731] using this
  · exact w930356 fun i j => ((w808622 δ).v282541 i).w637940 _ _ _

private theorem w958039 {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ c, w998731 (w931047 δ c) = 3 * (δ - 1) ^ 2 := by
  rw [Equiv.sum_comp (w931047 δ) w998731, Fintype.sum_sum_type]
  simp only [w998731, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul, mul_one, w997858, w570022]
  rcases Nat.lt_or_ge δ 3 with h | h
  · obtain rfl : δ = 2 := by omega
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 * 3 : ℕ) : ℚ) = ((3 * (k + 2) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [key, key]; push_cast; ring
    exact_mod_cast this

theorem w044446 {δ : ℕ} (hδ : 2 ≤ δ) :
    (w376779 δ).IsHomogeneous (3 * (δ - 1) ^ 2) := by
  have hentry : ∀ c γ, ((w383514 δ (w688034 δ)) c γ).IsHomogeneous
      (w998731 (w931047 δ c)) :=
    fun c γ => w679925 δ (w931047 δ c) γ.1
  rw [← w958039 hδ]
  unfold w376779
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, ← mem_homogeneousSubmodule]
  refine zsmul_mem ?_ _
  rw [mem_homogeneousSubmodule]
  have := IsHomogeneous.prod Finset.univ (fun i => w383514 δ (w688034 δ) (σ i) i)
    (fun i => w998731 (w931047 δ (σ i))) (fun i _ => hentry _ _)
  rwa [Equiv.sum_comp σ (fun c => w998731 (w931047 δ c))] at this

end w439130.w705092.w151119.w438592.v647082.w711170
