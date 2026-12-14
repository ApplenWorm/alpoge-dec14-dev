module
public import P.M44444

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w774522
open MvPolynomial w439130.V.w618655

namespace w544469

variable {κ : Type}

def w667821 (H : MvPolynomial (Option κ) ℤ) : MvPolynomial κ ℤ :=
  ∑ m ∈ H.support, monomial (Finsupp.some m) (H.coeff m)

theorem w154850 {A : Type} [CommRing A] (z : κ → A) (H : MvPolynomial (Option κ) ℤ) :
    aeval (fun o => o.elim 1 z) H = aeval z (w667821 H) := by
  conv_lhs => rw [H.as_sum]
  simp only [w667821, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Finsupp.prod_option_index]
  · simp
  · intro o; simp
  · intro o a b; exact pow_add _ _ _

theorem w208155 [Fintype κ] (m : Option κ →₀ ℕ) :
    Finsupp.degree m = m none + Finsupp.degree (Finsupp.some m) := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp [Finsupp.some_apply]

theorem w179843 [Fintype κ] (k : ℕ) {m₁ m₂ : Option κ →₀ ℕ} (h₁ : Finsupp.degree m₁ = k)
    (h₂ : Finsupp.degree m₂ = k) (h : Finsupp.some m₁ = Finsupp.some m₂) : m₁ = m₂ := by
  have e₁ := w208155 m₁
  have e₂ := w208155 m₂
  rw [h] at e₁
  have hn : m₁ none = m₂ none := by omega
  ext o
  cases o with
  | none => exact hn
  | some i => simpa [Finsupp.some_apply] using DFunLike.congr_fun h i

theorem w206096 {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m : Option κ →₀ ℕ} (hm : m ∈ H.support) : Finsupp.degree m = k := by
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hm)

theorem w400402 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m₀ : Option κ →₀ ℕ} (hm₀ : m₀ ∈ H.support) : (w667821 H).coeff (Finsupp.some m₀) = H.coeff m₀ := by
  classical
  rw [w667821, coeff_sum, Finset.sum_eq_single m₀]
  · simp [coeff_monomial]
  · intro m hm w713276
    rw [coeff_monomial, if_neg]
    intro h
    exact w713276 (w179843 k (w206096 hH hm) (w206096 hH hm₀) h)
  · intro h
    exact absurd hm₀ h

theorem w001284 [DecidableEq κ] (H : MvPolynomial (Option κ) ℤ) :
    (w667821 H).support ⊆ H.support.image Finsupp.some := by
  intro m' hm'
  obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm')
  have h := support_monomial_subset hm'
  rw [Finset.mem_singleton] at h
  exact Finset.mem_image.mpr ⟨m, hm, h.symm⟩

theorem w638257 [Fintype κ] (H : MvPolynomial (Option κ) ℤ) :
    (w667821 H).totalDegree ≤ H.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (w001284 H hm')
  calc ((Finsupp.some m).sum fun _ e => e) = Finsupp.degree (Finsupp.some m) := rfl
    _ ≤ Finsupp.degree m := by rw [w208155 m]; omega
    _ ≤ H.totalDegree := le_totalDegree hm

theorem w797177 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {n : ℕ} (hd : H.totalDegree ≤ n) :
    H.support.card ≤ (n + 1) ^ (Fintype.card κ + 1) := by
  classical
  have key : ∀ m ∈ H.support, ∀ o, m o < n + 1 := fun m hm o =>
    Nat.lt_succ_of_le ((Finsupp.le_degree o m).trans ((le_totalDegree hm).trans hd))
  calc H.support.card ≤ (Fintype.piFinset fun _ : Option κ => Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) ?_ ?_
        · intro m hm
          exact Fintype.mem_piFinset.mpr fun o => Finset.mem_range.mpr (key m hm o)
        · intro m₁ _ m₂ _ h
          exact DFunLike.coe_injective h
    _ = (n + 1) ^ (Fintype.card κ + 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
          Fintype.card_option]

theorem w739264 [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k n : ℕ} (hH : H.IsHomogeneous k)
    (hc : ∀ m, (H.coeff m).natAbs ≤ n) :
    ∑ m ∈ (w667821 H).support, ((w667821 H).coeff m).natAbs ≤ H.support.card * n := by
  classical
  calc ∑ m ∈ (w667821 H).support, ((w667821 H).coeff m).natAbs
      ≤ ∑ m ∈ H.support.image Finsupp.some, ((w667821 H).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset (w001284 H)
    _ = ∑ m ∈ H.support, ((w667821 H).coeff (Finsupp.some m)).natAbs :=
        Finset.sum_image fun m₁ h₁ m₂ h₂ h => w179843 k (w206096 hH h₁) (w206096 hH h₂) h
    _ = ∑ m ∈ H.support, (H.coeff m).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [w400402 hH hm]
    _ ≤ ∑ _m ∈ H.support, n := Finset.sum_le_sum fun m _ => hc m
    _ = H.support.card * n := by rw [Finset.sum_const, smul_eq_mul]

end w544469

open w544469 in
public theorem w307107 : w544469 := by
  unfold w439130.w611278.w960669.w774522.w544469
  intro κ _ n k H w152520 hH hd hc
  classical
  have w462571 : (n + 1) ^ (Fintype.card κ + 1) * (n + 1) = (n + 1) ^ (Fintype.card κ + 2) := by
    rw [← pow_succ]
  have hn : n ≤ (n + 1) ^ (Fintype.card κ + 2) :=
    calc n ≤ (n + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (n + 1) ^ (Fintype.card κ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨w667821 H, ?_, ?_, fun A _ z => w154850 z H⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp w152520
    intro h0
    have h := w400402 hH (mem_support_iff.mpr hm)
    exact hm (by simpa [h0] using h.symm)
  · refine And.intro ((w638257 H).trans (hd.trans hn)) ?_
    calc ∑ m ∈ (w667821 H).support, ((w667821 H).coeff m).natAbs ≤ H.support.card * n := w739264 hH hc
      _ ≤ (n + 1) ^ (Fintype.card κ + 1) * (n + 1) := Nat.mul_le_mul (w797177 hd) (by omega)
      _ = (n + 1) ^ (Fintype.card κ + 2) := w462571
      _ ≤ 2 ^ (n + 1) ^ (Fintype.card κ + 2) := (Nat.lt_two_pow_self (n := _)).le

end w439130.w611278.w960669.w774522
