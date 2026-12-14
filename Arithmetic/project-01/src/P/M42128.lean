import P.M29136

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

variable {F : Type} [Field F] {γ : Type} [Fintype γ] {s : ℕ}

private def w879643 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w533389 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    w879643 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem w205040 {σ : Type} (P Q : MvPolynomial σ ℤ) : w879643 (P + Q) ≤ w879643 P + w879643 Q := by
  classical
  rw [w533389 (P + Q) support_add, w533389 P Finset.subset_union_left,
    w533389 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w827181 {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    w879643 (∑ i ∈ S, P i) ≤ ∑ i ∈ S, w879643 (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [w879643]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w205040 _ _).trans (Nat.add_le_add_left ih _)

private theorem w697656 {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : w879643 (monomial n a) ≤ a.natAbs := by
  classical
  rw [w533389 _ support_monomial_subset]
  simp

private def w222893 (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)

private def w176741 (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)

private theorem w285308 (m : γ ⊕ Fin s →₀ ℕ) :
    ((w222893 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [w222893]

private theorem w792894 (m : γ ⊕ Fin s →₀ ℕ) :
    ((w176741 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [w176741]

private def w809924 (c : γ → F) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
private theorem w276559 {A : Type} [CommRing A] [Algebra F A] (c : γ → F) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : w021680 (algebraMap F A ∘ c) x p = aeval x (w809924 c p) := by
  have h : w021680 (algebraMap F A ∘ c) x = (aeval x).toRingHom.comp (w809924 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w021680, w809924]
    · rintro (k | i) <;> simp [w021680, w809924]
  exact RingHom.congr_fun h p

omit [Fintype γ] in
private theorem w195703 (c : γ → F) (t : Fin s → F) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w021680 c t p = eval t (w809924 c p) := by
  simpa [coe_aeval_eq_eval] using w276559 c t p

private theorem w887169 (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    w809924 c (monomial m a) = monomial (w176741 m) (aeval c (monomial (w222893 m) a)) := by
  rw [w809924, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [w222893, w176741, map_prod, map_pow, mul_assoc]

private theorem w863934 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w809924 c q = ∑ m ∈ q.support, monomial (w176741 m) (aeval c (monomial (w222893 m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [w887169]

open Classical in
private def w171812 (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if w176741 m = α then monomial (w222893 m) (q.coeff m) else 0

private theorem w407362 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (w809924 c q).coeff α = aeval c (w171812 q α) := by
  classical
  rw [w863934, w171812, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all

private theorem w266553 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (w809924 c q).totalDegree ≤ q.totalDegree := by
  rw [w863934]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((w792894 m).trans (le_totalDegree hm))

private theorem w785812 {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : v992012 e q) (α : Fin s →₀ ℕ) :
    v992012 e (w171812 q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((w285308 m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (w827181 _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact w697656 _ _
    · simp [w879643]

omit [Fintype γ] in
private theorem w644490 {c : γ → F} {t : Fin s → F} (ϑ : F)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, w021680 c t (p.coeff k) = 0) : w930919 c t ϑ p = 0 := by
  simp [w930919, Polynomial.eval₂_eq_sum_range, h]

omit [Fintype γ] in
private theorem w155648 {K : Type} [Field K] [Algebra F K] {c : γ → F} {T : Fin s → K}
    (hT : AlgebraicIndependent F T) (t : Fin s → F) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : w021680 (algebraMap F K ∘ c) T p = 0) : w021680 c t p = 0 := by
  rw [w276559] at hp
  rw [w195703, (map_eq_zero_iff _ hT).mp hp, map_zero]

private theorem w010388 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2

theorem w025850 : w038515 := by
  intro _ a G hG hinv hquot F γ _ _ _ s g W f c H K _ _ T Θ t ϑ hγ w939007 hW hf hH hc hT w981598 w159613 w915670 w074644
  obtain ⟨q, b', hq, -, w190203, hqb⟩ := hinv g K γ (Fin s) (algebraMap F K ∘ c) T Θ W f w939007 hW hf w981598 w159613 w915670
  by_cases w850416 : w930919 c t ϑ f = 0
  swap
  · exact Or.inr w850416
  left
  set R := Polynomial.C q - b' * f with hR
  have w245098 := Polynomial.modByMonic_add_div R W
  have w199998 : w930919 (algebraMap F K ∘ c) T Θ R = 0 := by
    simp only [w930919, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have w129993 : w930919 (algebraMap F K ∘ c) T Θ (R %ₘ W) = 0 := by
    rw [← w245098] at w199998
    simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul] at w199998 w981598 ⊢
    rwa [w981598, zero_mul, add_zero] at w199998
  have w639332 := w159613 (R %ₘ W) (Polynomial.degree_modByMonic_lt R w939007) w129993
  have w546871 : w930919 c t ϑ (R %ₘ W) = 0 :=
    w644490 ϑ fun k => w155648 hT t (w639332 k)
  have hqt : w021680 c t q = 0 := by
    have w153141 : w930919 c t ϑ R = 0 := by
      rw [← w245098]
      simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul] at w546871 w074644 ⊢
      rw [w546871, w074644, zero_mul, add_zero]
    simp only [w930919, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at w153141 w850416
    rwa [w850416, mul_zero, sub_zero] at w153141
  have w547274 : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (w010388 hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((w547274 g).trans (w547274 (G g))) 1)) (w010388 hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have w885552 : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨w809924 c q, fun h0 => w190203 ?_, ?_, fun α => ?_, ?_⟩
  · rw [w276559, h0, map_zero]
  · exact (w266553 c q).trans (hq.1.trans ((w547274 _).trans (w547274 _)))
  · have hQ : w913216 (G g) c (aeval c (w171812 q α)) :=
      ⟨w171812 q α, 1, w785812 hq α, by simp [v992012, Nat.one_le_two_pow], by simp, by simp⟩
    rw [w407362]
    refine (hquot (G g) F γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right w885552 (by linarith)
  · rw [← w195703]
    exact hqt

end w439130.v262029.v819083.w964330
