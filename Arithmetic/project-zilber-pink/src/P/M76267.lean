import P.M79855

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273.S MvPolynomial
open w175273 hiding w529675
open w810138 (w300491 w529675 w613553 w499241 w814753 w816164 w102747)
open w228282 (co w982834 w833695 v918804 w247873 w570889)
open w299695 (E Le w524132 v791119 w938564 w718892)
open w399838.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w911302 {q : ℚ} (h : w399838.w123946 R q) : w399838.w384056 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, w399838.K.w891315.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := w399838.K.w891315.v308409 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ w399838.K.w891315.den p1 c' e']
theorem v331752 (li : w013658) : w097933 := fun n D μ₀ h₀ g r B 𝔲 e R ⟨w942729, w779923, w537118, sα, w439196, _⟩ => by
  obtain ⟨w595790, sd, -⟩ : w399838.w224615 B.D R := w537118.1
  replace w595790 : w524132 R := w595790
  refine ⟨w718892 3 w942729.1, w718892 3 (le_add_self.trans w779923), fun i p p' => w942054 (w911302 (w439196 i p p')) (w299695.w633640 3 R), fun t h A w160042 b i => ?_⟩
  have cd : Fintype.card ((w613553 (g + r) × w613553 (g + r)) ⊕ Fin B.D.n) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact w938564 w595790 (.add (.mul (.add (.v570375 w779923) (.v570375 w779923)) (.add (.v570375 w779923) (.v570375 w779923))) (.v570375 sd.1))
  obtain ⟨Q, hQ, ht⟩ := li _ _ _ (fromRows (of fun p i => e.ρ (Pi.single i 1) p.1 p.2) e.α) (w595790.E 1) cd
    ((Fintype.card_fin n).trans_le (w718892 1 w942729.1)) (by
      rintro (p | p) j
      exacts [w942054 (w911302 (w439196 j p.1 p.2)) (w299695.w633640 1 R), w942054 (w911302 (sα p j)) (w299695.w633640 1 R)])
  generalize hP : fromRows (of fun (p : w613553 (g + r) × w613553 (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2) e.α = P at hQ
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => by
    subst hP
    refine e.inj.2.1 x (Matrix.ext fun p p' => Eq.trans ?_ (congrFun z (.inl (p, p')))) (funext fun j => congrFun z (.inr j))
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  have w989620 : Q * P = 1 := w231635 fun v => sub_eq_zero.1 (inj _ (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQ, one_mulVec, sub_self]))
  have w236842 : ∀ p, |(w246276 ℝ P *ᵥ t) p| ≤ A := by
    subst hP
    rintro (p | p)
    · simpa [w246276, mulVec, dotProduct, mul_comm] using b p.1 p.2
    · have := congrFun (w738394.w509841 e (k := 1) (w498036 ofRealHom h)) p
      refine (abs_eq_zero.2 (ofReal_eq_zero.1 ?_)).trans_le w160042
      simpa [w246276, mulVec, dotProduct] using this
  rw [← one_mulVec t, ← show w246276 ℝ (1 : w427199 n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, ← w989620, w675402, ← mulVec_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((E 2 R : ℝ) * A) fun p _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul ?_ (w236842 p) (abs_nonneg _) (Nat.cast_nonneg _)
    have := w062816 (ht i p)
    rw [w299695.w579519] at this
    exact show |((Q i p : ℚ) : ℝ)| ≤ E 2 R by exact_mod_cast this
  · rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (v791119 w595790 (.mul (.v570375 (w299695.up cd)) (.v570375 le_rfl)))) w160042
end w837530.v821721
