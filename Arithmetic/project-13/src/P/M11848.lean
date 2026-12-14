import P.M23309

section

noncomputable section
namespace w439130.v896959
open MvPolynomial NumberField
open w357961.w560388.w574028 (ex w179394)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def w351462 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def w488775 (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem w730050 : w351462 (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem w351462.mono (hf : w351462 f n) (h : n ≤ n') : w351462 f n' := ⟨hf.1, hf.2.trans h⟩
theorem w351462.mul (hf : w351462 f n) (hg : w351462 g n') : w351462 (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem w351462.pow (hf : w351462 f n) (e : ℕ) : w351462 (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact w730050
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem w351462.w236842 (hf : w351462 f n) (h : n ≤ n') : w488775 f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem w488775.v121055 (hf : w488775 f n c) (hg : w488775 g n c') : w488775 (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem w488775.mono (hf : w488775 f n c) (h : c ≤ c') : w488775 f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem w779849 (x : 𝓞 F) : 0 ≤ w168457 x := Real.log_nonneg (le_max_left _ _)
theorem w796135 (x : ℤ) : 0 ≤ v023688 x := Real.log_nonneg (le_max_left _ _)

theorem w170482 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem w047811 (x : 𝓞 F) : v023688 (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * w168457 x := by
  unfold v023688 w168457
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((w170482 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

end Field

end w439130.v896959
