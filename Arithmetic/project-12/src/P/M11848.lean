module
public import P.M23309

@[expose] public section

noncomputable section
namespace w439130.v896959
open MvPolynomial NumberField
open w357961.w560388.w574028 (ex w179394)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def w351462 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def w488775 (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem w642993 (x : σ) : w351462 (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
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
theorem w478192 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, w351462 (F i) n) :
    w351462 (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact w730050
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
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

theorem w454352 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : w351462 (w857491 r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := w478192 (n := r ^ 2) Finset.univ (F := fun j => (X (v574918.u v j) : MvPolynomial (v574918 r) ℤ) ^ ex r j)
    fun j _ => ((w642993 _).pow _).mono (by rw [mul_one]; exact (w179394 hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem w744550 {r : ℕ} (hr : 1 ≤ r) : w351462 (w464261 r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := w478192 (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (v574918.u v j) : MvPolynomial (v574918 r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := w478192 (n := r ^ 2) Finset.univ
        (F := fun j => (X (v574918.u v j) : MvPolynomial (v574918 r) ℤ) ^ (ex r j - 1))
        fun j _ => ((w642993 _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (w179394 hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem w377874 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : w488775 (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have w857491 := fun v => hP ▸ w454352 hr1 v
  have w902116 := hP ▸ w744550 hr1
  have x := fun y : v574918 r => w642993 y
  have w698452 := fun y : v574918 r => (x y).w236842 (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((w698452 v574918.v604374).v121055 (((w857491 0).mul ((w857491 2).mul (x (v574918.q 1)))).w236842 (by omega))).v121055
      (((w857491 0).mul ((((x v574918.v641011).pow r).mul (w857491 1)).mul (x (v574918.q 2)))).w236842 (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (w698452 v574918.w277002).v121055 ((((w857491 1).mul ((w857491 2).mul (x (v574918.q 0)))).w236842 (n' := 6 * r ^ 4) (by omega)).v121055
      (((w857491 1).mul ((((x v574918.v599770).pow r).mul (w857491 0)).mul (x (v574918.q 2)))).w236842 (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((w698452 v574918.a).v121055 ((((x v574918.v599770).pow r).mul (x v574918.v604374)).w236842 (by omega))).mono (by norm_num)
  · exact ((w698452 v574918.b).v121055 ((((x v574918.v641011).pow r).mul (x v574918.w277002)).w236842 (by omega))).mono (by norm_num)
  · have := ((w698452 v574918.c).v121055 (w698452 v574918.a)).v121055 (w698452 v574918.b)
    rw [sub_sub] at this
    exact this
  · have := ((w698452 v574918.m).v121055 (((x v574918.s).mul (x v574918.b)).w236842 (by omega))).v121055 (((x v574918.t).mul (x v574918.a)).w236842 (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((w698452 v574918.v034202).v121055 (w902116.w236842 (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem w779849 (x : 𝓞 F) : 0 ≤ w168457 x := Real.log_nonneg (le_max_left _ _)
theorem w796135 (x : ℤ) : 0 ≤ v023688 x := Real.log_nonneg (le_max_left _ _)
theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w627752
  linarith

theorem w291279 (x y : ℤ) : v023688 (x * y) ≤ v023688 x + v023688 y := by
  unfold v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem w170482 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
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
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((w170482 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem w554188 {c : ℤ} (hc : |c| ≤ 3) : w168457 (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold w168457
  linarith
end Field

end w439130.v896959
