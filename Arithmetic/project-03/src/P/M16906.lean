import P.M57774
import P.M50379

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial

namespace w915145

variable {g M : ℕ}

def w115906 (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M × w935068 g M)
    (P : MvPolynomial (Fin g) ℂ) (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  eval (fun j => ((n.1 j + ((c.1.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) + Complex.I * ((n.2 j + ((c.2.1 j : ℕ) : ℝ) / M : ℝ) : ℂ))
      P *
    w745677 τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) (fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M) *
    w745677 τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) (fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M)

theorem w856014 (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M × w935068 g M)
    (P : MvPolynomial (Fin g) ℂ) : v259780 τ c P = ∑' n, w115906 τ c P n := rfl

def w464742 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : w935068 g M) (n : Fin g → ℤ) : ℂ :=
  w223043 s (fun j => n j + ((e.1 j : ℕ) : ℝ) / M) *
    w745677 τ (fun j => ((e.2 j : ℕ) : ℂ) / M) (fun j => n j + ((e.1 j : ℕ) : ℝ) / M)

theorem w817978 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : w935068 g M) :
    w970752 s M τ 0 e = ∑' n, w464742 s τ e n := by
  unfold w970752 w909634 w464742
  simp only [Pi.zero_apply, zero_add]

theorem w222449 (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (e : w935068 g M) : Summable fun n => ‖w464742 s τ e n‖ :=
  w153136 s hτ _ _

theorem w028446 {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M × w935068 g M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    w115906 τ c (∏ i ∈ s, X (l i)) n = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (w464742 (t.val.map l) τ c.1 n.1 * w464742 ((s \ t).val.map l) τ c.2 n.2) := by
  simp only [w115906, w464742, map_prod, eval_X]
  rw [Finset.prod_add, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [w223043, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  ring

theorem w147680 {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (c : w935068 g M × w935068 g M) :
    Summable (w115906 τ c (∏ i ∈ s, X (l i))) := by
  rw [funext (w028446 s l τ c)]
  exact summable_sum fun t _ => (summable_mul_of_summable_norm (w222449 _ hτ _)
    (w222449 _ hτ _)).mul_left _

theorem w006693 (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M × w935068 g M)
    (P Q : MvPolynomial (Fin g) ℂ) : w115906 τ c (P + Q) = w115906 τ c P + w115906 τ c Q := by
  funext n
  simp only [w115906, map_add, Pi.add_apply]
  ring

theorem w770041 (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M × w935068 g M)
    (a : ℂ) (P : MvPolynomial (Fin g) ℂ) : w115906 τ c (C a * P) = fun n => a * w115906 τ c P n := by
  funext n
  simp only [w115906, map_mul, eval_C]
  ring

theorem w229105 (m : Fin g →₀ ℕ) (a : ℂ) :
    monomial m a = C a * ∏ i ∈ Finset.univ.sigma fun j => Finset.range (m j), X (R := ℂ) i.1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_sigma]
  simp only [Finset.prod_const, Finset.card_range]

theorem w344174 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (c : w935068 g M × w935068 g M) (P : MvPolynomial (Fin g) ℂ) :
    Summable (w115906 τ c P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [w229105, w770041]
    exact (w147680 _ _ hτ c).mul_left a
  | add P Q hP hQ =>
    rw [w006693]
    exact hP.add hQ

end w915145

open w915145 in
theorem w556792 : w915145 := by
  intro g M τ c hτ
  refine ⟨⟨fun P Q => ?_, fun a P => ?_⟩, fun ι _ s l => ?_⟩
  · rw [w856014, w856014, w856014, w006693]
    exact (w344174 hτ c P).tsum_add (w344174 hτ c Q)
  · rw [w856014, w856014, smul_eq_C_mul, w770041, smul_eq_mul]
    exact tsum_mul_left
  · rw [w856014, funext (w028446 s l τ c)]
    rw [Summable.tsum_finsetSum fun t _ => (summable_mul_of_summable_norm (w222449 _ hτ _)
      (w222449 _ hτ _)).mul_left _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_mul_left, w817978, w817978,
      tsum_mul_tsum_of_summable_norm (w222449 _ hτ _) (w222449 _ hτ _)]

end w439130.w611278.w960669
