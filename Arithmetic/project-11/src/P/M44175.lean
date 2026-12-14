import P.M10991
import P.M39600

noncomputable section
namespace w403962.w897473
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

private theorem w546287 (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    v545052 K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _) ![v545052 K g, v545052 K h] c :=
  w629054 (v545052 K).toRingHom c g h

private def w065428 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map w186276 f).IsWeightedHomogeneous (w814969 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (w814969 a) (p * e) ∧
    (eval₂ (WittVector.map C) (w579048 p K) f).coeff 0 =
      v545052 K (map w186276 f) ∧
    (eval₂ (WittVector.map C) (w579048 p K) f).coeff 1 =
      ∑ j, v545052 K (pderiv j (map w186276 f) ^ p) * X (j, 1) + v545052 K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map w186276 f) ^ p * X j ^ (p - 1) -
      map w186276 f ^ (p - 1) * pderiv j (map w186276 f)

private theorem w595607 (e : ℕ) : w065428 p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

private theorem w525750 (c : WittVector p K) : w065428 p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, by simp [v545052, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, v545052, rename_C]
  rfl

private theorem w006103 (i : Fin 3) : w065428 p K a (w814969 a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    by simp [w579048, v545052], ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [w579048, v545052, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem w065428.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : w065428 p K a e g) (hh : w065428 p K a e h) :
    w065428 p K a e (g + h) := by
  obtain ⟨hg0, C1, w821773, hg1, hg2, hg3⟩ := hg
  obtain ⟨w767044, w171972, w221389, w420040, w004599, w331345⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add w767044,
    C1 + w171972 + eval₂Hom (Int.castRingHom _) ![map w186276 g, map w186276 h]
      (w183744 p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (w821773.add w221389).add
      (w099225 (w306942 p) hg0 w767044)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, w420040, map_add, map_add]
  · rw [eval₂_add, w059716, hg1, w420040, hg2, w004599, map_add (map w186276),
      ← w546287]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map w186276), map_add, map_add, hg3, w331345, w621623,
      w631374, w045935]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem w065428.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : w065428 p K a e₁ g) (hh : w065428 p K a e₂ h) :
    w065428 p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, w821773, hg1, hg2, hg3⟩ := hg
  obtain ⟨w767044, w171972, w221389, w420040, w004599, w331345⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul w767044,
    map w186276 g ^ p * w171972 + map w186276 h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have w456038 := (hg0.pow p).mul w221389
    have w475049 := (w767044.pow p).mul w821773
    rw [smul_eq_mul, ← mul_add] at w456038
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at w475049
    exact w456038.add w475049
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, w420040, map_mul, map_mul]
  · rw [eval₂_mul, v560718, hg1, w420040, hg2, w004599]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have w462571 (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map w186276)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, w331345, mul_zero, add_zero,
      add_pow_char]
    simp only [w462571]
    ring

private theorem w065428.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : w065428 p K a e g) (n : ℕ) : w065428 p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using w525750 (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem w343874 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    w065428 p K a (Finsupp.weight (w814969 a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (w814969 a) m =
      0 + (m 0 * w814969 a 0 + m 1 * w814969 a 1 + m 2 * w814969 a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact (w525750 c).mul ((((w006103 0).pow _).mul ((w006103 1).pow _)).mul
    ((w006103 2).pow _))

theorem w904364 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (w814969 a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (w814969 a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w579048 p K) f).coeff 0 =
        v545052 K (MvPolynomial.map w186276 f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w579048 p K) f).coeff 1 =
        ∑ j, v545052 K (MvPolynomial.pderiv j (MvPolynomial.map w186276 f) ^ p) *
          MvPolynomial.X (j, 1) + v545052 K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map w186276 f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map w186276 f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map w186276 f) := by
  have key : w065428 p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => w065428.add) (w595607 e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using w343874 (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end w403962.w897473
