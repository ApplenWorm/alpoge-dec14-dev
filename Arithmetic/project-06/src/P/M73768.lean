module
public import P.M41613
public import P.M06258
public import P.M98041

@[expose] public section

noncomputable section
namespace w439130.w534333
open MvPolynomial w439130.V w439130.V.w618655

namespace v834990

section Size
variable {σ : Type}

theorem w775440 {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc : v992012 h (X i * c)) :
    v992012 h c :=
  w450958.w044159 (fun b => b + Finsupp.single i 1) (add_left_injective _)
    (fun b => by rw [mul_comm, coeff_mul_X]) (fun b => by rw [map_add]; exact Nat.le_add_right _ _) hc

theorem w527922 {h : ℕ} (i : σ) :
    ∀ (a : ℕ) {c : MvPolynomial σ ℤ}, v992012 h (X i ^ a * c) → v992012 h c
  | 0, c, hc => by simpa using hc
  | a + 1, c, hc => w527922 i a (w775440 i (by rwa [pow_succ', mul_assoc] at hc))

theorem w329716 {h a : ℕ} {i : σ} {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : v992012 h c)
    (hd : X i ^ a ∣ c) : a ≤ h := by
  obtain ⟨d, rfl⟩ := hd
  have w579870 : d ≠ 0 := by rintro rfl; exact hc0 (mul_zero _)
  have := hc.1
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) w579870, totalDegree_X_pow] at this
  omega

theorem w869087 {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : v992012 h c) :
    ∃ a c', a ≤ h ∧ c = X i ^ a * c' ∧ v992012 h c' ∧ ¬ X i ∣ c' := by
  classical
  have hex : ∃ a, ¬ X i ^ (a + 1) ∣ c := ⟨h, fun hd => by have := w329716 hc0 hc hd; omega⟩
  set a := Nat.find hex with ha
  have hdvd : X i ^ a ∣ c := by
    rcases Nat.eq_zero_or_eq_succ_pred a with h0 | h1
    · rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨c', hc'⟩ := hdvd
  refine ⟨a, c', w329716 hc0 hc ⟨c', hc'⟩, hc', w527922 i a (hc' ▸ hc), ?_⟩
  rintro ⟨e, rfl⟩
  exact Nat.find_spec hex ⟨e, by rw [pow_succ, mul_assoc]; exact hc'⟩

end Size

section Field
variable {K : Type} [Field K] {n : ℕ}

theorem w713358 {S : Subring K} {z : Fin n → K} (hz : ∀ j, z j ∈ S) (c : MvPolynomial (Fin n) ℤ) :
    aeval z c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C m => simpa using S.intCast_mem m
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

theorem w854409 [CharZero K] {h : ℕ} {z : Fin n → K} (i : Fin n) {a : K}
    (hz : AlgebraicIndependent ℚ z) (ha : w854558 h z a) :
    ∃ p : Polynomial (MvPolynomial (Fin n) ℤ), (p.map (aeval z).toRingHom).eval a = 0 ∧
      (∀ l, v992012 h (p.coeff l)) ∧ ∃ l, ¬ X i ∣ p.coeff l := by
  classical
  obtain ⟨H, w152520, w954584, w627908⟩ := ha
  set q := optionEquivLeft ℤ (Fin n) H with hq
  have hqb := (w450958.w670129 w954584).2
  have w190203 : q ≠ 0 := by
    rw [hq]; exact fun h0 => w152520 ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  obtain ⟨l₀, hl₀⟩ : ∃ l, q.coeff l ≠ 0 := by
    by_contra w264725; push_neg at w264725; exact w190203 (Polynomial.ext fun l => by simp [w264725 l])
  have hex : ∃ a, ¬ ∀ l, X i ^ (a + 1) ∣ q.coeff l :=
    ⟨h, fun hd => by have := w329716 hl₀ (hqb l₀) (hd l₀); omega⟩
  set e := Nat.find hex with he
  have hdvd : ∀ l, X i ^ e ∣ q.coeff l := by
    rcases Nat.eq_zero_or_eq_succ_pred e with h0 | h1
    · intro l; rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨p, hp⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hdvd
  have hcoeff : ∀ l, q.coeff l = X i ^ e * p.coeff l := fun l => by
    rw [hp, Polynomial.coeff_C_mul]
  refine ⟨p, ?_, fun l => w527922 i e ((hcoeff l) ▸ hqb l), ?_⟩
  · have h1 := w439130.V.w214750.v879065.w828372.w875049 z a H
    rw [w627908, ← hq, hp, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    simpa using pow_ne_zero e (hz.ne_zero i)
  · obtain ⟨l, hl⟩ := not_forall.mp (Nat.find_spec hex)
    refine ⟨l, fun ⟨d, hd⟩ => hl ⟨d, ?_⟩⟩
    rw [pow_succ, mul_assoc, ← hd]; exact hcoeff l

end Field

end v834990

end w439130.w534333
