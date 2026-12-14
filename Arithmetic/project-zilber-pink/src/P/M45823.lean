import P.M87807
import P.M79974
import P.M02019

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.M.w038706
open MvPolynomial Set Function w581521.w934757
variable {k R κ : Type} [Field k] [CommRing R] [Algebra k R] {O : Subring k}

section
open w060607 w693945
open Fintype (card)
variable {B b : ℕ} (o : w524132 B)
variable (O b) in
def w230929 : Prop := ∀ (σ ν : Type) [Fintype σ] [Fintype ν] (M : ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
  (∀ l, v071449 b (map O.subtype (M l))) → ∀ (x : ν → MvPolynomial σ k) (c : MvPolynomial σ O),
    ∑ l, map O.subtype (M l) * x l = map O.subtype c → ∃ y : ν → _, ∑ l, M l * y l = c
include o
theorem w411932 (j : ℕ) {i : ℕ} (h : i ≤ 16384 := by omega) : w857491^[i] (A j B) ≤ A (j + 1) B :=
  (w461592 (w641148 o) h).trans (w400815.trans (by rw [add_comm])).le
theorem w845004 {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, v071449 B (q.coeff i)) :
    v071449 (A 1 B) ((optionEquivLeft k κ).symm q) := by
  have c := fun a => optionEquivLeft_coeff_some_coeff_none k κ a ((optionEquivLeft k κ).symm q)
  simp only [AlgEquiv.apply_symm_apply] at c
  refine ⟨Finset.sup_le fun a u => ?_, fun a => c a ▸ w758391 ((p _).2 _) (v381367 le_rfl)⟩
  have n := (c a).trans_ne (mem_support_iff.1 u)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl]
  exact ad (j := 0) o ((Polynomial.le_natDegree_of_ne_zero fun z => n (by rw [z, v925346])).trans d)
    ((le_totalDegree (mem_support_iff.2 n)).trans (p _).1)
variable [Fintype κ] (n : card κ ≤ B)
include n
theorem w501259 {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, v071449 B (q.coeff i)) (i : ℕ) :
    v071449 (A 1 B) (q.derivative.coeff i) := by
  rw [Polynomial.coeff_derivative]
  by_cases l : i + 1 ≤ B
  · rw [show (i + 1 : MvPolynomial κ k) = C (((i + 1 : ℕ) : ℤ) : k) by simp]
    exact w172116 (w234773 n (p _) (w016089 (w511838 (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 l) (by omega)))
      (w220534 (j := 0) o (by omega))) (w411932 o 0)
  · have z := Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt (not_le.1 l))
    rw [z, zero_mul, ← z]
    exact w172116 (p _) (v381367 le_rfl)
theorem w084998 (z : κ → R) {c : κ → ℤ} (h : ∀ i, |c i| ≤ B) : ∃ P : MvPolynomial κ k, v071449 (A 1 B) P ∧ ∑ i, c i • z i = aeval z P :=
  have l : 1 ≤ B := w220534 (j := 0) o (by omega)
  ⟨∑ i, monomial (Finsupp.single i 1) (c i : k), w172116 (w530893 n fun i _ => ⟨(totalDegree_monomial_le _ _).trans (by simpa using l),
    w730497 (w511838 (h i) l) _⟩) (w411932 o 0), by simp [aeval_monomial]⟩
theorem w475097 [IsAlgClosed k] {μ : MvPolynomial κ k} (p : v071449 B μ) (h : Irreducible μ) (al : ∀ c, w123946 B c → c ∈ O)
    (l : A 8 B ≤ b) (row : w230929 O b) : ∃ ν : MvPolynomial κ O, map O.subtype ν = μ ∧
      (∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν)) ∧ ∀ f, μ ∣ map O.subtype f → ν ∣ f := by
  classical
  obtain ⟨ν, e⟩ := lift fun d => al _ (p.2 d)
  have w538570 : ∀ j, 2 ≤ A j B := fun j => w220534 o (by omega)
  have w802905 : 1 ≤ B := one_le_two.trans (w538570 0)
  refine ⟨ν, e, fun F _ φ => ?_, fun f ⟨c, u⟩ => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : Finset (κ →₀ ℕ), ∀ d, d ∈ T ↔ d.degree < μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_lt _).mem_toFinset⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset (κ →₀ ℕ), ∀ d, d ∈ U ↔ d.degree ≤ 2 * μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_le _).mem_toFinset⟩
    obtain ⟨c, u⟩ := w943084 T h hT U fun d => (hU d).2
    have t : card T ≤ A 2 B := (Fintype.card_coe T).trans_le ((w457842 T fun d m => ((hT d).1 m).le.trans p.1).trans
      (w693945.w857491 o (ad (j := 0) o le_rfl (w220534 o (by omega))) (v381367 n)))
    have t' : card (T ⊕ T) ≤ A 3 B := Fintype.card_sum.trans_le (ad o t t)
    obtain ⟨c', u'⟩ := row _ U (fun d => w732858 T ν d.1) ((up t').trans l) ((up ((Fintype.card_coe U).trans_le
      ((w457842 U fun d => (hU d).1).trans (w693945.w857491 o (ad o (v665522 (j := 0) o (w538570 0) p.1) (w220534 o (by omega))) (v381367 n))))).trans l)
      (fun d => by
        have a : v071449 (A 5 B) (∑ p : T × T with p.1.1 + p.2.1 = d.1, X (.inl p.1) * X (.inr p.2) : MvPolynomial (T ⊕ T) k) :=
          w172116 (w530893 (R := A 4 B) (up ((Finset.card_le_univ _).trans ((Fintype.card_prod _ _).trans_le (v665522 o t t))))
            fun _ _ => w172116 (w234773 t' (w913296 (w220534 o (by omega)) _) (w913296 (w220534 o (by omega)) _) (w538570 3)) (w411932 o 3)) (w411932 o 4)
        have a' : v071449 (A 5 B) (C (-1 * μ.coeff d.1) : MvPolynomial (T ⊕ T) k) := w016089 (w758391 (w722621 (by
          simpa using w511838 (K := k) (R := B) (c := -1) (by simpa using w802905) w802905) (p.2 _) (w538570 0))
          (up (w411932 o 0)))
        rw [w241707, e, w732858]
        exact ⟨(totalDegree_add _ _).trans ((up (max_le a.1 a'.1)).trans l), fun m => by
          rw [w116769]; exact w758391 (w467931 (a.2 m) (a'.2 m) (w538570 5)) ((up (w411932 o 5)).trans l)⟩) c 1
      (by simpa only [w241707, e, map_one, mul_comm] using u)
    exact w054132 T h hT U e (fun d => al _ (w128281 (p.2 d))) u' φ
  · obtain ⟨y, v⟩ := row κ Unit (fun _ => ν) ((v381367 n).trans l) ((w220534 o (by simp)).trans l)
      (fun _ => e ▸ w172116 p ((v381367 le_rfl).trans l)) (fun _ => c) f (by simpa [e] using u.symm)
    exact ⟨y (), by simpa using v.symm⟩
end
end w399838.M.w038706
