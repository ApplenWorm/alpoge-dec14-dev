module
public import P.M91212
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 Fintype

namespace w986793

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P := (w951798 σ σ g g' P P).1 h hP

theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) := (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w266155 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) := (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem w339320 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g k : ℕ} (hq : q.natDegree ≤ k)
    (hc : ∀ i, v992012 g (q.coeff i)) : v992012 (g + k + (k + 1)) (w509864 q) := by
  rw [w509864, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq)]
  have h := ((w951798 (σ ⊕ Unit) ℕ (g + k) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (k + 1))
    (fun i => (rename Sum.inl).toRingHom (q.coeff i) * X (Sum.inr ()) ^ i) fun i hi => ?_).1
  · rwa [Finset.card_range] at h
  · rw [Finset.mem_range] at hi
    exact w248387 ((w951798 σ (σ ⊕ Unit) g g (q.coeff i) (q.coeff i)).2.2.2.2.2.2.2.2.2.1 (hc i) Sum.inl)
      (w586498 (by omega) (w266155 ((w951798 (σ ⊕ Unit) (σ ⊕ Unit) 0 0 0 0).2.2.1 (Sum.inr ())) i))

theorem w974498 {σ : Type} {g L N : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (hg : g ≤ L)
    (hN : 2 ^ L ≤ N) : P.totalDegree ≤ N ∧ ∀ a, |P.coeff a| ≤ N := by
  have h2 : 2 ^ g ≤ N := (Nat.pow_le_pow_right (by norm_num) hg).trans hN
  have hL : L < 2 ^ L := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self L | exact Nat.w986511 L
  refine ⟨hP.1.trans (hg.trans (hL.le.trans hN)), fun a => ?_⟩
  by_cases h0 : P.coeff a = 0
  · simp [h0]
  · have ha : a ∈ P.support := MvPolynomial.mem_support_iff.2 h0
    have : (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs :=
      Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) ha
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (this.trans hP.2).trans h2

end w986793

open w986793 in
public theorem w956003 : w986793 := by
  intro ι α β γ K _ _ _ _ _ s ρ n m N w θ u v π hN
  obtain ⟨w240261, hF, hΔ, hnum, -, -, -⟩ := π.size
  have w640264 : 2 ^ ((m + 1) * (3 * s + 3) ^ 2) ≤ N := le_trans (Nat.le_add_left _ _) hN
  have w133564 : card γ * card α ≤ N := le_trans (Nat.le_add_right _ _) hN
  have w788170 : (m + 1) * (3 * s + 3) ^ 2 < 2 ^ ((m + 1) * (3 * s + 3) ^ 2) := by
    first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _ | exact Nat.w986511 _
  have hsq : 6 * s + 2 ≤ (3 * s + 3) ^ 2 := by nlinarith
  have w874352 : m * (6 * s + 2) ≤ (m + 1) * (3 * s + 3) ^ 2 := Nat.mul_le_mul (Nat.le_succ m) hsq
  have hsL : 5 * s + 1 ≤ (m + 1) * (3 * s + 3) ^ 2 := by nlinarith
  have hA := w339320 hF.1 hF.2
  have hnA := fun o => w339320 (hnum o).1 (hnum o).2
  have w455903 : (Polynomial.derivative π.F).natDegree ≤ s :=
    (Polynomial.natDegree_derivative_le _).trans (by have := hF.1; omega)
  have w733988 : ∀ i, v992012 (s + s) ((Polynomial.derivative π.F).coeff i) := by
    intro i
    rw [Polynomial.coeff_derivative]
    by_cases hi : i + 1 ≤ s
    · have hC : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1) = C ((i : ℤ) + 1) := by simp
      rw [hC]
      refine w248387 (hF.2 (i + 1)) ((w951798 (Fin (n + 2)) (Fin (n + 2))         s s 0 0).2.2.2.1 _ ?_)
      have : i + 1 < 2 ^ s := lt_of_le_of_lt hi (by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self s | exact Nat.w986511 s)
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hF.1; omega), zero_mul]
      exact (w951798 (Fin (n + 2)) (Fin (n + 2)) (s + s) (s + s) 0 0).2.1
  have hD := w248387 ((w951798 (Fin (n + 2)) (Fin (n + 2) ⊕ Unit) s s π.Δ π.Δ).2.2.2.2.2.2.2.2.2.1 hΔ Sum.inl)
    (w339320 w455903 w733988)
  refine ⟨{w509864 π.F}, fun _ => π.F, by
      show Ideal.span (({w509864 π.F} : Finset (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) :
        Set (MvPolynomial (Fin (n + 2) ⊕ Unit) ℤ)) = Ideal.span {w509864 π.F}
      rw [Finset.coe_singleton],
    (Finset.card_singleton _).le.trans (Nat.one_le_two_pow.trans w640264), fun G hG => ?_, fun y => ?_, ?_, ?_, ?_,
    ?_, fun _ => ?_, ?_, fun f => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · have hG' : G = w509864 π.F := Finset.mem_singleton.1 hG
    subst hG'
    exact w974498 hA (by omega) w640264
  · refine ⟨π.monic.1, by cases y; exact Ideal.subset_span rfl, hF.1.trans (by omega),
      fun k => w974498 (hF.2 k) (by omega) w640264⟩
  · show Fintype.card (Fin (n + 2)) ≤ N
    rw [Fintype.card_fin]; omega
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show Fintype.card (γ × α) ≤ N
    rw [Fintype.card_prod]; exact w133564
  · show Fintype.card Unit ≤ N
    rw [Fintype.card_unit]; omega
  · show π.wt ≤ N
    omega
  · show 2 * m * π.Δ.totalDegree ≤ N
    have h1 : 2 * m * π.Δ.totalDegree ≤ 2 * m * s := Nat.mul_le_mul_left _ hΔ.1
    have h2 : 2 * m * s ≤ m * (6 * s + 2) := by nlinarith
    omega
  · exact w974498 (w266155 (w248387 (hnA _) (hnA _)) m) (by nlinarith) w640264
  · exact w974498 hD (by omega) w640264
  · exact w974498 hA (by omega) w640264

end w439130.w611278.w960669
