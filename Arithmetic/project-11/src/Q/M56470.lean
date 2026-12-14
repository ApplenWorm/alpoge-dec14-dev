module
public import Q.M19258

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace w903179

theorem w088531 {σ : Type*} {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s : Set σ} (h : ∀ u ∈ s, δ (X u) ∈ supported k s) {f : MvPolynomial σ k}
    (hf : f ∈ supported k s) : δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨u, hu, rfl⟩ := hx; exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

def w499190 (i : Fin n) (j : ℕ) : Set (V n) := {v | v.1 ≠ i ∨ v.2 < j}

def v267199 (i : Fin n) (f : MvPolynomial (V n) k) : Prop := ∀ l, pderiv (i, l) f = 0

theorem w583910 {i : Fin n} {j j' : ℕ} (h : j ≤ j') :
    supported k (w499190 i j) ≤ supported k (w499190 i j') :=
  supported_mono fun v w573381 => by
    rcases w573381 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

theorem w020671 {i : Fin n} {l j : ℕ} (h : l < j) :
    (X (i, l) : MvPolynomial (V n) k) ∈ supported k (w499190 i j) :=
  X_mem_supported.mpr (Or.inr h)

theorem w000940 {i : Fin n} {j l : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (w499190 i j))
    (hl : j ≤ l) : pderiv (i, l) f = 0 := by
  have := derivation_eqOn_supported (D₁ := pderiv (i, l)) (D₂ := 0) (s := w499190 i j)
    (fun u hu => by
      have hu' : u ≠ (i, l) := by
        rintro rfl
        simp [w499190] at hu
        omega
      simp [pderiv_X, hu']) hf
  simpa using this

theorem w432523 {i : Fin n} {j : ℕ} (l : ℕ) {f : MvPolynomial (V n) k}
    (hf : f ∈ supported k (w499190 i j)) : pderiv (i, l) f ∈ supported k (w499190 i j) :=
  w088531 (fun u _ => by
    rw [pderiv_X, Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _) hf

section Main
variable (i : Fin n) (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))

theorem w698356 (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) (hj : 1 ≤ j) : D (X (i, j)) =
      -∑ l ∈ Finset.range j, (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) := by
  have := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at this
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact this

theorem w320738 (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : D (X (i, j)) ∈ supported k (w499190 i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact Subalgebra.one_mem _
    · rw [w698356 i D hrec j hj]
      refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
      have hl : l < j := Finset.mem_range.mp hl
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (w020671 hl) _) (w583910 hl.le (ih l hl))

theorem w735934 (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : ∃ w575353 ∈ supported k (w499190 i j),
      D (X (i, j + 1)) = -((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * D (X (i, j))) + w575353 := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j + 1 - l) - 1) * D (X (i, l)), ?_, ?_⟩
  · refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
    have hl : l < j := Finset.mem_range.mp hl
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (w020671 hl) _)
      (w583910 hl.le (w320738 i D h0 hrec l))
  · rw [w698356 i D hrec (j + 1) (by omega), Finset.sum_range_succ, show j + 1 - j = 1 by omega,
      pow_one]
    ring

theorem w588131 (w713276 : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {j : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (w499190 i j)) :
    D f ∈ supported k (w499190 i j) := by
  refine w088531 (fun u hu => ?_) hf
  by_cases h1 : u.1 = i
  · obtain ⟨a, b⟩ := u
    simp only at h1
    subst h1
    have hb : b < j := by simpa [w499190] using hu
    exact w583910 hb.le (w320738 a D h0 hrec b)
  · rw [w713276 u h1]; exact Subalgebra.zero_mem _

theorem w422524 {x : MvPolynomial (V n) k} {m : ℕ} (hm : ¬ p ∣ m)
    (h : x * (m : MvPolynomial (V n) k) = 0) : x = 0 := by
  have w183632 : (m : MvPolynomial (V n) k) ≠ 0 := by
    rw [← map_natCast (C : k →+* MvPolynomial (V n) k), Ne, C_eq_zero,
      CharP.cast_eq_zero_iff k p]
    exact hm
  exact (mul_eq_zero.mp h).resolve_right w183632

theorem w920414 (w713276 : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0) :
    ∀ j, ∀ f b : MvPolynomial (V n) k, f ∈ supported k (w499190 i j) → b ∈ supported k (w499190 i j) →
      v267199 i b → D f = b * D (X (i, j)) → b = 0 ∧ v267199 i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf hb _ hD
    have hD0 : D f = 0 := by
      have := derivation_eqOn_supported (D₁ := D) (D₂ := 0) (s := w499190 i 0)
        (fun u hu => by
          have hu' : u.1 ≠ i := by simpa [w499190] using hu
          simp [w713276 u hu']) hf
      simpa using this
    rw [hD0, h0, mul_one] at hD
    exact ⟨hD.symm, fun l => w000940 hf (Nat.zero_le l)⟩
  | succ j ih =>
    intro f b hf hb hbc hD
    have w573381 : ((i, j) : V n) ∉ w499190 i j := by simp [w499190]
    have w181343 : w499190 i (j + 1) \ {((i, j) : V n)} = w499190 i j := by
      ext ⟨a, c⟩
      by_cases ha : a = i
      · subst ha; simp [w499190]; omega
      · simp [w499190, ha]
    have hP : w584355 (supported k (w499190 i j)) (v384309 (i, j) f) := by
      have := w897613 (k := k) (v := ((i, j) : V n)) hf
      rwa [w181343] at this
    have hB : w584355 (supported k (w499190 i j)) (v384309 (i, j) b) := by
      have := w897613 (k := k) (v := ((i, j) : V n)) hb
      rwa [w181343] at this
    have hfP : f = (v384309 (i, j) f).eval (X (i, j)) := (w871458 _ f).symm
    have w224255 : b = (v384309 (i, j) b).eval (X (i, j)) := (w871458 _ b).symm
    set P := v384309 (k := k) ((i, j) : V n) f with w799076
    set B := v384309 (k := k) ((i, j) : V n) b with w332491
    set w391106 := D (X (i, j)) with w643966
    have hcj : w391106 ∈ supported k (w499190 i j) := w320738 i D h0 hrec j
    obtain ⟨w575353, hr0, hc⟩ := w735934 i D h0 hrec j
    rw [← w643966] at hc
    have hBc : ∀ r l, pderiv (i, l) (B.coeff r) = 0 := by
      intro r l
      by_cases hl : j ≤ l
      · exact w000940 (hB r) hl
      · have hne' : ((i, j) : V n) ≠ (i, l) := by
          intro h; simp at h; omega
        have h1 := w998489 (pderiv (i, l)) B (X (i, j))
        rw [← w224255, hbc l, pderiv_X, Pi.single_apply, if_neg hne', mul_zero, add_zero] at h1
        have h2 := w745193 w573381 (fun r => by rw [w097510]; exact w432523 l (hB r)) h1.symm
        have h3 := Polynomial.ext_iff.mp h2 r
        rwa [w097510, Polynomial.coeff_zero] at h3
    have w790301 : ∀ r, ¬ p ∣ r → B.coeff r = 0 := by
      have h1 := w998489 (pderiv ((i, j) : V n)) B (X (i, j))
      rw [← w224255, hbc j, pderiv_X_self, mul_one] at h1
      have hdc : w685942 (pderiv ((i, j) : V n)) B = 0 := by
        refine Polynomial.ext fun r => ?_; rw [w097510, Polynomial.coeff_zero]; exact w000940 (hB r) le_rfl
      rw [hdc, Polynomial.eval_zero, zero_add] at h1
      have h2 := w745193 w573381 hB.v367928 h1.symm
      intro r hr
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 :=
        ⟨r - 1, by
          have : r ≠ 0 := by rintro rfl; exact hr (dvd_zero p)
          omega⟩
      have h3 := Polynomial.ext_iff.mp h2 r'
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h3
      exact w422524 hr (by push_cast; exact h3)
    have hQ : (w685942 D P + Polynomial.C w391106 * Polynomial.derivative P -
        B * (Polynomial.C w575353 - Polynomial.X ^ (p - 1) * Polynomial.C w391106)).eval (X (i, j)) = 0 := by
      have h1 := w998489 D P (X (i, j))
      rw [← hfP, ← w643966] at h1
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← w224255]
      have h2 : D f = b * (-((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * w391106) + w575353) := by
        rw [hD, hc]
      rw [h1] at h2
      linear_combination h2
    have w167076 : w584355 (supported k (w499190 i j)) (w685942 D P) := fun r => by
      rw [w097510]; exact w588131 i D w713276 h0 hrec (hP r)
    have w307765 := w745193 w573381
      ((w167076.add ((w584355.C hcj).mul hP.v367928)).v121055
        (hB.mul ((w584355.C hr0).v121055 ((w584355.v235622 _).mul (w584355.C hcj))))) hQ
    have hE : ∀ r, D (P.coeff r) + w391106 * (P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1)) -
        (B.coeff r * w575353 - (if p - 1 ≤ r then B.coeff (r - (p - 1)) else 0) * w391106) = 0 := by
      intro r
      have h1 := Polynomial.ext_iff.mp w307765 r
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_add, w097510,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative, mul_sub, Polynomial.coeff_sub,
        Polynomial.coeff_mul_C, ← mul_assoc B, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X_pow'] at h1
      linear_combination h1
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hB0 : B = 0 := by
      refine Polynomial.ext fun r => ?_
      rw [Polynomial.coeff_zero]
      by_cases hr : p ∣ r
      · obtain ⟨m, rfl⟩ := hr
        have e := hE (p * m + (p - 1))
        have hnd : ¬ p ∣ p * m + (p - 1) := by
          intro h
          have h' := (Nat.dvd_add_right (dvd_mul_right p m)).mp h
          have := Nat.le_of_dvd (by omega) h'
          omega
        have hcast : ((p * m + (p - 1) : ℕ) : MvPolynomial (V n) k) + 1 = 0 := by
          have := (CharP.cast_eq_zero_iff (MvPolynomial (V n) k) p (p * m + (p - 1) + 1)).mpr
            ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
          rwa [Nat.cast_succ] at this
        rw [w790301 _ hnd, if_pos (by omega), show p * m + (p - 1) - (p - 1) = p * m by omega,
          hcast] at e
        have w252782 : D (P.coeff (p * m + (p - 1))) = (-B.coeff (p * m)) * w391106 := by
          linear_combination e
        have := ih _ _ (hP _) (Subalgebra.neg_mem _ (hB _))
          (fun l => by rw [map_neg, hBc, neg_zero]) w252782
        exact neg_eq_zero.mp this.1
      · exact w790301 r hr
    have w055743 : b = 0 := by rw [w224255, hB0, Polynomial.eval_zero]
    have w745764 : ∀ r, D (P.coeff r) = (-(P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1))) * w391106 := by
      intro r
      have e := hE r
      rw [hB0] at e
      simp only [Polynomial.coeff_zero, ite_self] at e
      linear_combination e
    have hconst : ∀ d r, P.natDegree ≤ r + d →
        v267199 i (P.coeff r) ∧ P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1) = 0 := by
      intro d
      induction d with
      | zero =>
        intro r hr
        have hz : P.coeff (r + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        refine ⟨(ih _ 0 (hP r) (Subalgebra.zero_mem _) (fun l => map_zero _)
          (by rw [w745764 r, hz]; ring)).2, by rw [hz, zero_mul]⟩
      | succ d w102495 =>
        intro r hr
        have h1 := (w102495 (r + 1) (by omega)).1
        have := ih _ _ (hP r) (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hP _)
          (Subalgebra.add_mem _ (Subalgebra.natCast_mem _ r) (Subalgebra.one_mem _))))
          (fun l => by simp [h1 l]) (w745764 r)
        exact ⟨this.2, neg_eq_zero.mp this.1⟩
    refine ⟨w055743, fun l => ?_⟩
    have h1 := w998489 (pderiv (i, l)) P (X (i, j))
    rw [← hfP] at h1
    rw [h1]
    have hdc : w685942 (pderiv (i, l)) P = 0 := by
      refine Polynomial.ext fun r => ?_; rw [w097510, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).1 l
    have w197245 : Polynomial.derivative P = 0 := by
      refine Polynomial.ext fun r => ?_; rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).2
    rw [hdc, w197245]
    simp

end Main
end w903179

open w903179 in
theorem w521432 (i : Fin n)
    (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (w713276 : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {F : MvPolynomial (V n) k} (hF : D F = 0) (j : ℕ) : pderiv (i, j) F = 0 := by
  have hF' : F ∈ supported k (w499190 i (F.vars.sup fun v => v.2 + 1)) := by
    rw [mem_supported]
    intro v w573381
    exact Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun v : V n => v.2 + 1) (Finset.mem_coe.mp w573381)))
  have := w920414 i D w713276 h0 hrec _ F 0 hF' (Subalgebra.zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])
  exact this.2 j

theorem w386705 {σ : Type*} [PerfectRing k p] {F : MvPolynomial σ k}
    (h : ∀ v, pderiv v F = 0) : ¬ Irreducible F := by
  classical
  have hdvd : ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    have h1 := coeff_pderiv (i := v) F (m - Finsupp.single v 1)
    rw [h v, v925346] at h1
    have hm' : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext u
      by_cases hu : u = v
      · subst hu; simp; omega
      · simp [Ne.symm hu]
    rw [hm'] at h1
    have hc : AddMonoidAlgebra.coeff F m ≠ 0 := mem_support_iff.mp hm
    have h2 : (((m - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : k) + 1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hc
      · exact h2
    have e : ((m - Finsupp.single v 1 : σ →₀ ℕ) v) + 1 = m v := by simp; omega
    have h3 : ((m v : ℕ) : k) = 0 := by rw [← e]; push_cast; exact h2
    exact (CharP.cast_eq_zero_iff k p _).mp h3
  set G : MvPolynomial σ k := ∑ m ∈ F.support,
    monomial (Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (AddMonoidAlgebra.coeff F m)) with w281082
  have hG : G ^ p = F := by
    rw [w281082, sum_pow_char]
    conv_rhs => rw [← support_sum_monomial_coeff F]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmm : p • Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) m = m := by
      ext v; simp [Nat.mul_div_cancel' (hdvd m hm v)]
    have hfr := frobenius_apply_frobeniusEquiv_symm k p (AddMonoidAlgebra.coeff F m)
    rw [frobenius_def] at hfr
    rw [monomial_pow, hmm, hfr]
  intro hirr
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [← hG] at hirr
  rcases hirr.isUnit_or_isUnit (a := G ^ (p - 1)) (b := G)
    (by rw [← pow_succ]; congr 1; omega) with hu | hu
  · exact hirr.not_isUnit (by
      have : IsUnit G := (isUnit_pow_iff (by omega)).mp hu
      exact this.pow p)
  · exact hirr.not_isUnit (hu.pow p)

end w548559
