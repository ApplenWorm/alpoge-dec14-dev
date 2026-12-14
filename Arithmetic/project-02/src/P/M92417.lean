module
public import P.M34407

public section

namespace w439130.V.w618655.v074912
open MvPolynomial

private def w681076 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w957814 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : w681076 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun _ _ ha ↦ by simp [notMem_support_iff.mp ha]

private theorem w603815 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w681076 (P + Q) ≤ w681076 P + w681076 Q := by
  classical
  rw [w957814 support_add, w957814 Finset.subset_union_left,
    w957814 Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w222737 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w681076 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w681076 (f i) :=
  Finset.le_sum_of_subadditive w681076 (by simp [w681076]) w603815 s f

private theorem w608056 {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    w681076 (monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [w681076, support_monomial, hc]

private theorem w981166 {σ : Type} (P : MvPolynomial σ ℤ) : w681076 (-P) = w681076 P := by
  simp [w681076]

private theorem w493133 {σ : Type} (P : MvPolynomial σ ℤ) (j : σ) :
    w681076 (P * X j) = w681076 P := by
  simp [w681076, Finset.sum_map]

private theorem w047776 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : w681076 (rename f P) = w681076 P := by
  classical
  rw [w681076, support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simp [w681076, coeff_rename_mapDomain f hf]

private theorem w247886 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree ∧
      w681076 (pderiv i P) ≤ P.totalDegree * w681076 P := by
  have hP : pderiv i P = ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ pderiv_monomial
  rw [hP]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha ↦ ?_),
    (w222737 _ _).trans ?_⟩
  · exact (totalDegree_monomial_le _ _).trans
      ((Finsupp.degree_mono tsub_le_self).trans (le_totalDegree ha))
  · rw [w681076, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [w608056, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem w936188 {σ K : Type} [Fintype σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (v : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have w240005 : ∑ j, aeval v p * aeval v ((Pi.single j 1 : σ → MvPolynomial σ ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun h ↦ absurd (Finset.mem_univ n) h)]
      simp
    rw [w240005, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x :=
  let ⟨H, hH, hb, hz⟩ := hx
  ⟨H, hH, w586498 h hb, hz⟩

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem w001969 : w546834 := by
  intro G G' hL hA hR hS E g D x hy hx
  obtain ⟨hτ, -, w215061⟩ := hy
  obtain ⟨P, hPb, hP0, hPx⟩ := hS E g x hx
  have w883754 : w681076 P ≤ 2 ^ G g := hPb.2
  set N := G g
  set v : Option E.τ → E.K := fun o ↦ o.elim x E.y
  have hchain := w936188 D v P
  rw [hP0, D.map_zero, Fintype.sum_option] at hchain
  have w865778 : v none = x := rfl
  have hvs : ∀ i, v (some i) = E.y i := fun _ ↦ rfl
  simp only [w865778, hvs] at hchain
  have w469849 : g ≤ N := (w331226 hL.1 g).le
  have hN2 : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
  have w360284 : 1 ≤ N := by
    have := w331226 hL.1 g
    omega
  set b : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P) with hb
  set a : MvPolynomial (Option E.τ ⊕ E.τ) ℤ :=
    -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i) with ha
  set w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i ↦ D (E.y i) with hw
  have hcoeff : ∀ o, w681076 (pderiv o P) ≤ 2 ^ N * 2 ^ N := fun o ↦
    (w247886 P o).2.trans (Nat.mul_le_mul (hPb.1.trans hN2) w883754)
  have w224255 : v992012 (3 * N) b := by
    refine ⟨(totalDegree_rename_le _ _).trans ((w247886 P none).1.trans
      (hPb.1.trans (by omega))), ?_⟩
    change w681076 b ≤ _
    rw [hb, w047776 Sum.inl_injective]
    refine (hcoeff none).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have w239411 : v992012 (3 * N) a := by
    refine ⟨?_, ?_⟩
    · rw [ha, totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : Option E.τ → Option E.τ ⊕ E.τ)
        (pderiv (some i) P)).trans
        ((w247886 P (some i)).1.trans hPb.1)
      omega
    · change w681076 a ≤ _
      rw [ha, w981166]
      refine (w222737 _ _).trans ?_
      simp only [w493133, w047776 Sum.inl_injective]
      refine (Finset.sum_le_sum fun i _ ↦ hcoeff (some i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, show 3 * N = N + N + N by ring,
        pow_add, pow_add]
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ ((hτ.trans w469849).trans hN2)
  have hwB : ∀ l, w854558 (3 * N) E.y (w l)
    | .inl none => w968506 (by omega) hx
    | .inl (some i) => w968506 (by omega) ((hA E g x x hx hx).2.2.2.2.1 i)
    | .inr i => w968506 (by omega) (w215061 i)
  have hq : w913216 (3 * N) w (D x) := by
    refine ⟨a, b, w239411, w224255, ?_, ?_⟩
    · simpa [hb, hw, aeval_rename, Sum.elim_comp_inl] using hPx
    · simp only [ha, hb, hw, map_neg, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl,
        Sum.elim_inr]
      linear_combination -hchain
  refine w968506 ?_ ((hR E (3 * N) _).1 w (D x) hwB hq)
  have w759487 : id ≤ G := fun b' ↦ (w331226 hL.1 b').le
  have w729139 : 3 * N ≤ G N := by
    have h1 := Nat.pow_le_pow_right (n := N + 2) (by omega) (show 2 ≤ N + 2 by omega)
    have h2 := hL.1.2 N
    nlinarith
  calc G (3 * N) ≤ G^[3] g := hL.1.1 w729139
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le w759487 (by norm_num) g
    _ ≤ G' g := hL.2 g

end w439130.V.w618655.v074912
