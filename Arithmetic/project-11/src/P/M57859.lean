import P.M77875

section

noncomputable section
namespace w403962.w759676
open MvPolynomial
variable {σ : Type}

private theorem w959124 (P : MvPolynomial σ ℤ) : w526300 P = w403962.w526300 P := rfl

theorem w336911 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, v721114 X b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.degree ∧
      w526300 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.degree) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hQ i).1)
  · rw [w959124, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [pow_mul]
    refine (w403962.w748342 _ _).trans ?_
    rw [w403962.w162380]
    refine Nat.mul_le_mul_left _ ((w403962.w192587 _ _).trans ?_)
    exact Finset.prod_le_prod fun i _ =>
      (w403962.w473754 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)

theorem w848758 : w689631 := by
  intro σ X a b P P' hX
  have w966046 : 0 < X := by omega
  refine ⟨fun ⟨hd, hn⟩ hab => ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right w966046 hab)⟩,
    fun ⟨hd, hn⟩ => ⟨(totalDegree_neg P).trans_le hd, (w403962.w423254 P).trans_le hn⟩,
    fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩, fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩,
    fun i ⟨hd, hn⟩ => ?_, fun τ Q ⟨hd, hn⟩ hQ => ?_⟩
  · exact (totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _))
  · calc w403962.w526300 (P + P') ≤ X ^ max a b + X ^ max a b :=
          (w403962.w187810 _ _).trans (Nat.add_le_add
            (hn.trans (Nat.pow_le_pow_right w966046 (le_max_left a b)))
            (hn'.trans (Nat.pow_le_pow_right w966046 (le_max_right a b))))
      _ ≤ X ^ (max a b + 1) := by rw [← two_mul, pow_succ, mul_comm]; gcongr
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  · exact (w403962.w748342 _ _).trans ((Nat.mul_le_mul hn hn').trans_eq (pow_add _ _ _).symm)
  · have hsum : pderiv i P =
        ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, pderiv_monomial]
    rw [hsum]
    constructor
    · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
      exact (Finsupp.degree_mono tsub_le_self).trans ((le_totalDegree hm).trans (by omega))
    · refine (w403962.w856059 _ _).trans ?_
      calc ∑ m ∈ P.support, w403962.w526300 (monomial (m - Finsupp.single i 1) (P.coeff m * m i))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [w403962.w289370, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _
              ((Finsupp.le_degree i m).trans ((le_totalDegree hm).trans hd))
        _ = w526300 P * b := (Finset.sum_mul ..).symm
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (w403962.w526343 hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · have hm : ∀ m ∈ P.support, b * m.degree ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [P.as_sum, map_sum]
    constructor
    · exact totalDegree_finsetSum_le fun m hm' =>
        ((w336911 Q hQ m _).1.trans (hm m hm')).trans (Nat.le_add_left _ _)
    · refine (w403962.w856059 _ _).trans ?_
      calc ∑ m ∈ P.support, w403962.w526300 (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hm' => (w336911 Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w966046 (hm m hm')))
        _ = w526300 P * X ^ (a * b) := (Finset.sum_mul ..).symm
        _ ≤ X ^ (a + a * b) := (Nat.mul_le_mul_right _ hn).trans_eq (pow_add _ _ _).symm

theorem w919894 {X X' b b' : ℕ} (hX : 1 ≤ X) (w477127 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  pow_le_pow w477127 (hX.trans w477127) hb

theorem v721114.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : v721114 X b P) (hX : 1 ≤ X)
    (w477127 : X ≤ X') (hb : b ≤ b') : v721114 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (w919894 hX w477127 hb)⟩

theorem w901085.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : w901085 X b q) (hX : 1 ≤ X) (w477127 : X ≤ X') (hb : b ≤ b') : w901085 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX w477127 hb⟩

def v750023.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : v750023 X b s r a) (hX : 1 ≤ X)
    (w477127 : X ≤ X')
    (hb : b ≤ b') : v750023 X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (w919894 hX w477127 hb),
    fun i j => (S.inv.2.2.2 i j).trans (w919894 hX w477127 hb)⟩
  scale := S.scale
  w087159 := ⟨S.w087159.1, S.w087159.2.trans (w919894 hX w477127 hb)⟩
  eqn := S.eqn
  w211844 := fun i => ⟨(S.w211844 i).1, (S.w211844 i).2.1.mono hX w477127 hb, (S.w211844 i).2.2⟩

theorem w934095 : w413586 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX w477127 hb => ⟨S.mono (by omega) w477127 hb, rfl⟩,
    fun _ _ _ _ _ _ hX w477127 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) w477127 hκ, he⟩⟩

end w403962.w759676
