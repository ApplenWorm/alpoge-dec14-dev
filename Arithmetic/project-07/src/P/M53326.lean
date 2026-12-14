module
public import P.M00728
public import P.M35996
public import P.M63887

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open MvPolynomial w439130.V.w618655 w439130.V.w618655.Field w439130.V.w214750.v131027
open w439130.V.w564828.w772755 (v333374 v440608)
open Fintype (card)

private def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w069857 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : w661807 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl

private theorem w983077 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w069857 support_add, w069857 (P := P) Finset.subset_union_left,
    w069857 (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    have hc : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [hc]; exact Int.natAbs_add_le _ _

private theorem w396325 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w983077 _ _).trans (by omega)

private theorem w979642 {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    w661807 (monomial a c) ≤ c.natAbs := by
  classical
  rw [w069857 support_monomial_subset, Finset.sum_singleton]; simp

private theorem w366653 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  calc w661807 (P * Q)
      = w661807 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          w661807 (monomial a (P.coeff a) * monomial b (Q.coeff b)) :=
        (w396325 _ _).trans (Finset.sum_le_sum fun a _ => w396325 _ _)
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [monomial_mul_monomial, ← Int.natAbs_mul]; exact w979642 _ _
    _ = w661807 P * w661807 Q := by rw [w661807, w661807, Finset.sum_mul_sum]

private theorem w705428 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [C_1] using w979642 (σ := σ) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w366653 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem w736194 {σ : Type} (i : σ) (e : ℕ) :
    w661807 (X i ^ e : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]; exact w979642 _ _

private theorem w233804 {σ : Type} (i : σ) : w661807 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using w736194 i 1

private theorem w433283 {σ : Type} (P : MvPolynomial σ ℤ) :
    w661807 (-P) ≤ w661807 P := by
  have h : -P = monomial 0 (-1) * P := by rw [← C_apply, C_neg, C_1, neg_one_mul]
  rw [h]
  exact (w366653 _ _).trans
    (by simpa using Nat.mul_le_mul_right _ (w979642 (σ := σ) 0 (-1)))

private theorem w402108 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w661807 (rename f P) ≤ w661807 P := by
  calc w661807 (rename f P) = w661807 (∑ a ∈ P.support, rename f (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, w661807 (rename f (monomial a (P.coeff a))) := w396325 _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [rename_monomial]; exact w979642 _ _
    _ = w661807 P := rfl

private theorem w399204 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    w661807 (pderiv i P) ≤ P.totalDegree * w661807 P := by
  calc w661807 (pderiv i P) = w661807 (∑ a ∈ P.support, pderiv i (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, w661807 (pderiv i (monomial a (P.coeff a))) := w396325 _ _
    _ ≤ ∑ a ∈ P.support, P.totalDegree * (P.coeff a).natAbs := Finset.sum_le_sum fun a ha => by
        rw [pderiv_monomial]
        refine (w979642 _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul_right _
          ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree _ _))
    _ = P.totalDegree * w661807 P := by rw [w661807, Finset.mul_sum]

private theorem w585398 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  have := Finsupp.degree_mono (tsub_le_self : a - Finsupp.single i 1 ≤ a)
  simpa [Finsupp.degree_apply, Finsupp.sum] using this

private theorem w936188 {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (u : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval u P) = ∑ i, aeval u (pderiv i P) * D (u i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : aeval u (C c : MvPolynomial σ ℤ) = algebraMap ℚ K (c : ℚ) := by simp
    rw [h, D.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : ∀ i, aeval u (pderiv i (p * X j)) * D (u i) =
        aeval u (pderiv i p) * D (u i) * u j + if i = j then aeval u p * D (u j) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      ← Finset.sum_mul]
    ring

private theorem w787068 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (u : σ → K) {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (Q : Fin r → σ → MvPolynomial σ ℤ)
    (hQ : ∀ a l, aeval u (Q a l) = v a (u l)) (q R : ℕ) (hq : ∀ a l, (Q a l).totalDegree ≤ q)
    (hR : ∀ a l, w661807 (Q a l) ≤ R) (P : MvPolynomial σ ℤ) :
    ∀ (m : ℕ) (a : Fin m → Fin r), ∃ P' : MvPolynomial σ ℤ, P'.totalDegree ≤ P.totalDegree + m * q ∧
      w661807 P' ≤ w661807 P * (card σ * (P.totalDegree + m * q) * R) ^ m ∧
      aeval u P' = v333374 (v ∘ a) (aeval u P) := by
  intro m
  induction m with
  | zero => intro a; exact ⟨P, by simp, by simp, by simp [v333374]⟩
  | succ m ih =>
    intro a
    obtain ⟨P', w795580, hnorm, heq⟩ := ih (a ∘ Fin.succ)
    refine ⟨∑ i, pderiv i P' * Q (a 0) i, ?_, ?_, ?_⟩
    · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      have := w585398 i P'
      have := hq (a 0) i
      rw [add_mul, one_mul]
      omega
    · have hW : card σ * (P.totalDegree + m * q) * R ≤
          card σ * (P.totalDegree + (m + 1) * q) * R := by
        gcongr; omega
      have w237745 : P'.totalDegree ≤ P.totalDegree + (m + 1) * q := by rw [add_mul]; omega
      calc w661807 (∑ i, pderiv i P' * Q (a 0) i)
          ≤ ∑ i : σ, P'.totalDegree * w661807 P' * R :=
            (w396325 _ _).trans (Finset.sum_le_sum fun i _ => (w366653 _ _).trans
              (Nat.mul_le_mul (w399204 i P') (hR (a 0) i)))
        _ = card σ * (P'.totalDegree * w661807 P' * R) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ card σ * ((P.totalDegree + (m + 1) * q) *
              (w661807 P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ m) * R) := by
            gcongr
            exact hnorm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW m))
        _ = w661807 P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ (m + 1) := by ring
    · rw [map_sum]
      simp only [map_mul, hQ]
      rw [← w936188, heq, w439130.V.w564828.w772755.v622112.w177913]
      rfl

private theorem w332171 {σ : Type} : w661807 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1, C_apply]; exact w979642 _ _

private theorem w351390 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, w661807 (f i) ≤ 1) : w661807 (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w332171 (σ := σ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (w366653 _ _).trans ?_
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    calc w661807 (f i) * w661807 (∏ l ∈ s, f l) ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w352749 (G : ℕ → ℕ) (hG : w767388 G) (hS : v074912.v602443 G)
    (hD : w857359 G) (w151962 : w289150) (r g : ℕ) (v : Fin r → Derivation ℚ w151962.K w151962.K)
    (hX : w151962.v074912 g) (w573381 : w151962.w026923 g v) :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → w151962.K) (j : Fin w151962.s → σ)
      (Q : Fin r → σ → MvPolynomial σ ℤ),
      card σ ≤ g + g * g ∧ (∀ l, w854558 (G (G (G g))) w151962.y (u l)) ∧ (∀ i, u (j i) = w151962.T i) ∧
      (∀ a l, aeval u (Q a l) = v a (u l)) ∧ (∀ a l, (Q a l).totalDegree ≤ 2 * G (G g) + 3) ∧
      ∀ a l, w661807 (Q a l) ≤ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) := by
  classical
  have hX' : v686540 g w151962.tov386368 w151962.y w151962.c w151962.w := hX
  obtain ⟨hind, -, htop, hcard, hc, hw, hT⟩ := hX'
  let ξ := w151962.γ ⊕ w151962.ι ⊕ Fin w151962.s
  let x : ξ → w151962.K := Sum.elim w151962.c (Sum.elim w151962.w w151962.T)
  have w793807 : card ξ ≤ g := by
    simp only [ξ, Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hx : ∀ l, w854558 g w151962.y (x l) := by
    rintro (k | l | i)
    · exact hc k
    · exact hw l
    · exact hT i
  have hgen : ∀ f : w151962.K, f ∈ gen x := by
    intro f
    have hle : gen (Sum.elim w151962.c w151962.w) ≤ gen x := by
      refine IntermediateField.adjoin.mono ℚ _ _ ?_
      rintro _ ⟨k | l, rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr (Sum.inl l), rfl⟩
    exact hle (htop ▸ IntermediateField.mem_top)
  let E : w198150 := { K := w151962.K, τ := Fin w151962.m ⊕ Fin w151962.s, y := w151962.y, indep := hind }
  obtain ⟨hr, hvf, -, -⟩ := hD w151962 g (Fin r) v hX w573381
  rw [Fintype.card_fin] at hr
  have w839725 : g ≤ G g := (hG.v269580 g).le
  have hgd : g ≤ G (G g) := w839725.trans (hG.v269580 _).le
  have w887369 : E.w889322 (G g) x := by
    refine ⟨?_, w793807.trans w839725, fun l => w968506 w839725 (hx l)⟩
    show card (Fin w151962.m ⊕ Fin w151962.s) ≤ G g
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hquot : ∀ a l, w913216 (G (G g)) x (v a (x l)) := fun a l =>
    hS.2.2.2.2.1 E (G g) ξ x (v a (x l)) w887369 (hvf a _ (hx l)) (hgen _)
  choose A B hA hB hB0 hAB using hquot
  obtain ⟨d, hd⟩ : ∃ d, d = G (G g) := ⟨_, rfl⟩
  rw [← hd] at hA hB hgd ⊢
  let σ := ξ ⊕ (Fin r × ξ)
  obtain ⟨u, hul, w860678⟩ : ∃ u : σ → w151962.K, (∀ l, u (Sum.inl l) = x l) ∧
      ∀ p : Fin r × ξ, u (Sum.inr p) = (aeval x (B p.1 p.2))⁻¹ :=
    ⟨Sum.elim x _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨QL, w928854⟩ : ∃ QL : Fin r → ξ → MvPolynomial σ ℤ,
      ∀ a l, QL a l = rename Sum.inl (A a l) * X (Sum.inr (a, l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨w005243, hQR⟩ : ∃ w005243 : Fin r → Fin r × ξ → MvPolynomial σ ℤ, ∀ a p, w005243 a p =
      -(X (Sum.inr p) ^ 2 * ∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxu : ∀ P : MvPolynomial ξ ℤ, aeval u (rename Sum.inl P) = aeval x P := fun P => by
    rw [aeval_rename, show u ∘ Sum.inl = x from funext hul]
  have hvx : ∀ a l, aeval u (QL a l) = v a (x l) := fun a l => by
    rw [w928854, map_mul, hxu, aeval_X, w860678, ← hAB, mul_right_comm, mul_inv_cancel₀ (hB0 a l), one_mul]
  have w012822 : ∀ a p, aeval u (w005243 a p) = v a (u (Sum.inr p)) := fun a p => by
    rw [hQR, w860678, Derivation.leibniz_inv, w936188]
    simp only [map_neg, map_mul, map_pow, map_sum, hxu, aeval_X, w860678, hvx, smul_eq_mul, neg_mul]
  have w386718 : ∀ p : Fin r × ξ, ∀ l,
      (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ).totalDegree ≤ d ∧
      w661807 (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ) ≤ d * 2 ^ d := fun p l =>
    ⟨(totalDegree_rename_le _ _).trans ((w585398 _ _).trans (hB p.1 p.2).1),
      (w402108 _ _).trans ((w399204 _ _).trans
        (Nat.mul_le_mul (hB p.1 p.2).1 (hB p.1 p.2).2))⟩
  have w836084 : ∀ a l, (QL a l).totalDegree ≤ d + 1 ∧ w661807 (QL a l) ≤ 2 ^ d := fun a l => by
    rw [w928854]
    refine ⟨(totalDegree_mul _ _).trans ?_, (w366653 _ _).trans ?_⟩
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).1
      omega
    · have := (w402108 (Sum.inl : ξ → σ) (A a l)).trans (hA a l).2
      have := w233804 (Sum.inr (a, l) : σ)
      calc _ ≤ 2 ^ d * 1 := Nat.mul_le_mul ‹_› ‹_›
        _ = 2 ^ d := mul_one _
  have h4 : (2 : ℕ) ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
  have hRb : ∀ a p, (w005243 a p).totalDegree ≤ 2 * d + 3 ∧
      w661807 (w005243 a p) ≤ g * (d * 4 ^ d) := fun a p => by
    rw [hQR]
    refine ⟨?_, (w433283 _).trans ((w366653 _ _).trans ?_)⟩
    · rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      have : (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l).totalDegree ≤ 2 * d + 1 :=
        totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (by
          have := (w386718 p l).1; have := (w836084 a l).1; omega)
      omega
    · calc w661807 (X (Sum.inr p) ^ 2 : MvPolynomial σ ℤ) *
            w661807 (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l)
          ≤ 1 * ∑ l : ξ, d * 2 ^ d * 2 ^ d :=
            Nat.mul_le_mul (w736194 _ _) ((w396325 _ _).trans
              (Finset.sum_le_sum fun l _ => (w366653 _ _).trans
                (Nat.mul_le_mul (w386718 p l).2 (w836084 a l).2)))
        _ = card ξ * (d * 4 ^ d) := by
            rw [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, h4]
        _ ≤ g * (d * 4 ^ d) := Nat.mul_le_mul_right _ w793807
  refine ⟨σ, inferInstance, u, fun i => Sum.inl (Sum.inr (Sum.inr i)),
    fun a => Sum.elim (QL a) (w005243 a), ?_, ?_, fun i => hul _, ?_, ?_, ?_⟩
  · simp only [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add w793807 (Nat.mul_le_mul (hr.trans
      (by simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)) w793807)
  · rintro (l | p)
    · rw [hul]; exact w968506 (hgd.trans (hG.v269580 _).le) (hx l)
    · rw [w860678]
      have hxd : ∀ l, w854558 d E.y (x l) := fun l => w968506 hgd (hx l)
      have := (hS.2.1 E d ξ).1 x _ hxd ⟨1, B p.1 p.2,
        ⟨by simp, w332171.trans Nat.one_le_two_pow⟩,
        hB p.1 p.2, hB0 p.1 p.2, by rw [map_one, mul_inv_cancel₀ (hB0 p.1 p.2)]⟩
      exact this
  · rintro a (l | p)
    · rw [hul]; exact hvx a l
    · exact w012822 a p
  · rintro a (l | p)
    · exact (w836084 a l).1.trans (by omega)
    · exact (hRb a p).1
  · have hR : 2 ^ d ≤ (g + 1) * (d + 1) * 4 ^ d := by
      calc 2 ^ d ≤ 1 * 1 * 4 ^ d := by
            rw [one_mul, one_mul, ← h4]; exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := by gcongr <;> omega
    rintro a (l | p)
    · exact (w836084 a l).2.trans hR
    · refine (hRb a p).2.trans ?_
      calc g * (d * 4 ^ d) ≤ (g + 1) * ((d + 1) * 4 ^ d) := by gcongr <;> omega
        _ = _ := by ring

private theorem w792504 {G : ℕ → ℕ} (hG : w767388 G) {g b : ℕ} (hgb : g ≤ b) :
    2 * G (G g) + 3 ≤ G^[4] b ∧ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) ≤ G^[5] b ∧
      g + g * g ≤ G^[2] b := by
  have hd : G (G g) ≤ G^[2] b := hG.w324033 (i := 2) le_rfl hgb
  have w850987 : 1000 ≤ G^[2] b := hG.w397981 b
  have hg0 : g ≤ G^[0] b := hgb
  have hg2 : g ≤ G^[2] b := hG.up hg0 (by norm_num)
  have h2 : 2 ≤ G^[2] b := le_trans (by norm_num) w850987
  have h1 : 1 ≤ G^[2] b := le_trans (by norm_num) w850987
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) w850987
  refine ⟨hG.v707039 (hG.v904578 h2 hd) (hG.up (le_trans (by norm_num) w850987) (by norm_num)), ?_,
    hG.v707039 (hG.up hg0 (by norm_num)) (hG.v904578 hg0 hg0)⟩
  exact hG.v904578 (hG.v904578 (hG.v707039 hg2 h1) (hG.v707039 hd h1))
    (hG.up (hG.v049081 h4 hd) (by norm_num))

theorem w067972 : w102515 := by
  intro G G' hL hS hD w151962 r g v hX w573381
  classical
  have hG : w767388 G := hL.1
  obtain ⟨σ, _, u, j, Q, hN, hsize, hj, hQ, hq, hR⟩ := w352749 G hG hS hD w151962 r g v hX w573381
  obtain ⟨w377427, -, w762611⟩ := w792504 hG (le_refl g)
  let e := Fintype.equivFin σ
  refine ⟨card σ, u ∘ e.symm, hL.le (hN.trans w762611) (by norm_num),
    fun l => w968506 ?_ (hsize _), fun n k m i a b => ?_⟩
  · exact hL.le (i := 3) (b := g) le_rfl (by norm_num)
  let P₀ : MvPolynomial σ ℤ := ∏ l, X (j (i l)) ^ (b l : ℕ)
  have hP₀ : aeval u P₀ = v440608 (w151962.T ∘ i) b := by
    simp only [P₀, v440608, map_prod, map_pow, aeval_X, hj, Function.comp_apply]
  have w059454 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j (i l)) ^ (b l : ℕ) : MvPolynomial σ ℤ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  have w949923 : w661807 P₀ ≤ 1 := w351390 _ _ fun l _ => w736194 _ _
  obtain ⟨P', w795580, hnorm, heq⟩ := w787068 u v Q hQ _ _ hq hR P₀ m a
  set q := 2 * G (G g) + 3
  set R := (g + 1) * (G (G g) + 1) * 4 ^ G (G g)
  set w128421 := g + n + k + m
  obtain ⟨hqb, hRb, w285842⟩ := w792504 hG (show g ≤ w128421 by omega)
  have hn : n ≤ G^[0] w128421 := show n ≤ w128421 by omega
  have hk : k ≤ G^[0] w128421 := show k ≤ w128421 by omega
  have hm : m ≤ G^[0] w128421 := show m ≤ w128421 by omega
  have hnk : n * k ≤ G^[1] w128421 := hG.v904578 hn hk
  have w125084 : m * q ≤ G^[5] w128421 := hG.v904578 (hG.up hm (by norm_num)) hqb
  have w629156 : n * k + m * q ≤ G^[6] w128421 := hG.v707039 (hG.up hnk (by norm_num)) w125084
  have hW : card σ * (n * k + m * q) * R ≤ G^[8] w128421 :=
    hG.v904578 (hG.v904578 (hG.up (hN.trans w285842) (by norm_num)) w629156) (hG.up hRb (by norm_num))
  have w939007 : (card σ * (n * k + m * q) * R) ^ m ≤ G^[9] w128421 := hG.v049081 hW (hG.up hm (by norm_num))
  refine ⟨rename e P', ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_rename_le _ _).trans (w795580.trans ?_)
    have := hL.le w377427 (by norm_num)
    have : m * q ≤ G' g * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ this
    omega
  · refine (totalDegree_rename_le _ _).trans (w795580.trans ?_)
    exact (Nat.add_le_add_right w059454 _).trans (hL.le w629156 (by norm_num))
  · show w661807 (rename e P') ≤ 2 ^ G' w128421
    refine (w402108 _ _).trans (hnorm.trans ?_)
    calc w661807 P₀ * (card σ * (P₀.totalDegree + m * q) * R) ^ m
        ≤ 1 * (card σ * (n * k + m * q) * R) ^ m := by gcongr
      _ ≤ G' w128421 := by rw [one_mul]; exact hL.le w939007 (by norm_num)
      _ ≤ 2 ^ G' w128421 := (Nat.lt_two_pow_self).le
  · rw [aeval_rename, show (u ∘ e.symm) ∘ e = u from funext fun l => by simp [e], heq, hP₀]

end w439130.V.w214750.w772755
