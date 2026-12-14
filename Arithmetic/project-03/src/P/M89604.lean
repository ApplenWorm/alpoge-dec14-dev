module
public import P.M20902

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w232270
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

private theorem w251757 {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.w131981 a X L 2) : 𝒢.w131981 a X L 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have w240261 : size (L + w353121 a 0) ≤ size (L + w353121 a 2) :=
    w997786.w666759 (Nat.add_le_add_left (w997786.w220571 a (by norm_num)) L)
  exact ⟨hd.trans w240261, hn.trans (Nat.pow_le_pow_right (by omega) w240261)⟩

open MvPolynomial in
private theorem w187810 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w966260.w930355.w526300 (P + Q) ≤ w966260.w930355.w526300 P + w966260.w930355.w526300 Q := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ)), R.support ⊆ S →
      w966260.w930355.w526300 R = ∑ m ∈ S, (R.coeff m).natAbs := fun R S hS =>
    Finset.sum_subset hS fun m _ hm => by rw [mem_support_iff, not_not] at hm; rw [hm, Int.natAbs_zero]
  rw [key _ _ (support_add (p := P) (q := Q)), key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

open MvPolynomial in
private theorem w978032 {κ : Type} [Fintype κ] {X L : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ L) (hκ : card κ ≤ 2 ^ L) :
    w966260.w930355.v721114 X (size L) (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
      MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) := by
  classical
  have h4 : 4 ≤ size L := w997786.w666759 hL
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    simp only [totalDegree_X]
    omega
  · have w220495 : ∀ i : κ, w966260.w930355.w526300 (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
        MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ 1 := by
      intro i
      simp only [MvPolynomial.X, monomial_mul_monomial, mul_one]
      unfold w966260.w930355.w526300
      rw [support_monomial]
      split_ifs <;> simp [coeff_monomial]
    have hsum : ∀ s : Finset κ, w966260.w930355.w526300 (∑ i ∈ s, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
        MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [w966260.w930355.w526300]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
        exact (w187810 _ _).trans (by have := w220495 j; omega)
    have w068228 : L ≤ size L := by
      unfold size
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)
    calc w966260.w930355.w526300 _ ≤ (Finset.univ : Finset κ).card := hsum _
      _ = card κ := Finset.card_univ
      _ ≤ 2 ^ L := hκ
      _ ≤ X ^ L := Nat.pow_le_pow_left hX L
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) w068228

theorem w653183 (w333706 : w311652) {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {a X L : ℕ} {κ : Type}
    [Fintype κ] (t g : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hR : 𝒢.w131981 a X L 2) (hκ : 3 * card κ ≤ 2 ^ a)
    (ht : ∀ i, 𝒢.w799124 X L (t i)) (hg : ∀ i, 𝒢.w799124 X L (g i)) (hd : ∀ i, 𝒢.w799124 X L (d (𝒢.T i))) :
    𝒢.w799124 X (L + w353121 a 3) (w563317 t g d) := by
  classical
  obtain ⟨hsa, w073567, hX, -⟩ := id hR
  have w947525 := w333706 F 𝒢 a X L
  have hc1 : 1 ≤ w353121 a 2 := w997786.w859535 a 2
  set L₁ := L + w353121 a 2 with hL₁
  let y : κ ⊕ κ ⊕ κ → 𝒢.K := Sum.elim g (Sum.elim (fun i => d (t i)) fun i => (t i)⁻¹)
  have hy : ∀ l, 𝒢.w799124 X L₁ (y l) := by
    rintro (i | i | i)
    · exact w997786.w781718 (by omega) le_rfl (by omega) (hg i)
    · exact w947525.2.2.2.2.2.1 (t i) d hR (ht i) hd
    ·
      exact w997786.w781718 (by omega) le_rfl (by omega) (w947525.2.2.2.2.1 (t i) (w251757 hR) (ht i)).2
  have hcard : card (κ ⊕ κ ⊕ κ) ≤ 2 ^ a := by simp only [Fintype.card_sum]; omega
  have w536068 : card κ ≤ 2 ^ L₁ := (by omega : card κ ≤ 2 ^ a).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP := (w333706 F 𝒢 a X L₁).2.2.2.1 (κ ⊕ κ ⊕ κ) y _ hsa (by omega) hX hcard hy
    (w978032 hX (by omega) w536068)
  have heq : MvPolynomial.aeval y (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
      MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) = w563317 t g d := by
    simp [w563317, y, div_eq_mul_inv, mul_assoc]
  rw [heq] at hP
  have w128125 : w353121 a 2 + w353121 a 1 ≤ w353121 a 3 := w997786.w418161 a 2 1
  exact w997786.w781718 (by omega) le_rfl (by omega) hP

theorem w054133 {m m' n : Type} [Fintype m] [DecidableEq m] (M : Matrix m n ℚ) (σ : m' → m) :
    M.submatrix σ id = (Matrix.of fun y i => if i = σ y then (1 : ℚ) else 0) * M := by
  ext y l
  simp [Matrix.mul_apply]

theorem w376337 (w932139 : w702182) {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] (e : ι' ≃ ι)
    {x : ι → ℚ} {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : w950587 x V U G) :
    w950587 (x ∘ e) (V.submatrix id e) (U.submatrix id e) G := by
  classical
  have hx : (x ∘ e) ∘ e.symm = x := by funext l; simp
  refine w932139.1 ι ι' κ κ β β (x ∘ e) e.symm V U (V.submatrix id e) (U.submatrix id e) 1 0 1 (Equiv.refl β) G G
    le_rfl ?_ ?_ (by simp) (by rw [hx]; exact h)
  · ext k l; simp
  · ext k l; simp

theorem w531373 {𝒢 : Germ ℚ} {a X L : ℕ} {J : ℝ} {ι ι' β : Type} [Fintype ι] [Fintype ι'] [Fintype β]
    [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (e : ι' ≃ ι) (h : 𝒢.w972198 a X L J f v u) : 𝒢.w972198 a X L J (f ∘ e) v u := by
  obtain ⟨⟨⟨hcard, hreg⟩, hsum⟩, hind, hB, hinv⟩ := h
  refine ⟨⟨⟨(Fintype.card_congr e).le.trans hcard, fun l => hreg (e l)⟩, ?_⟩, ?_, hB, hinv⟩
  · rw [show (∑ l : ι', Height.logHeight₁ (𝒢.z.val ((f ∘ e) l))) = ∑ l : ι, Height.logHeight₁ (𝒢.z.val (f l)) from
      Equiv.sum_comp e fun l => Height.logHeight₁ (𝒢.z.val (f l))]
    exact hsum
  · have w441061 : LinearMap.ker (LinearMap.funLeft ℚ ℚ e) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective ℚ ℚ e e.surjective)
    exact hind.map' (LinearMap.funLeft ℚ ℚ e) w441061

end w439130.V.w121505.w232270
