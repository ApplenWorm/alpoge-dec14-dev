import P.M36312
import P.M55328

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial Finset w080456

variable {r k : ℕ}

private def w719858 (I : Finset (Fin (r * k))) : Prop := w532678 (k := k) (v530034 I) = I

private instance : DecidablePred (w719858 (r := r) (k := k)) := fun _ => decEq _ _

private theorem w719858.eq {I I' : Finset (Fin (r * k))} (hI : w719858 I) (hI' : w719858 I')
    (h : v530034 I = v530034 I') : I = I' :=
  hI.symm.trans ((congrArg (w532678 (k := k)) h).trans hI')

private theorem w886733 {m : ℕ} (hm : m ≤ k) (I : w489830 m (r * k)) (i : Fin r) :
    v530034 I.1 i ≤ k := by
  have h1 := Finsupp.le_degree i (v530034 I.1)
  rw [w611063] at h1
  have := I.2.2
  omega

private theorem w215700 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (w532678 (k := k) μ).card = μ.degree := by
  rw [← w611063, w511828 hμ]

private def w142755 {R : Type} [CommRing R] (m : ℕ) :
    Matrix (w489830 m (r * k)) (w489830 m (r * k)) R := fun I I' =>
  if w719858 I.1 then (if v530034 I'.1 = v530034 I.1 then 1 else 0) else if I' = I then 1 else 0

private theorem w780050 {R : Type} [CommRing R] (m : ℕ) :
    (w142755 (R := R) (r := r) (k := k) m).det = 1 := by
  have hz : ∀ I : w489830 m (r * k), ¬w719858 I.1 → ∀ I' : w489830 m (r * k), w719858 I'.1 →
      w142755 (R := R) m I I' = 0 := by
    intro I hI I' hI'
    unfold w142755
    rw [if_neg hI, if_neg]
    rintro rfl
    exact hI hI'
  rw [Matrix.twoBlockTriangular_det _ (fun I => w719858 I.1) hz]
  have h1 : Matrix.toSquareBlockProp (w142755 (R := R) (r := r) (k := k) m)
      (fun I => w719858 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold w142755
    rw [if_pos I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (Subtype.ext (w719858.eq I.2 I'.2 ht.symm)))
  have h2 : Matrix.toSquareBlockProp (w142755 (R := R) (r := r) (k := k) m)
      (fun I => ¬w719858 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold w142755
    rw [if_neg I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]

private def w425361 (m : ℕ) (I : w489830 m (r * k)) : ℕ :=
  (if w719858 I.1 then m else 0) + I.1.card

private def w419460 (m : ℕ) (I : w489830 m (r * k)) : ℕ :=
  (Fintype.equivFin (w489830 m (r * k)) I : ℕ) + Fintype.card (w489830 m (r * k)) * w425361 m I

private theorem w415502 {m : ℕ} {I I' : w489830 m (r * k)}
    (h : w425361 m I < w425361 m I') : w419460 m I < w419460 m I' := by
  have h1 := (Fintype.equivFin (w489830 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (w489830 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  unfold w419460
  omega

private theorem w032218 {m : ℕ} {I I' : w489830 m (r * k)}
    (h : w419460 m I < w419460 m I') : w425361 m I ≤ w425361 m I' :=
  not_lt.1 fun hc => absurd h (not_lt.2 (w415502 hc).le)

private theorem w020260 {m : ℕ} :
    Function.Injective (w419460 (r := r) (k := k) m) := by
  have hN : ∀ I : w489830 m (r * k), w419460 m I % Fintype.card (w489830 m (r * k)) =
      (Fintype.equivFin (w489830 m (r * k)) I : ℕ) := fun I => by
    rw [w419460, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fintype.equivFin _ I).2]
  intro I I' h
  exact (Fintype.equivFin _).injective (Fin.ext (by rw [← hN, ← hN, h]))

private theorem w452879 {m : ℕ} {I : w489830 m (r * k)} (hI : ¬w719858 I.1) :
    w419460 m I < Fintype.card (w489830 m (r * k)) * m := by
  have h1 := (Fintype.equivFin (w489830 m (r * k)) I).2
  have h2 : Fintype.card (w489830 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (w489830 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  unfold w419460 w425361
  rw [if_neg hI, zero_add]
  omega

private theorem w846780 {m : ℕ} {I : w489830 m (r * k)} (hI : w719858 I.1) :
    Fintype.card (w489830 m (r * k)) * m ≤ w419460 m I := by
  have h := Nat.mul_le_mul_left (Fintype.card (w489830 m (r * k))) (Nat.le_add_right m I.1.card)
  unfold w419460 w425361
  rw [if_pos hI]
  omega

private theorem w941494 {m : ℕ} {I I' : w489830 m (r * k)} (hI : w719858 I.1)
    (h : w419460 m I < w419460 m I') : w719858 I'.1 ∧ I.1.card ≤ I'.1.card := by
  have hl := w032218 h
  unfold w425361 at hl
  rw [if_pos hI] at hl
  by_cases hI' : w719858 I'.1
  · rw [if_pos hI'] at hl
    exact ⟨hI', by omega⟩
  · rw [if_neg hI'] at hl
    have := I'.2.2
    omega

private theorem w719697 {m : ℕ} {I I' : w489830 m (r * k)} (hI : ¬w719858 I.1)
    (hI' : ¬w719858 I'.1) (h : w419460 m I < w419460 m I') : I.1.card ≤ I'.1.card := by
  have hl := w032218 h
  unfold w425361 at hl
  rwa [if_neg hI, if_neg hI', zero_add, zero_add] at hl

private theorem w282959 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (v530034 J) (if J = a then x else 0) = if J = a then monomial (v530034 a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def w975748 (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then 1 else 0) - (if J = I₀ then 1 else 0)

private theorem w672149 {I I₀ : Finset (Fin (r * k))} (h : v530034 I₀ = v530034 I) :
    w128203 (w975748 I I₀) = 0 := by
  simp only [w128203, w975748, map_sub, sum_sub_distrib, w282959, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem w678962 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I₀ I' : Finset (Fin (r * k))) :
    w231151 s (w975748 I I₀) I' =
      w733528 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        w733528 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [w231151, w975748, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem w306576 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I' : Finset (Fin (r * k))) :
    w231151 s (fun J => if J = I then 1 else 0) I' =
      w733528 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I := by
  simp [w231151, apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem w822744 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) : w733528 x I I = 1 := by
  simp [w733528]

private theorem w979461 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : w733528 x I J = 0 := by
  simp [w733528, h]

private def w802515 (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = w532678 α then P.coeff α else 0

private theorem w130693 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    w128203 (w802515 (k := k) P) = P := by
  simp only [w128203, w802515, map_sum, w282959]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [w511828 (hP α hα)]

private theorem w460918 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    w548576 ℓ (w802515 (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = w532678 α
  · obtain ⟨α, hα, rfl⟩ := h
    have w107972 : w802515 (k := k) P (w532678 α) = P.coeff α := by
      rw [w802515, sum_eq_single α]
      · simp
      · intro β hβ w713276
        rw [ite_eq_right]
        intro heq
        apply w713276
        rw [← w511828 (k := k) (hP β hβ), ← heq, w511828 (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [w107972, w215700 (hP α hα)]
    exact hle α
  · have w107972 : w802515 (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [w107972, Int.cast_zero, abs_zero, zero_mul]
    exact hB

private theorem w857475 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (P : MvPolynomial (Fin r) ℤ) : constantCoeff (w576920 s P) = aeval s P := by
  unfold w576920
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

section w738162
variable {F : Type} [Field F]

private theorem w465271 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : w489830 m (r * k)} (hI : w719858 I.1) :
    w246914 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (w142755 m) I c =
      ∑ I' : w489830 m (r * k), if v530034 I'.1 = v530034 I.1 then w231151 s c I'.1 else 0 := by
  unfold w246914 w142755
  simp only [hI, ite_true, ite_mul, one_mul, zero_mul]
  rfl

private theorem w200475 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : w489830 m (r * k)} (hI : w719858 I.1) :
    w246914 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (w142755 m) I c =
      (w576920 s (w128203 c)).coeff (v530034 I.1) := by
  rw [w465271 s c hI, w437918, coeff_sum]
  simp only [coeff_monomial]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I' : Finset (Fin (r * k)) => 1 ≤ I'.card ∧ I'.card < m)]
  have hz : ∑ I' : {I' : Finset (Fin (r * k)) // ¬(1 ≤ I'.card ∧ I'.card < m)},
      (if v530034 I'.1 = v530034 I.1 then w231151 s c I'.1 else 0) = 0 := by
    refine sum_eq_zero fun I' _ => if_neg fun h => I'.2 ?_
    have h1 := w611063 (k := k) I'.1
    rw [h, w611063] at h1
    rw [← h1]
    exact I.2
  rw [hz, add_zero]

private theorem w859753 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : w489830 m (r * k)} (hI : ¬w719858 I.1) :
    w246914 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (w142755 m) I c =
      w231151 s c I.1 := by
  unfold w246914 w142755
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem w868393 {m : ℕ} (s : Fin r → 𝓞 F) {I I' : w489830 m (r * k)}
    (hI : w719858 I.1) (hI' : w719858 I'.1) (hc : I.1.card ≤ I'.1.card) :
    w246914 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (w142755 m) I'
      (fun J => if J = I.1 then 1 else 0) = if I' = I then 1 else 0 := by
  rw [w465271 s _ hI', sum_eq_single I]
  · simp only [w306576, w822744]
    by_cases h : I' = I
    · rw [if_pos h, if_pos (congrArg (fun I : w489830 m (r * k) => v530034 I.1) h).symm]
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (w719858.eq hI' hI ht.symm))
  · intro b _ hb
    by_cases ht : v530034 b.1 = v530034 I'.1
    swap
    · rw [if_neg ht]
    rw [if_pos ht, w306576, w979461]
    intro hs
    have h1 := w611063 (k := k) b.1
    rw [ht, w611063] at h1
    exact hb (Subtype.ext (eq_of_subset_of_card_le hs (hc.trans h1.le)))
  · intro h
    exact absurd (mem_univ I) h

end w738162

theorem w721609 : w701582 := by
  intro F _ _ r m k s ℓ H T hm w062960 w947021
  refine ⟨{
    g := w142755 m
    unit := by rw [w780050]; exact isUnit_one
    adapted := ?_
    rank := w419460 m
    rank_inj := w020260
    cut := Fintype.card (w489830 m (r * k)) * m
    shift := ?_
    flat := ?_ }⟩
  · intro I I' h
    unfold w142755 at h
    by_cases hI : w719858 I.1
    · rw [if_pos hI] at h
      by_cases ht : v530034 I'.1 = v530034 I.1
      · rw [← w611063 (k := k) I'.1, ht, w611063]
      · exact absurd (if_neg ht) h
    · rw [if_neg hI] at h
      by_cases he : I' = I
      · rw [he]
      · exact absurd (if_neg he) h
  · intro I
    by_cases hI : w719858 I.1
    · refine ⟨fun J => if J = I.1 then 1 else 0,
        fun h => absurd h (not_lt.2 (w846780 hI)), ?_, ?_, ?_⟩
      · rw [w868393 s hI hI le_rfl, if_pos rfl]
      · intro I' hlt
        obtain ⟨hI', hc⟩ := w941494 hI hlt
        rw [w868393 s hI hI' hc, if_neg]
        rintro rfl
        exact lt_irrefl _ hlt
      · intro J
        dsimp only
        by_cases w513829 : J = I.1
        · rw [if_pos w513829, if_pos (congrArg Finset.card w513829)]
          simp
        · rw [if_neg w513829, abs_zero]
          split_ifs <;> norm_num
    · have w139591 : v530034 (w532678 (k := k) (v530034 I.1)) = v530034 I.1 :=
        w511828 (w886733 w062960 I)
      have w713276 : I.1 ≠ w532678 (v530034 I.1) := fun h => hI h.symm
      have hcard : (w532678 (k := k) (v530034 I.1)).card = I.1.card := by
        rw [← w611063, w139591, w611063]
      have w984689 : w719858 (w532678 (k := k) (v530034 I.1)) := by
        unfold w719858
        rw [w139591]
      have w107972 : v080867 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (w975748 I.1 (w532678 (v530034 I.1))) = 0 := by
        rw [w335946, w672149 w139591, map_zero]
      refine ⟨w975748 I.1 (w532678 (v530034 I.1)), fun _ => w107972, ?_, ?_, ?_⟩
      · rw [w859753 s _ hI, w678962, w822744,
          w979461 _ (fun hs => w713276 (eq_of_subset_of_card_le hs hcard.le)), sub_zero]
      · intro I' hlt
        by_cases hI' : w719858 I'.1
        · rw [w200475 s _ hI', w672149 w139591]
          simp [w576920]
        · have hc := w719697 hI hI' hlt
          rw [w859753 s _ hI', w678962, w979461,
            w979461, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ w984689)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        by_cases h1 : J = I.1
        · subst h1
          rw [w975748, if_pos rfl, if_neg w713276, if_pos rfl]
          norm_num
        · by_cases h2 : J = w532678 (v530034 I.1)
          · subst h2
            rw [w975748, if_neg h1, if_pos rfl, if_pos hcard]
            norm_num
          · rw [w975748, if_neg h1, if_neg h2, sub_self, abs_zero]
            split_ifs <;> norm_num
  · intro x hx
    obtain ⟨P, hP, hle⟩ := w947021 x hx
    have w248363 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i => degreeOf_le_iff.1 (hle.1 i) α hα
    have hdiag := w130693 w248363
    have hB : 0 ≤ Real.exp T * house (x : F) + Real.exp H :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (house_nonneg _)) (Real.exp_pos _).le
    refine ⟨w802515 P, ?_, ?_, w460918 w248363 hB hle.2⟩
    · rw [w335946, hdiag, ← w857475, constantCoeff_eq,
        hP 0 (by rw [(Finsupp.degree_eq_zero_iff 0).2 rfl]; exact hm), coeff_zero_C]
    · intro I w469651
      have hI : w719858 I.1 := by
        by_contra h
        exact absurd w469651 (not_le.2 (w452879 h))
      rw [w200475 s _ hI, hdiag, hP _ (by rw [w611063]; exact I.2.2), coeff_C, if_neg]
      intro h
      have h2 := w611063 (k := k) I.1
      rw [← h, (Finsupp.degree_eq_zero_iff 0).2 rfl] at h2
      have := I.2.1
      omega

theorem w244967 : w701582 := w721609

end w439130.w906888
