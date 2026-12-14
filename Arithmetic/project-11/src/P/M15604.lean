import P.M33178
import P.M51451

section

noncomputable section
namespace w403962.w820376.w552837
open MvPolynomial w205963

private abbrev w689974 {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  {i // aeval a (ξ i) ≠ 0}

private abbrev v834387 {d N : ℕ} (r : ℕ) (a : Fin d → ℚ)
    (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ w689974 a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 Y b s r a)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if w011551 S i = 0 then 1 else 0

private def w356441 (i : Fin r) : MvPolynomial (Fin s ⊕ v834387 r a ξ) ℤ :=
  X (.inr (.inl i)) - C (shift S i)

private def w653774 (i : Fin r) : MvPolynomial (Fin s ⊕ v834387 r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * w356441 S ξ i ^ k

private def w651751 (l : Fin d) : MvPolynomial (Fin s ⊕ v834387 r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * w356441 S ξ i

private def w215121 (c : ℕ) : v834387 r a ξ → MvPolynomial (Fin s ⊕ v834387 r a ξ) ℤ
  | .inl i => w653774 S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (w651751 S ξ)
                       (w205963.w475112 S.scale c (ξ k.1))

private def v779970 : Fin s ⊕ v834387 r a ξ → ℚ
  | .inl j => S.v812463 j
  | .inr (.inl i) => w011551 S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def v466447 (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ v834387 r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * w808791 S w j l

private def v739766 (i : Fin r) : ℚ := (S.eqn i).sum fun k P =>
    aeval S.v812463 P * (k * w011551 S i ^ (k - 1))

private theorem w854328 (i : Fin r) :
    v739766 S i = (S.eqn i).derivative.eval₂ (aeval S.v812463).toRingHom (w011551 S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, v739766,
      Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem w001099 (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

private theorem w269104 (i : Fin r) : aeval (v779970 S ξ) (w356441 S ξ i) = w011551 S i := by
  simp [w356441, v779970]

private theorem w262902 (P : MvPolynomial (Fin s) ℤ) :
    aeval (v779970 S ξ) (rename Sum.inl P) = aeval S.v812463 P := by
  rw [aeval_rename]
  rfl

private theorem w420013 (l : Fin d) : aeval (v779970 S ξ) (w651751 S ξ l) = S.scale * a l := by
  rw [← w001099 S l, Fintype.sum_sum_type]
  simp only [w651751, map_add, map_sum, map_mul, map_intCast, aeval_X, w269104,
    eq_intCast, v779970, w759676.v750023.v812463, w011551, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem w352571 (i : Fin r) : aeval (v779970 S ξ) (w653774 S ξ i) = 0 := by
  have h := (S.w211844 i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [w653774, Polynomial.sum_def, map_sum, map_mul, map_pow, w262902,
      w269104]
  exact h

private theorem w061604 (v : Fin s ⊕ v834387 r a ξ → ℚ) (i : Fin r) :
    w220306 (v779970 S ξ) v (w653774 S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.v812463 (pderiv l P) * v (.inl l)) * w011551 S
        i ^ k) + v739766 S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      w220306 (v779970 S ξ) v (rename Sum.inl P) = ∑ l,
          aeval S.v812463 (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m =>
        (X (Sum.inl m) : MvPolynomial (Fin s ⊕ v834387 r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => v779970 S ξ (Sum.inl m)) = S.v812463 := funext fun _ => rfl
    rw [w781064]
    simp only [aeval_X, w651834, hp]
  have hs : w220306 (v779970 S ξ) v (w356441 S ξ i) = v (.inr (.inl i)) := by
    rw [w356441, w356784, w651834, w042866, sub_zero]
  simp only [w653774, v739766, Polynomial.sum_def, w556684, w984290, w000428, hr, hs,
    map_pow, w262902, w269104, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem w255798 (v : Fin s ⊕ v834387 r a ξ → ℚ) (l : Fin d) :
    w220306 (v779970 S ξ) v (w651751 S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i,
          (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [w651751, w356441, w828871, w556684, w347570, w356784, w651834,
    w042866, sub_zero]
  push_cast
  rfl

private theorem w002350 {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : v834387 r a ξ) :
    aeval (v779970 S ξ) (w215121 S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact w352571 S ξ i
  · simp [w215121, v779970]
  · simp only [w215121, map_sub, map_mul, aeval_C, aeval_X, w164211, w420013, v779970]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      w212706 _ (hξ k.1)]
    simp

private theorem w167224 (c : ℕ) (v : Fin s ⊕ v834387 r a ξ → ℚ) (k : w689974 a ξ) :
    w220306 (v779970 S ξ) v (w215121 S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (w205963.w475112 S.scale c (ξ k.1))) * w220306 (v779970 S ξ) v (w651751 S
            ξ l) := by
  simp only [w215121, w356784, w347570, w651834, w781064, w420013]
  push_cast
  rfl

private theorem w907191 (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s)
    (l : Fin d) :
    w220306 (v779970 S ξ) (v466447 S ξ w j) (w651751 S ξ l) = S.scale * w808791 S w j l := by
  rw [w255798]
  simp only [v466447, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    w808791, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem w946564 {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : w534390 S w)
    (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : v834387 r a ξ) :
    w220306 (v779970 S ξ) (v466447 S ξ w j) (w215121 S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [w215121, w061604, w854328]
    simp only [v466447, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [w215121, w356784, w651834, w042866]
    simp [v466447]
  · rw [w167224]
    simp only [w907191 S ξ w hq]
    rw [w115136 _ (hξ k.1)]
    simp [v466447]

private theorem w097737 (c : ℕ) (i j : v834387 r a ξ) :
    aeval (v779970 S ξ) (pderiv (.inr j) (w215121 S ξ c i)) =
      w220306 (v779970 S ξ) (fun l => if l = .inr j then 1 else 0) (w215121 S ξ c i) :=
  (w833977 _ _ _).symm

private theorem w046844 (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : w534390 S w)
    (hq : S.scale ≠ 0) :
    aeval (v779970 S ξ) (w820376.w057328.v882934 (w215121 S ξ c)) ≠ 0 := by
  rw [w820376.w057328.v882934, AlgHom.map_det]
  set M := (aeval (v779970 S ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (w215121 S ξ c i)) with w357003
  have hM : ∀ i j, M i j = w220306 (v779970 S ξ) (fun l => if l = .inr j then 1 else 0)
      (w215121 S ξ c i) := by
    intro i j
    rw [w357003, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w097737]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, w215121, w061604, Polynomial.sum_def]
  have w206190 : M.toBlocks₁₁ = Matrix.diagonal (v739766 S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, w215121, w061604, Polynomial.sum_def,
        Matrix.diagonal_apply]
  have w785179 : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, w215121, w356784,
      w651834, w042866]
    simp
  have w092758 : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, w215121, w356784,
      w651834, w042866]
    simp
  have w866190 : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, w167224, w255798]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, w206190, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, w785179, Matrix.det_fromBlocks_zero₁₂, w092758, w866190,
    Matrix.det_one, Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [w854328]
  exact (hS i).1

private theorem w962556 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem w704052 (i : Fin r) : (w356441 S ξ i).totalDegree ≤ 1 ∧
    w403962.w526300 (w356441 S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (w294053 _ _).trans ?_⟩
  rw [w052090, w103574]
  have := w962556 S i
  omega

private theorem w856799 (hY : 2 ≤ Y) (i : Fin r) :
    (w653774 S ξ i).totalDegree ≤ 2 * b ∧ w403962.w526300 (w653774 S ξ i) ≤ Y ^ (3 * b) := by
  have w217862 := (S.w211844 i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b :=
      fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans w217862.1
  have w800729 := w704052 S ξ i
  rw [w653774, Polynomial.sum_def]
  constructor
  · refine w840866 _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ v834387 r a ξ)
        ((S.eqn i).coeff k)).trans (w217862.2 k).1
    have h2 := (totalDegree_pow (w356441 S ξ i) k).trans (Nat.mul_le_mul_left k w800729.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [w217862.1])
    refine (w897109 _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (w403962.w748342 _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [w945582 Sum.inl_injective]
        exact (w217862.2 k).2
      · exact (w403962.w473754 _ _).trans ((Nat.pow_le_pow_left (w800729.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem w867896 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (w651751 S ξ l).totalDegree ≤ 1 ∧ w403962.w526300 (w651751 S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.w087159.2
  have hR := S.inv.2.2.2
  have w099323 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le
      (w840866 _ _ fun k _ => w475841 _ _)
      (w840866 _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (w704052 S ξ i).1
  · have h1 : w403962.w526300 (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) :
        MvPolynomial (Fin s ⊕ v834387 r a ξ) ℤ) ≤ s * (2 * (Y ^ b * Y ^ b)) := by
      refine (w897109 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [w218220, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : w403962.w526300 (∑ i, C (S.right l (.inr i)) * w356441 S ξ i) ≤ r * (2 * (Y ^ b * Y ^
        b)) := by
      refine (w897109 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (w403962.w748342 _ _).trans ?_
      rw [w052090]
      have h3 := (w704052 S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (w403962.w187810 _ _).trans ?_
    have w879496 : d ≤ Y ^ b := hb.trans (w403962.w526343 hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul w879496 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem w193086 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : w759676.v721114 2 c P) :
    (aeval (w651751 S ξ) (w205963.w475112 S.scale c P)).totalDegree ≤ c ∧
      w403962.w526300 (aeval (w651751 S ξ) (w205963.w475112 S.scale c P)) ≤ Y ^ (c + b * c + (3
          * b + 1) * c) := by
  have hq := S.w087159.2
  have w099323 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, w759676.v721114 (Y ^ (3 * b + 1)) 1 (w651751 S ξ l) := fun l => by
    have := w867896 S ξ hY hd hb l
    exact ⟨this.1, by rw [pow_one]; exact this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [w205963.w475112, map_sum]
  constructor
  · exact w840866 _ _ fun m hm' =>
        (w759676.w336911 _ hL m _).1.trans ((one_mul _).le.trans (hm m hm'))
  · refine (w403962.w856059 _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (w759676.w336911 _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right w099323 (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = w403962.w526300 P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [w403962.w526300, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem w788603 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (hξ : ∀ i, w759676.v721114 2 c (ξ i))
    (i : v834387 r a ξ) : w759676.v721114 Y (4 * (c + 1) * (b + 1)) (w215121 S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := w856799 S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (w294053 _ _).trans ?_⟩
    rw [w052090, w103574]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := w193086 S ξ hY hd hb _ (hξ k.1)
    have hq := S.w087159.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((w475841 _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (w294053 _ _).trans ?_⟩
    rw [w218220, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem w971493 (hc : ∀ i, S.v812463 i ≠ 0) (l : Fin s ⊕ v834387 r a ξ) :
    v779970 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [v779970, shift]
    split_ifs with h <;> simp [h]
  · simp [v779970]
  · exact k.2

private theorem w139380 (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, w759676.v721114 2 c (ξ i))
    (l : Fin s ⊕ v834387 r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ w403962.w526300 P ≤ Y ^ (c + 3 * b + 1) ∧
      v779970 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.w087159.2
  have w879496 : d ≤ Y ^ b := hb.trans (w403962.w526343 hY b)
  have w099323 : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      w840866 _ _ fun l _ => (w475841 _ _).trans (by omega), ?_, ?_⟩
    · refine (w897109 _ _ (B := Y ^ b)
          fun l _ => by rw [w218220]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ w879496
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [v779970, w759676.v750023.v812463]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (w840866 _ _ fun l _ =>
        (w475841 _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (w403962.w187810 _ _).trans ?_
      rw [w052090]
      have h1 : w403962.w526300 (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (w897109 _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [w218220, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := w962556 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ w879496
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [v779970, w011551, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [v779970]⟩
    rw [w052090]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem w761599 : w679797 := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.w087159.1
  have w795580 : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : v834387 r a ξ ≃ Fin (Fintype.card (v834387 r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ v834387 r a ξ ≃ Fin s ⊕ Fin (Fintype.card (v834387 r a ξ)) :=
      Equiv.sumCongr (Equiv.refl _) e
  have hσ : (v779970 S ξ ∘ σ.symm) ∘ σ = v779970 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (v834387 r a ξ), fun i => rename σ (w215121 S ξ c (e.symm i)),
    v779970 S ξ ∘ σ.symm, Matrix.of fun j u => v466447 S ξ w j (σ.symm u), fun k =>
    σ (.inr (.inr (.inr k))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_,
    fun l => w971493 S ξ hc _,
    ⟨fun j u => by simp [σ, v466447], fun j i => ?_⟩, fun i => by simp [σ, v779970],
    fun k => ⟨by simp [σ, v779970], fun j => by simp [σ, v466447]⟩, fun l =>
        w139380 S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [v834387, w689974, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin] at this ⊢
    omega
  · have h := w788603 S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (w945582 σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact w002350 S ξ w795580 (e.symm i)
  · have key : aeval (v779970 S ξ ∘ σ.symm)
        (w820376.w057328.v882934 fun i => rename σ (w215121 S ξ c (e.symm i))) =
            aeval (v779970 S ξ) (w820376.w057328.v882934 (w215121 S ξ c)) := by
      rw [w820376.w057328.v882934, w820376.w057328.v882934, AlgHom.map_det,
        AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (v834387 r a ξ))) = σ (.inr (e.symm j)) := by
        simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact w046844 S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact w946564 S ξ w hS hq w795580 j (e.symm i)

end w403962.w820376.w552837
