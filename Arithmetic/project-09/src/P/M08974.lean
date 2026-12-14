module
public import P.M34581
public import P.M19130
public import P.M36917
public import P.M32015
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open NumberField Height Module MvPolynomial Finset

variable {n : ℕ}

section w487288

variable {R : Type} [CommRing R]

private def w982453 (x : Fin n → R) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 1 x) (-(1 + ∑ i, x i))

private def w768310 (s : Fin n) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 0 fun i => if i = s then 1 else 0) (-1)

@[simp] private theorem w305189 (x : Fin n → R) : w982453 x 0 = 1 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem w254793 (x : Fin n → R) (i : Fin n) :
    w982453 x i.castSucc.succ = x i := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem w646325 (x : Fin n → R) : w982453 x (Fin.last _) = -(1 + ∑ i, x i) :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem w098088 (s : Fin n) : w768310 (R := R) s 0 = 0 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem w960668 (s i : Fin n) :
    w768310 (R := R) s i.castSucc.succ = if i = s then 1 else 0 := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem w900524 (s : Fin n) : w768310 (R := R) s (Fin.last _) = -1 :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem w765766 (i : Fin n) :
    i.castSucc.succ ≠ Fin.last (n + 1) := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

@[simp] private theorem w513897 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]

private theorem w358125 {P : Fin (n + 2) → Prop} (h0 : P 0)
    (h : ∀ i : Fin n, P i.castSucc.succ) (hl : P (Fin.last _)) (j : Fin (n + 2)) : P j := by
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j =>
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

private theorem w335763 {S : Type} [CommRing S] (f : R →+* S) (y : Fin n → R)
    (j : Fin (n + 2)) :
    f (w982453 y j) = w982453 (f ∘ y) j := by
  induction j using w358125 <;> simp [map_sum]

end w487288

private def w514256 (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n ⊕ Empty) ℤ :=
  w982453 fun i => X (.inl i)

private theorem w546454 {F : Type} [Field F] (x : Fin n → F) (j : Fin (n + 2)) :
    aeval (Sum.elim x Empty.elim) (w514256 n j) = w982453 x j := by
  rw [w514256, ← AlgHom.coe_toRingHom, w335763]
  congr 1
  funext i
  simp

private theorem w474632 {F : Type} [Field F] (x : Fin n → F) (s : Fin n)
    (j : Fin (n + 2)) : aeval (Sum.elim x Empty.elim) (pderiv (.inl s) (w514256 n j)) =
      w768310 s j := by
  unfold w514256
  induction j using w358125 <;> simp [map_sum, pderiv_X, Pi.single_apply]

section Jacobian

variable {F : Type} [Field F]

private def v761929 (o : Fin (n + 2)) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (if c.castSucc.succ = o then Fin.last _ else c.castSucc.succ, if o = 0 then Fin.last _ else 0)

private def w622088 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  w768310 s k.1 / w982453 x k.1 - w768310 s k.2 / w982453 x k.2

private theorem w277142 (x : Fin n → F) (hx : ∀ j, w982453 x j ≠ 0)
    (o : Fin (n + 2)) :
    (Matrix.of fun s c => w622088 x s (v761929 o c)).det * ∏ j, w982453 x j =
      (if o = Fin.last _ then 1 else -1) * w982453 x o := by
  have hxi : ∀ i, x i ≠ 0 := fun i => by simpa using hx i.castSucc.succ
  have hY : 1 + ∑ i, x i ≠ 0 := fun h => hx (Fin.last _) (by simp [h])
  have hP : ∏ j, w982453 x j = (∏ i, x i) * -(1 + ∑ i, x i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp
  have w594193 : -1 - ∑ i, x i ≠ 0 := fun h => hY (by linear_combination -h)
  have w625366 : -∑ i, x i + -1 ≠ 0 := fun h => hY (by linear_combination -h)
  have hd : ∀ i, (x i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hxi i)
  have hx0 : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxi i
  rw [hP]
  induction o using w358125 with
  | h0 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false w513897)]
    have hM : (Matrix.of fun s c => w622088 x s (v761929 0 c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (-(1 + ∑ i, x i)⁻¹) * 1 := by
      ext s c
      simp only [w622088, v761929, Matrix.of_apply]
      by_cases h : c = s
      · subst h
        simp
        field_simp
        ring
      · simp [h, Ne.symm h]
        field_simp
        ring
    have h := w159965.w355453 n (fun s => (x s)⁻¹)
      (fun _ => -(1 + ∑ i, x i)⁻¹) (fun _ => 1) hd
    rw [hM, h]
    simp only [one_mul, div_inv_eq_mul, Finset.prod_inv_distrib, ← Finset.mul_sum, w305189]
    field_simp
    ring
  | h i =>
    have hM : (Matrix.of fun s c => w622088 x s (v761929 i.castSucc.succ c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) +
          ((1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0) * (if c = i then 1 else 0) := by
      ext s c
      simp only [w622088, v761929, Matrix.of_apply]
      by_cases hc : c = i
      · subst hc
        by_cases hs : s = c
        · subst hs
          simp
          field_simp
          ring
        · simp [hs]
          field_simp
          ring
      · by_cases hs : s = c
        · subst hs
          simp [hc]
        · simp [hc, hs, Ne.symm hs]
    have h := w159965.w355453 n (fun s => (x s)⁻¹)
      (fun s => (1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0)
      (fun c => if c = i then 1 else 0) hd
    rw [hM, h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_inv_distrib, w254793]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (w765766 i))]
    have := hxi i
    field_simp
    ring
  | hl =>
    have hM : (Matrix.of fun s c => w622088 x s (v761929 (Fin.last _) c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (0 : F) * 0 := by
      ext s c
      simp only [w622088, v761929, Matrix.of_apply]
      by_cases hs : s = c
      · subst hs
        simp
      · simp [hs, show ¬c = s from Ne.symm hs]
    have h := w159965.w355453 n (fun s => (x s)⁻¹) (fun _ => (0 : F))
      (fun _ => 0) hd
    rw [hM, h]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one,
      Finset.prod_inv_distrib, w646325, ite_true]
    field_simp

end Jacobian

section Bounds

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : e ≤ e') (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w721313 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    v992012 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem w004384 {σ ι : Type} [Fintype ι] (f : ι → σ) {g : ℕ}
    (h : Fintype.card ι + 1 ≤ g) : v992012 g (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_), ?_⟩
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => by rw [totalDegree_X]; omega)
  · have hX : ∀ i, w966260.w930355.w526300 (X (f i) : MvPolynomial σ ℤ) = 1 := fun i =>
      w966260.w930355.w289370 _ _
    change w966260.w930355.w526300 _ ≤ _
    calc w966260.w930355.w526300 (1 + ∑ i, X (f i) : MvPolynomial σ ℤ)
        ≤ w966260.w930355.w526300 (1 : MvPolynomial σ ℤ) +
            ∑ i, w966260.w930355.w526300 (X (f i) : MvPolynomial σ ℤ) :=
          (w966260.w930355.w187810 _ _).trans (Nat.add_le_add_left (w966260.w930355.w856059 _ _) _)
      _ = 1 + Fintype.card ι := by simp [hX, w966260.w930355.w775602]
      _ ≤ 2 ^ g := by have := Nat.lt_two_pow_self (n := g); omega

private theorem w597311 {g : ℕ} (h : n + 1 ≤ g) (j : Fin (n + 2)) :
    v992012 g (w514256 n j) := by
  unfold w514256
  induction j using w358125 with
  | h0 => exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  | h i => simpa using w721313 (by omega) (Sum.inl i : Fin n ⊕ Empty)
  | hl =>
    have hb := w004384 (fun i : Fin n => (Sum.inl i : Fin n ⊕ Empty)) (g := g)
      (by simpa using h)
    rw [w646325]
    refine ⟨by rw [totalDegree_neg]; exact hb.1, ?_⟩
    change w966260.w930355.w526300 _ ≤ _
    rw [w966260.w930355.w423254]
    exact hb.2

private theorem w911388 {F : Type} [Field F] {e : ℕ} (he : n + 1 ≤ e)
    (x : Fin n → F) {j : Fin (n + 2)} (hj : w982453 x j = 0) : w536890 e x := by
  revert hj
  induction j using w358125 with
  | h0 => simp
  | h i => exact fun hj => ⟨X i, X_ne_zero i, w721313 (by omega) i, by simpa using hj⟩
  | hl =>
    intro hj
    refine ⟨1 + ∑ i, X i, fun h => ?_, w004384 id (by simpa using he), ?_⟩
    · have := congrArg constantCoeff h
      simp [map_sum, constantCoeff_X] at this
    · rw [w646325, neg_eq_zero] at hj
      simpa [map_sum] using hj

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by have := Nat.le_self_pow (n := b + 2) (by omega) (b + 2); omega) (hG.2 b)

private theorem w914967 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w745953 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b ≤ G b := by
  have := w914967 hG b
  nlinarith

private theorem w045138 {G : ℕ → ℕ} (hG : w767388 G) (g d : ℕ) :
    (g + 3) ^ 2 + d ≤ G (G (g + d)) := by
  have h1 := w331226 hG (g + d)
  have h2 := w914967 hG (G (g + d))
  nlinarith

private theorem w659456 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99)
    (b : ℕ) :
    G^[k] b ≤ G' b :=
  ((Function.monotone_iterate_of_id_le (fun b => (w331226 hL.1 b).le) hk) b).trans (hL.2 b)

private theorem w854226 {H B C S : ℝ} {g n : ℕ} (hn : n ≤ g) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hS : S ≤ n * H) (h : H - B ≤ 1 / ((((g + 3) ^ 2 : ℕ) : ℝ) + 1) * S + C) :
    H ≤ (1 + 1 / (g + 1) : ℝ) * B + 2 * C := by
  have hn' : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  push_cast at h
  have hq : (0 : ℝ) < (g + 3) ^ 2 + 1 := by positivity
  have he : 1 / (((g : ℝ) + 3) ^ 2 + 1) * S ≤ H / (g + 2) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hq (by positivity)]
    have h1 : S * (g + 2) ≤ n * H * (g + 2) := mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : (n : ℝ) * (g + 2) ≤ (g + 3) ^ 2 + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hH]
  have h3 : H / (g + 2) * (g + 2) = H := div_mul_cancel₀ H (by positivity)
  have h4 : H * (g + 1) ≤ (B + C) * (g + 2) := by nlinarith
  rw [show (1 + 1 / (g + 1) : ℝ) * B + 2 * C = ((g + 2) * B + 2 * C * (g + 1)) / (g + 1) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  nlinarith

end Bounds

section Frames

variable {F : Type} [Field F]

private def v455516 (x : Fin n → F) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  w982453 x k.1 / w982453 x k.2

private def w271542 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  (w768310 s k.1 - w768310 s k.2 * v455516 x k) / w982453 x k.2

private theorem w292592 (x : Fin n → F) (hx : ∀ j, w982453 x j ≠ 0) (o : Fin (n + 2)) :
    w015344 (v455516 x) (w271542 x) (v761929 o) =
      (Matrix.of fun s c => w622088 x s (v761929 o c)).det := by
  unfold w015344
  congr 1
  ext s c
  have h1 := hx (v761929 o c).1
  have h2 := hx (v761929 o c).2
  simp only [Matrix.of_apply, w271542, v455516, w622088]
  field_simp

private theorem w040088 (abv : AbsoluteValue F ℝ) (x : Fin n → F)
    (hx : ∀ j, w982453 x j ≠ 0) (o : Fin (n + 2)) :
    Real.log (abv (w015344 (v455516 x) (w271542 x) (v761929 o))) =
      Real.log (abv (w982453 x o)) - ∑ j, Real.log (abv (w982453 x j)) := by
  have h := congrArg abv (w277142 x hx o)
  rw [map_mul, map_mul, map_prod] at h
  have hp : 0 < ∏ j, abv (w982453 x j) := Finset.prod_pos fun j _ => abv.pos (hx j)
  have w513829 : abv (w015344 (v455516 x) (w271542 x) (v761929 o)) =
      abv (w982453 x o) / ∏ j, abv (w982453 x j) := by
    rw [w292592 x hx, eq_div_iff hp.ne', h]
    split_ifs <;> simp
  rw [w513829, Real.log_div (abv.pos (hx o)).ne' hp.ne', Real.log_prod fun j _ => (abv.pos (hx j)).ne']

private def w599872 (x : Fin n → F) (f : F → ℝ) : Fin (n + 2) :=
  (Finite.exists_max fun j => f (w982453 x j)).choose

private theorem w210469 (x : Fin n → F) (f : F → ℝ) :
    (⨆ j, f (w982453 x j)) = f (w982453 x (w599872 x f)) :=
  le_antisymm (ciSup_le (Finite.exists_max fun j => f (w982453 x j)).choose_spec)
    (le_ciSup (f := fun j => f (w982453 x j)) (Finite.bddAbove_range _) (w599872 x f))

end Frames

section w262670

variable {F : Type} [Field F] [NumberField F]

private theorem w343794 (x : Fin n → F) (w : FinitePlace F) {j : Fin (n + 2)}
    (hj : w (w982453 x j) ≠ 1) : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 := by
  revert hj
  induction j using w358125 with
  | h0 => simp
  | h i => exact fun hj => Or.inr ⟨i, by simpa using hj⟩
  | hl => exact fun hj => Or.inl fun h => hj (by rw [w646325, map_neg_eq_map, h])

private theorem w162841 (x : Fin n → F) (hx : ∀ j, w982453 x j ≠ 0) :
    logHeight (w982453 x) -
        ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          w874488.w370835 w ≤
      w449595 (w015344 (v455516 x) (w271542 x)) (fun I s => v455516 x (I s))
        (fun v => v761929 (w599872 x v)) (fun w => v761929 (w599872 x w)) := by
  classical
  obtain ⟨T, hT⟩ := v878938.w339702.w267053 (w982453 x)
  have hunit : ∀ w ∉ T, ∀ j, w (w982453 x j) = 1 := fun w hw j => hT w hw j (hx j)
  have w353089 : ∀ (v : InfinitePlace F) o,
      Real.log (v (w015344 (v455516 x) (w271542 x) (v761929 o))) =
        Real.log (v (w982453 x o)) - ∑ j, Real.log (v (w982453 x j)) :=
    fun v o => w040088 v.1 x hx o
  have w607588 : ∀ (w : FinitePlace F) o,
      Real.log (w (w015344 (v455516 x) (w271542 x) (v761929 o))) =
        Real.log (w (w982453 x o)) - ∑ j, Real.log (w (w982453 x j)) :=
    fun w o => w040088 w.1 x hx o
  have w728137 : ∀ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (w982453 x j)) +
      ∑ w ∈ T, Real.log (w (w982453 x j)) = 0 :=
    fun j => v665907.w111065 _ (hx j) T fun w hw => hunit w hw j
  have w065358 : ∀ w : FinitePlace F, (w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1) →
      w ∈ T := by
    intro w hw
    by_contra w738511
    rcases hw with h | ⟨i, h⟩
    · have := hunit w w738511 (Fin.last _)
      rw [w646325, map_neg_eq_map] at this
      exact h this
    · exact h (by simpa using hunit w w738511 i.castSucc.succ)
  have w967068 : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      w874488.w370835 w =
        ∑ w ∈ T, if w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 then w874488.w370835 w else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_mem_eq_sum_of_subset
      (s := {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}) _
      (fun w hw => Finset.mem_filter.2 ⟨w065358 w hw.1, hw.1⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
  have hH : logHeight (w982453 x) = ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (w015344 (v455516 x) (w271542 x) (v761929 (w599872 x v)))) +
      ∑ w ∈ T, Real.log (w (w015344 (v455516 x) (w271542 x) (v761929 (w599872 x w)))) := by
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.log (v (w982453 x j)) =
        ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (w982453 x j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ w ∈ T, ∑ j, Real.log (w (w982453 x j)) =
        ∑ j, ∑ w ∈ T, Real.log (w (w982453 x j)) :=
      Finset.sum_comm
    have hP : ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (w982453 x j)) +
        ∑ j, ∑ w ∈ T, Real.log (w (w982453 x j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => w728137 j
    rw [v878938.w339702.w142139 (w982453 x) 0 (w305189 x) T hT]
    simp only [w353089, w607588, mul_sub, Finset.sum_sub_distrib, w210469]
    linarith
  unfold w449595
  rw [w967068, finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · beta_reduce
    rw [Finset.sum_sub_distrib, hH, add_sub_assoc]
    gcongr with w
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨s, hs⟩ := h1
        simp only [v455516, map_div₀] at hs
        by_cases ha : w (w982453 x (v761929 (w599872 x w) s).1) = 1
        · refine absurd (w343794 x w (j := (v761929 (w599872 x w) s).2) fun hb => hs ?_) h2
          rw [ha, hb, div_one]
        · exact absurd (w343794 x w ha) h2
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  · intro w hw
    by_contra w738511
    apply hw
    have hnot : ¬∃ s, w (v455516 x (v761929 (w599872 x w) s)) ≠ 1 := by
      simp only [not_exists, not_not]
      intro s
      simp only [v455516, map_div₀, hunit w w738511, div_one]
    simp only [w607588, hunit w w738511, Real.log_one, Finset.sum_const_zero, sub_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]

end w262670

theorem w613709 : w039142 := by
  intro G G' hL hQ g n hn F _ _ x
  have hg3 : G (G (G g)) ≤ G' g := w659456 hL (k := 3) (by norm_num) g
  by_cases hz : ∃ j, w982453 x j = 0
  · obtain ⟨j, hj⟩ := hz
    have h1 := w331226 hL.1 g
    have h2 := w331226 hL.1 (G g)
    have h3 := w331226 hL.1 (G (G g))
    exact Or.inl (w911388 (by omega) x hj)
  simp only [not_exists] at hz
  have hcard : Fintype.card (Fin n ⊕ Empty) + Fintype.card (Fin (n + 2) × Fin (n + 2)) ≤
      (g + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Fintype.card_prod]
    nlinarith
  have w700477 : ∀ j, v992012 ((g + 3) ^ 2)
      (w514256 n j) :=
    w597311 (by nlinarith)
  have htan : v732650 (fun i : Empty => (i.elim : MvPolynomial (Fin n ⊕ Empty) ℤ))
      (Sum.elim x Empty.elim) fun s l => if l = .inl s then 1 else 0 :=
    ⟨fun i => i.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => by simp [eq_comm],
      fun _ i => i.elim⟩
  have hquot : ∀ k : Fin (n + 2) × Fin (n + 2),
      aeval (Sum.elim x Empty.elim) (w514256 n k.2) ≠ 0 ∧
        aeval (Sum.elim x Empty.elim) (w514256 n k.2) * v455516 x k =
          aeval (Sum.elim x Empty.elim) (w514256 n k.1) := by
    intro k
    rw [w546454, w546454]
    have := hz k.2
    exact ⟨this, by rw [v455516]; field_simp⟩
  have hderiv : ∀ (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)),
      aeval (Sum.elim x Empty.elim) (w514256 n k.2) *
          w271542 x s k =
        ∑ l, (if l = .inl s then 1 else 0) *
          (aeval (Sum.elim x Empty.elim) (pderiv l (w514256 n k.1)) -
            aeval (Sum.elim x Empty.elim) (pderiv l (w514256 n k.2)) * v455516 x k) := by
    intro s k
    rw [Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, w474632, w546454]
    have := hz k.2
    unfold w271542
    field_simp
  rcases hQ ((g + 3) ^ 2) (Fin n) Empty (Fin (n + 2) × Fin (n + 2)) (fun i => i.elim)
      (fun k => w514256 n k.1)
      (fun k => w514256 n k.2) hcard
      (fun i => i.elim) (fun k => ⟨w700477 k.1, w700477 k.2⟩) F (Sum.elim x Empty.elim) _ (v455516 x)
      (w271542 x) htan hquot hderiv with hE | hF
  · have h1 : (g + 3) ^ 2 ≤ G (G g) := by simpa using w045138 hL.1 g 0
    exact Or.inl (w211533 ((hL.1.1         h1).trans hg3) hE)
  right
  have w513829 : ∀ o, w015344 (v455516 x) (w271542 x) (v761929 o) ≠ 0 := fun o h => by
    have := w277142 x hz o
    rw [← w292592 x hz, h, zero_mul] at this
    split_ifs at this
    · exact hz o (by linear_combination -this)
    · exact hz o (by linear_combination this)
  have hF' := hF (fun v => v761929 (w599872 x v)) (fun w => v761929 (w599872 x w)) (fun _ => w513829 _)
    (fun _ => w513829 _)
  have w757326 : logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ logHeight (w982453 x) := by
    have : w982453 x ∘ Fin.castSucc = Fin.cons 1 x := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => F) _ _ _
    rw [← this]
    exact logHeight_comp_le _ _
  have hS : ∑ l, logHeight₁ (Sum.elim x Empty.elim l) ≤
      n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    calc ∑ i, logHeight₁ (x i)
        ≤ ∑ _i : Fin n, logHeight (Fin.cons 1 x : Fin (n + 1) → F) :=
          Finset.sum_le_sum fun i _ => ?_
      _ = n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by simp
    rw [logHeight₁_eq_logHeight]
    have : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
      funext j
      fin_cases j <;> simp
    rw [this]
    exact logHeight_comp_le _ _
  have w967068 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      w874488.w370835 w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hC : 0 ≤ (G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _) hD
  have key := w854226
    (B := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), w874488.w370835 w)
    hn (logHeight_nonneg _) hC hS
    (by linarith [w162841 x hz])
  have w688451 : 2 * G ((g + 3) ^ 2 + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
    have h1 := hL.1.1 (w045138 hL.1 g (finrank ℚ F))
    have h2 := w745953 hL.1 (G (G (G (g + finrank ℚ F))))
    have h3 : G (G (G (G (g + finrank ℚ F)))) ≤ G' (g + finrank ℚ F) :=
      w659456 hL (k := 4) (by norm_num) _
    omega
  have w129781 : (2 * G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast w688451
  unfold w300917
  nlinarith [mul_le_mul_of_nonneg_right w129781 hD]

end w439130.V.w618655.w798481
