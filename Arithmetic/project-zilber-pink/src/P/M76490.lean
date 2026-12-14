import P.M88285

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
open NormedSpace (exp)
variable {n : ℕ} {D : w063846} {x x' y u v : w295602 D.n ℝ} {P P' γ : w473129 D.n} {T : ℝ}

theorem w305471 (hy : y ∈ D.X) (hu : u ∈ w715738 D.L) (d : 𝐐[D, y] (u - y) (u - y) < 2 / 3) : u ∈ D.X := by
  have p := w915505 hy
  have C := w130284 hy
  obtain ⟨Y, a, z, b, t, e⟩ := w133764 p hu
  suffices k : z = y by
    rw [e, k]
    exact w421469 Y hy
  obtain ⟨-, e1, e2, -⟩ := a.ex p
  have w317680 : w178655 D.L y *ᵥ z = z := t ▸ w805931
  have w753228 : exp (-ad D.L ℝ Y) *ᵥ z = v401834 D y u := by
    show _ = w178655 D.L y *ᵥ u
    rw [e, ← w317680, mulVec_mulVec z (exp (ad D.L ℝ Y)), e1, ← mulVec_mulVec, v594492 p, w317680]
  have bu : exp (-ad D.L ℝ Y) *ᵥ u = z := by rw [e, mulVec_mulVec, mul_eq_one_comm.1 (w755093 _), one_mulVec]
  have w603763 := e2.posSemidef.dotProduct_mulVec_nonneg (u - z)
  rw [← mulVec_mulVec, mulVec_sub, bu, w753228] at w603763
  replace w603763 := w603763.trans_eq (w128473 y (u - z) (z - v401834 D y u)).symm
  replace w317680 : v401834 D y z = z := w317680
  have w456038 : 𝐐[D, y] u (v401834 D y u) = 𝐐[D, y] z z := by
    rw [w111766.w128473, w111766.w128473, C.sq, w317680, e]
    exact congrArg _ ((w530703 D).iso Y z z)
  have w475049 := C.w226964 z u
  have w303567 := C.w011492 (u - y) (v401834 D y (u - y))
  have w824431 := C.w011492 (u - z) (u - y)
  rw [w317680] at w475049
  rw [C.w226964, map_sub (v401834 D y), show v401834 D y y = y from w805931, sub_sub_sub_cancel_right] at w303567
  rw [sub_sub_sub_cancel_left] at w824431
  generalize 𝐐[D, y] (u - y) (u - y) = δ at d w303567 w824431
  have w353047 : 𝐐[D, y] (y - z) (y - z) < 4 := by
    generalize 𝐐[D, y] (y - z) (y - z) = ε at w824431 ⊢
    simp only [map_sub, LinearMap.sub_apply, C.w226964, C.w705123 (v401834 D y u) u, C.w705123 u z] at w603763 w303567 w824431
    linarith
  refine w118672 p b t fun k => ?_
  obtain ⟨v, v0, k⟩ := exists_mulVec_eq_zero_iff.2 k
  rw [← w550753, add_mulVec, ofNat_mulVec, pow_two, ← mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at k
  have w629055 := C.v840495 (y - z) ⁅y - z, v⁆
  rw [show ⁅y - z, ⁅y - z, v⁆⁆ = _ from k, w857025] at w629055
  have w839076 := mul_le_mul_of_nonneg_left (C.v840495 (y - z) v) (C.w374192 (y - z))
  nlinarith [mul_lt_mul_of_pos_right (mul_self_lt_mul_self (C.w374192 _) w353047) (C.v308542 v0)]

theorem w033987 {g : w427199 D.n ℝ} (H : ∀ u v : w295602 D.n ℝ, g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆) : w954675 D.L g := fun u =>
  mulVec_injective (funext fun v => (mulVec_mulVec v _ _).symm.trans ((H u v).trans (mulVec_mulVec v _ _)))

theorem w728312 (H : w954675 D.L (w656176 ℝ γ)) (m : x ∈ D.X) (m' : w656176 ℝ γ *ᵥ x ∈ D.X) {M : ℕ} (c : w217210 M γ.1 1) : γ ∈ D.w499190 M :=
  Subgroup.subset_closure ⟨⟨fun a => mulVec_injective (funext fun b => w189024 (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, w454314, ← w114744, ← w114744, w454314, w454314]
      exact H.w059037 _ _)),
    Set.Subset.antisymm (Set.image_subset_iff.2 fun _ k => R.w407083 H (w619373 γ).1 (w915505 m) m' ((w770728 m).ge k)) fun v k =>
      ⟨_, (w770728 m).le (R.w554838 H (w619373 γ).1 (w915505 m) m' k), by rw [v089970, mulVec_mulVec, (w619373 γ).1, one_mulVec]⟩⟩, c⟩

theorem w295511 (i : Fin D.n) : w656176 ℝ (P' * P⁻¹) *ᵥ w007793 P i = w007793 P' i := by rw [← w394273, inv_mul_cancel_right]
theorem w957068 (v : w295602 D.n ℝ) (i : Fin D.n) : (w007793 P').repr (w656176 ℝ (P' * P⁻¹) *ᵥ v) i = (w007793 P).repr v i := by
  rw [w012618, w012618, mulVec_mulVec, ← w283727, inv_mul_cancel_left]

theorem w475379 (m : x ∈ D.X) (m' : x' ∈ D.X) (h1 : ∀ i j k, (w007793 P').repr ⁅w007793 P' i, w007793 P' j⁆ k = (w007793 P).repr ⁅w007793 P i, w007793 P j⁆ k)
    (h2 : ∀ i j, P'.1 i j % 3 = P.1 i j % 3)
    (h3 : 𝐐[D, x'] (w656176 ℝ (P' * P⁻¹) *ᵥ x - x') (w656176 ℝ (P' * P⁻¹) *ᵥ x - x') < 2 / 3) : P' * P⁻¹ ∈ D.w499190 3 := by
  have k : ∀ i j, w656176 ℝ (P' * P⁻¹) *ᵥ ⁅w007793 P i, w007793 P j⁆ = ⁅w007793 P' i, w007793 P' j⁆ := fun i j =>
    (w007793 P').ext_elem fun k => (w957068 _ k).trans (h1 i j k).symm
  have H : w954675 D.L (w656176 ℝ (P' * P⁻¹)) := w033987 fun u v => by
    rw [← (w007793 P).sum_repr u, ← (w007793 P).sum_repr v]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, mulVec_sum, mulVec_smul, k, w295511]
  refine w728312 H m (w305471 m' (H.w715738 (w619373 _).1 (w915505 m)) h3) fun p q => ?_
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (h2 p k).symm) _

theorem v302180 {A ι : Type} [Fintype ι] (f : A → ι → ℝ) {N : ι → ℝ} (w314287 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) :
    ∃ s : Finset A, (s.card : ℝ) ≤ ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ s, ∀ i, |f a' i - f a i| < 1 := by
  classical
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, Nat.cast_zero.trans_le (Finset.prod_nonneg fun i _ => by linarith [w314287 i]), fun a => isEmptyElim a⟩
  refine ⟨(Fintype.piFinset fun i => Finset.Icc (-(⌈N i⌉₊ : ℤ)) ⌈N i⌉₊).image (Function.invFun fun a i => ⌊f a i⌋),
    (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun a => ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_),
      fun i => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (Function.invFun_eq (f := fun a i => ⌊f a i⌋) ⟨a, rfl⟩) i)⟩⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    gcongr with i
    rw [Int.card_Icc, show ((⌈N i⌉₊ : ℤ) + 1 - -⌈N i⌉₊).toNat = 2 * ⌈N i⌉₊ + 1 by omega]
    push_cast
    linarith [Nat.ceil_lt_add_one (w314287 i)]
  · have := abs_le.1 ((h a i).trans (Nat.le_ceil _))
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), by exact_mod_cast (Int.floor_le _).trans this.2⟩

theorem w877969 {a b : ℝ} (p : ∃ m : ℤ, a = m) (q : ∃ m : ℤ, b = m) (h : |a - b| < 1) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro p q
  have : |a - b| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
theorem w085426 (t : 2 ≤ T) {r : ℝ} {i j : ℕ} (h : r ^ 2 ≤ T ^ i) (l : i ≤ j) : |r| ≤ T ^ j :=
  abs_le.2 (abs_le_of_sq_le_sq' (h.trans ((w487574 t (by omega)).trans_eq (pow_mul T j 2))) (by positivity))
theorem w977868 (t : 2 ≤ T) {r : ℝ} {i : ℕ} (z : 0 ≤ r) (h : r ≤ T ^ i) : r ^ 2 ≤ T ^ (i + i) := (pow_two r).trans_le (w052607 t h h z)
theorem w612665 (t : 2 ≤ T) (i : ℕ) {k l : ℕ} (h : k ≤ l) : (2 * T ^ i + 3) ^ k ≤ T ^ ((i + 3) * l) := by
  have a : 1 ≤ T ^ i := one_le_pow₀ (by linarith)
  have b : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two t 3
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ (i + 3) by rw [pow_add]; nlinarith) k).trans ?_
  rw [← pow_mul]
  exact w487574 t (Nat.mul_le_mul_left _ h)

theorem w799273 (m : x ∈ D.X) {A : ℝ} (w160042 : 0 ≤ A) {R : Fin D.n → ℝ} (h : ∀ i, |R i * (w007793 P).repr u i - R i * (w007793 P).repr v i| < 1)
    (k : ∀ i, D.n ^ 2 * 𝐐[D, x] (w007793 P i) (w007793 P i) ≤ A * R i ^ 2) : 𝐐[D, x] (u - v) (u - v) ≤ A ∧ 𝐐[D, x] (v - u) (v - u) ≤ A := by
  refine (and_iff_left_of_imp fun a => ?_).2 ((w213170 m (P := P) (A := A / D.n ^ 2) fun i => ?_).trans ?_)
  · rwa [← neg_sub, ← neg_one_smul ℝ, w857025, neg_one_sq, one_mul]
  · have := (sq_lt_one_iff_abs_lt_one _).2 (h i)
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 i.pos) 2), map_sub, Finsupp.sub_apply]
    nlinarith [mul_le_mul_of_nonneg_left (k i) (sq_nonneg ((w007793 P).repr u i - (w007793 P).repr v i)),
      mul_le_mul_of_nonneg_left this.le w160042]
  · by_cases z : (D.n : ℝ) ^ 2 = 0
    · rwa [z, zero_mul]
    · exact (mul_div_cancel₀ _ z).le

theorem w676976.w074208 (s : w676976 D x P T) (l : D.n ≤ n) {j : ℕ} (h : 𝐐[D, x] v v ≤ T ^ j) (i : Fin D.n) :
    (w007793 P).repr v i ^ 2 ≤ T ^ (j + w221971 n) := (U.w074208 s.1 v i).trans (w052607 s.2.1 h ((s.v757872 l).2 i) ((w130284 s.1).w374192 _))
theorem w676976.v122109 (s : w676976 D x P T) (i : Fin D.n) : 𝐐[D, x] (w007793 P i) (w007793 P i) ≤ T ^ 1 := (s.2.2 i).trans_eq (pow_one T).symm
theorem w676976.v749107 (s : w676976 D x P T) (l : D.n ≤ n) (j : ℕ) (i : Fin D.n) : (T ^ j * (w007793 P).repr x i) ^ 2 ≤ T ^ (j + j + (n + w221971 n)) :=
  (mul_pow _ _ 2).trans_le (w052607 s.2.1 (w977868 s.2.1 (pow_nonneg (by linarith [s.2.1]) j) le_rfl)
    (s.w074208 l ((w544884 (w915505 s.1)).trans (w548571 l s.2.1)) i) (sq_nonneg _))
theorem o097893 (l : D.n ≤ n) (t : 2 ≤ T) {q : ℝ} (z : 0 ≤ q) (h : q ≤ T ^ 1) : D.n ^ 2 * q ≤ T ^ (n + n + 1) :=
  w052607 t (w977868 t (Nat.cast_nonneg _) (w548571 l t)) h z

def e2 (n : ℕ) : ℕ := (w221971 n + 3 * n + 2 + 3) * (3 * (n * (n * n)))
theorem v500975 (l : D.n ≤ n) (t : 2 ≤ T) {A ι : Type} [Fintype ι] (x : A → w295602 D.n ℝ) (P : A → w473129 D.n) (s : ∀ a, w676976 D (x a) (P a) T)
    (f : A → ι → ℝ) {N : ι → ℝ} (w314287 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) : ∃ S : Finset A,
      (S.card : ℝ) ≤ T ^ e2 n * ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ S, P a' * (P a)⁻¹ ∈ D.w499190 3 ∧ ∀ i, |f a' i - f a i| < 1 := by
  refine (v302180 (ι := (Fin 3 × Fin D.n × Fin D.n × Fin D.n) ⊕ ι) (fun a => Sum.elim (fun p =>
    ![(w007793 (P a)).repr ⁅w007793 (P a) p.2.1, w007793 (P a) p.2.2.1⁆ p.2.2.2, ((P a).1 p.2.1 p.2.2.1 % 3 : ℤ),
      T ^ (n + 1) * (w007793 (P a)).repr (x a) p.2.1] p.1) (f a)) (N := Sum.elim (fun _ => T ^ (w221971 n + 3 * n + 2)) N)
    (Sum.forall.2 ⟨fun _ => pow_nonneg (by linarith) _, w314287⟩) fun a => Sum.forall.2 ⟨fun ⟨c, i, j, k⟩ => ?_, h a⟩).imp fun S =>
      And.imp (le_trans' ?_) (forall_imp fun a => Exists.imp fun a' => And.imp_right fun k => ⟨?_, fun i => k (.inr i)⟩)
  · have C := w130284 (s a).1
    fin_cases c
    · exact w085426 t ((s a).w074208 l ((C.v840495 _ _).trans (w052607 t ((s a).v122109 i) ((s a).v122109 j) (C.w374192 _))) k) (by omega)
    · have : |(P a).1 i j % 3| ≤ 2 := abs_le.2 (by omega)
      exact le_trans (b := 2) (show |(((P a).1 i j % 3 : ℤ) : ℝ)| ≤ 2 by exact_mod_cast this)
        (t.trans (le_self_pow₀ (by linarith) (by omega)))
    · exact w085426 t ((s a).v749107 l _ i) (by omega)
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (w612665 t _ (by gcongr)) (Finset.prod_nonneg fun i _ => by linarith [w314287 i])
  · refine w475379 (s a).1 (s a').1 (fun i j r => w877969 (w188514 (w274503 (w386199 i) (w386199 j)) r) (w188514 (w274503 (w386199 i) (w386199 j)) r)
      (k (.inl (0, i, j, r)))) (fun i j => Int.cast_injective (w877969 ⟨_, rfl⟩ ⟨_, rfl⟩ (k (.inl (1, i, j, j)))))
      ((w799273 (s a').1 (P := P a') (A := 1 / 2) (by norm_num) (R := fun _ => T ^ (n + 1)) (fun i => ?_) fun i => ?_).2.trans_lt
        (by norm_num))
    · rw [w957068]
      exact k (.inl (2, i, i, i))
    · have := o097893 l t ((w130284 (s a').1).w374192 _) ((s a').v122109 i)
      linarith [w533347 t this this, show (T ^ (n + 1)) ^ 2 = T ^ (n + n + 1 + 1) by ring]

end w581521.w926680.U
