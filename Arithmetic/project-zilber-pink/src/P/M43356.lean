import P.M79516
import P.M69088
import P.M67010

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix w581521.w380013 w581521.w380013.K Filter
open MvPolynomial hiding funext
open w692049 (w793557 Eqv w277309 w042895 v558972)
open w933418 (w940399 v159054 v083616)
open w964983.P (w902096)
variable {D : w063846} {C : D.v410370} {p d d' M k κ j : ℕ} {α β : w427199 D.n ℚ} {f g : w295602 D.n ℝ → ℂ} {x : w295602 D.n ℝ}

theorem w305471 (h : w940399 D D d α) (h' : w940399 D D d β) {A B : w427199 D.n ℤ} (a : w277309 A = (d : ℚ) • α) (b : w277309 B = (d : ℚ) • β)
    (c : w217210 (M * d ^ 2) A B) : ∃ γ ∈ D.w499190 M, α = w430843 γ * β := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have k : ∀ {α β : w427199 D.n ℚ} {A B : w427199 D.n ℤ}, w940399 D D d β → w277309 A = (d : ℚ) • α → w277309 B = (d : ℚ) • β → w217210 (M * d ^ 2) A B →
      ∃ Z : w427199 D.n ℤ, w277309 (1 + (M : ℤ) • Z) = α * β⁻¹ := fun {α β A B} h a b c => by
    obtain ⟨B', b'⟩ := (w991203.1 h).2.2.2.2.2
    choose Z w512847 using c
    have e : α = β + ((M : ℚ) * d) • w277309 (of Z) := smul_right_injective _ d0 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (w512847 i j)
      simp only [smul_add, ← a, ← b]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, w277309, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this)
    refine ⟨of Z * B', (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, e, add_mul, w518282 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (w277309 (of Z) * w277309 B') = _
    simp only [b', smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast]
  obtain ⟨Z, e⟩ := k h' a b c
  obtain ⟨Z', e'⟩ := k h b a fun i j => dvd_sub_comm.1 (c i j)
  obtain ⟨γ, g1, g2⟩ := w329596 (w138600 h (w991288 h')) e (e'.trans (by rw [Matrix.mul_inv_rev, inv_eq_left_inv (w518282 h')]))
  exact ⟨γ, w257436.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, by
    rw [show w430843 γ = _ from (congrArg w277309 g2).trans e, mul_assoc, w840396 h', mul_one]⟩
theorem v302180 (S : Set (w427199 D.n ℚ)) (N : ℕ) (w314287 : 0 < N) (A : w427199 D.n ℚ → w427199 D.n ℤ)
    (h : ∀ α ∈ S, ∀ β ∈ S, w217210 N (A α) (A β) → ∃ γ ∈ D.w499190 M, α = w430843 γ * β) : ∃ T : Finset (w427199 D.n ℚ),
      T.card ≤ N ^ D.n ^ 2 ∧ ↑T ⊆ S ∧ ∀ α ∈ S, ∃! β, β ∈ T ∧ ∃ γ ∈ D.w499190 M, α = w430843 γ * β := by
  classical
  have : NeZero N := ⟨w314287.ne'⟩
  let r : Setoid S := ⟨fun α β => ∃ γ ∈ D.w499190 M, α.1 = w430843 γ * β.1, fun α => ⟨1, one_mem _, by
    rw [show w430843 1 = 1 from L.w533388, one_mul]⟩, fun ⟨γ, g, e⟩ => ⟨γ⁻¹, inv_mem g, by
      rw [e, ← mul_assoc, show w430843 γ⁻¹ * w430843 γ = 1 from (L.w619373 γ).2, one_mul]⟩,
    fun ⟨γ, g, e⟩ ⟨δ, g', e'⟩ => ⟨γ * δ, mul_mem g g', by rw [e, e', w697218, mul_assoc]⟩⟩
  have i : Function.Injective fun q : Quotient r => fun i : Fin D.n × Fin D.n => (A q.out.1 i.1 i.2 : ZMod N) :=
    fun q q' e => Quotient.out_equiv_out.1 (h _ q.out.2 _ q'.out.2 fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun e (i, j)).symm)
  have := Fintype.ofInjective _ i
  refine ⟨Finset.univ.image fun q : Quotient r => q.out.1, Finset.card_image_le.trans ((Fintype.card_le_of_injective _ i).trans_eq
    (by simp [pow_two])), fun _ m => ?_, fun α m => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ⟦⟨α, m⟩⟧),
      r.symm (Quotient.mk_out (s := r) ⟨α, m⟩)⟩, fun _ ⟨a, b⟩ => ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
    exact q.out.2
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 a
    rw [(Quotient.sound (s := r) (a := ⟨α, m⟩) b).trans q.out_eq]
theorem w856632 : w024336 := fun D d M m => by
  have ch : ∀ d, ∃ A : w427199 D.n ℚ → w427199 D.n ℤ, ∀ α, w940399 D D d α → w277309 (A α) = (d : ℚ) • α := fun d => by
    choose! A h using fun α (h : w940399 D D d α) => (w991203.1 h).2.2.2.2.1
    exact ⟨A, h⟩
  refine ⟨?_, fun p j κ c => ?_⟩
  · obtain ⟨A, h⟩ := ch d
    obtain rfl | d0 := d.eq_zero_or_pos
    · exact ⟨∅, fun α a => a.1.false.elim⟩
    exact (v302180 {α | w940399 D D d α} (M * d ^ 2) (by positivity) A fun α a β b => w305471 a b (h α a) (h β b)).imp
      fun T t α a => (t.2.2 α a).exists
  obtain ⟨A, h⟩ := ch (p ^ j)
  obtain d0 | d0 := (p ^ j).eq_zero_or_pos
  · exact ⟨∅, Nat.zero_le _, by simp, fun α a => (a.1.1.ne' d0).elim⟩
  rw [mul_comm 2, pow_mul, pow_mul]
  refine v302180 _ _ (by positivity) A fun α ⟨a, e⟩ β ⟨b, e'⟩ k => w305471 a b (h α a) (h β b) fun r s => ?_
  obtain ⟨i, X, e⟩ := w557443 m (w206640.2 fun q => (w206640.1 e q).trans (w206640.1 e' q).symm)
  rw [Nat.cast_mul]
  refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 ((c.pow_right j).pow_right 2)) (IsCoprime.dvd_of_dvd_mul_left
    (Nat.isCoprime_iff_coprime.2 (c.pow_right i)) ⟨p ^ j * X r s, Int.cast_injective (α := ℚ) ?_⟩) (k r s)
  have e1 := congrFun (congrFun e r) s
  have w694113 := congrFun (congrFun (h α a) r) s
  have w033666 := congrFun (congrFun (h β b) r) s
  simp only [Matrix.sub_apply, Matrix.smul_apply, w277309, map_apply, smul_eq_mul] at e1 w694113 w033666 ⊢
  push_cast at w694113 w033666 ⊢
  linear_combination (p : ℚ) ^ i * (w694113 - w033666) + p ^ j * e1

theorem w285445 (h : w940399 D D d α) : D.v463352 D α :=
  ⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (w518282 h))).trans (Fintype.card_fin _), rfl, h.2.1⟩
theorem w337968 (cn : w964983.w731612) (h : w940399 D D d α) (m : x ∈ D.X) : D.w825404 (v083616 α) x ≠ 0 ∧
    ∀ β, D.w825404 (v083616 (β * α)) x = D.w825404 (v083616 β) (v159054 α x) * D.w825404 (v083616 α) x := by
  have a : N.v298013 D (w343542 α) := ⟨isUnit_det_of_right_inverse (B := w343542 α⁻¹) (by rw [← L.w932100, w518282 h, L.w261683]),
    L.w381899 h.2.1⟩
  have := (cn D).1 _ (w234091.Ab.w556210 a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)
  rw [show (w343542 α).map Complex.ofReal = v083616 α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
  exact ⟨this.1, fun β => w728465 β α ▸ this.2.1 _⟩
def v728589 (k : ℕ) (α : w427199 D.n ℚ) (f : w295602 D.n ℝ → ℂ) (x : w295602 D.n ℝ) : ℂ := f (v159054 α x) / D.w825404 (v083616 α) x ^ k
theorem w971093 (cn : w964983.w731612) (h : w940399 D D d α) (m : x ∈ D.X) : v728589 k β f (v159054 α x) = D.w825404 (v083616 α) x ^ k * v728589 k (β * α) f x := by
  rw [v728589, v728589, (w337968 cn h m).2, w354353, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (w337968 cn h m).1)]
theorem w788502 (cn : w964983.w731612) (a : D.w387038 M k f) {γ : w473129 D.n} (g : γ ∈ D.w499190 M) (h : w940399 D D d α) (m : x ∈ D.X) :
    v728589 k (w430843 γ * α) f x = v728589 k α f x := by
  rw [v728589, v728589, (w337968 cn h m).2, w354353, w149260, a.2 γ g (v159054 α x) (h.2.1.2 x m), mul_pow, ← w743427,
    mul_div_mul_left _ _ (pow_ne_zero _ (w337968 cn (w316940 g) (x := v159054 α x) (h.2.1.2 x m)).1)]
theorem w186267 (a : D.w387038 M k f) (b : D.w387038 M κ g) : D.w387038 M (k + κ) fun x => f x * g x :=
  ⟨(w902096 D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem w638585 (a : D.w387038 M k f) (n : ℕ) : D.w387038 M (k * n) fun x => f x ^ n :=
  ⟨(w902096 D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem w414554 {M' : ℕ} (a : D.w387038 M k f) (h : M ∣ M') : D.w387038 M' k f := ⟨a.1, fun γ c => a.2 γ (w912113 h c)⟩
theorem w162713 {ι : Type} {θ : w295602 D.n ℝ → ι → ℂ} (w : v568754.w654877 D M θ k) (i : ι) : D.w387038 M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
variable (v : w793557 p)
theorem w255983 (x : w295602 D.n ℝ) (i) : v.ν (C.θ 3 x i) ≤ v558972 C v x :=
  le_ciSup (f := fun i => v.ν (C.θ 3 x i)) (Finite.bddAbove_range _) i
theorem w285094 (m : x ∈ D.X) : 0 < v558972 C v x ∧ ∃ i, v558972 C v x = v.ν (C.θ 3 x i) := by
  obtain ⟨i, e⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  have : Nonempty _ := ⟨i⟩
  exact ⟨(v.ν.pos e).trans_le (w255983 v x i), (exists_eq_ciSup_of_finite).imp fun _ => Eq.symm⟩
theorem w294367 (w : ∀ i, D.w387038 3 k fun y => C.θ 3 y i) (h3 : 3 ∣ M) :
    w042895 C v M κ f ↔ D.w387038 M (k * κ) f ∧ ∀ y ∈ D.X, v.ν (f y) ≤ v558972 C v y ^ κ := by
  have e := fun γ (g : γ ∈ D.w499190 M) y m => (funext fun i => (w i).2 γ (w912113 h3 g) y m :
    C.θ 3 (v089970 γ y) = D.w825404 (γ.1.map Int.cast) y ^ k • C.θ 3 y)
  exact ⟨fun h => ⟨⟨h.1, fun γ g y m => by rw [pow_mul]; exact h.2.2 γ g y m _ (e γ g y m)⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2,
    fun γ g y m s q => by rw [h.1.2 γ g y m, pow_mul, smul_left_injective ℂ
      ((C.base 3 three_pos dvd_rfl).1.model.ne y m) (q.symm.trans (e γ g y m))]⟩⟩
theorem w387021 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) {z : ι → ℂ} {r : ℝ}
    (b : ∀ i, v.ν (z i) ≤ r) : v.ν (eval z P) ≤ (∑ μ ∈ P.support, v.ν (P.coeff μ)) * r ^ n := by
  rw [eval_eq', Finset.sum_mul]
  refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun μ m => ?_)
  rw [map_mul, map_prod, ← (DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans (h (mem_support_iff.1 m)),
    Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => v.ν.nonneg _) fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left₀ (v.ν.nonneg _) (b i) _)) (v.ν.nonneg _)
theorem w408417 (cn : w964983.w731612) (sl : w234091.SL) (m : 0 < M) (a : D.w387038 M k f) : ∃ S : Finset (D.X → ℂ),
    (∀ F, F ∈ S ↔ ∃ γ ∈ D.w499190 3, F = D.X.restrict (v728589 k (w430843 γ) f)) ∧ D.X.restrict f ∈ S ∧
    ∀ F ∈ S, ∃ F' ∈ D.w414667, F = D.X.restrict F' ∧ ∀ γ ∈ D.w499190 3, D.X.restrict (w964983.v276258 D γ k F') ∈ S := by
  obtain ⟨T, t⟩ := (w856632 D 1 M m).1
  have w379032 : {F | ∃ γ ∈ D.w499190 3, F = D.X.restrict (v728589 k (w430843 γ) f)}.Finite :=
    (T.finite_toSet.image fun β => D.X.restrict (v728589 k β f)).subset (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨β, b, δ, c, e⟩ := t _ (w316940 g)
      refine ⟨β, b, funext fun x => Eq.trans ?_ (w788502 cn a (inv_mem c) (w316940 g) x.2)⟩
      rw [e, ← mul_assoc, show w430843 δ⁻¹ * w430843 δ = 1 from (L.w619373 δ).2, one_mul]
      rfl)
  refine ⟨w379032.toFinset, fun F => w379032.mem_toFinset, w379032.mem_toFinset.2 ⟨1, one_mem _, funext fun x => ?_⟩, fun F h => ?_⟩
  · show f x = v728589 k (w430843 1) f x
    rw [v728589, show w430843 (1 : w473129 D.n) = 1 from L.w533388, w221738, w501138, w964983.P.w827375 cn x.2, one_pow, div_one]
  obtain ⟨γ, g, rfl⟩ := w379032.mem_toFinset.1 h
  refine ⟨_, (((sl D _ (w285445 (w316940 g))).1 M m).choose_spec.2 k f a).1, rfl, fun δ c => w379032.mem_toFinset.2
    ⟨γ * δ, mul_mem g c, funext fun x => ?_⟩⟩
  show v728589 k (w430843 γ) f (v089970 δ x) / D.w825404 (δ.1.map Int.cast) x ^ k = _
  rw [← w149260, w971093 cn (w316940 c) x.2, ← w743427, mul_div_cancel_left₀ _ (pow_ne_zero _ (w337968 cn (w316940 c) x.2).1), w697218]
  rfl
theorem v832321 (cn : w964983.w731612) (sl : w234091.SL) (w419095 : w624951.w190434) (w : v568754.w654877 D 3 (C.θ 3) k) (m : 0 < M) (a : D.w387038 M (k * κ) f) :
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ D.X, v.ν (f y) ≤ p ^ j * v558972 C v y ^ κ := by
  obtain ⟨S, -, s1, s2⟩ := w408417 cn sl m a
  obtain ⟨P, p1, -, p2, w042049⟩ := w419095 D 3 k κ _ _ S w s2
  refine ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 v.hp.1.one_lt : (1 : ℝ) < p)).eventually_ge_atTop
    (1 + ∑ e ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ))).mono fun j b y h =>
      le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_pos (w285094 v h).1 κ).le)
  have z := (w042049 ⟨y, h⟩ (f y)).trans (Finset.prod_eq_zero s1 (sub_self _))
  have r := pow_pos (w285094 (C := C) v h).1 κ
  have t : ∀ e, 0 ≤ ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ) := fun e => Finset.sum_nonneg fun _ _ => v.ν.nonneg _
  by_contra! c
  have c1 := (le_mul_of_one_le_left r.le (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => t e))).trans_lt c
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_neg_eq] at z
  have u := pow_pos (r.trans c1) P.natDegree
  refine (mul_lt_mul_of_pos_right c u).not_ge (le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) r.le) u.le))
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (((map_pow v.ν _ _).symm.trans ((congrArg v.ν z.symm).trans (v.ν.map_neg _))).trans_le
    (v.ν.sum_le _ _)) (v.ν.nonneg _)).trans ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun e q => ?_))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 q)
  have := w387021 v (p2 e) (w255983 v y)
  rw [hn, show e + n + 1 - e = n + 1 by omega, pow_mul, pow_succ] at this
  rw [map_mul, map_pow, hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le c1.le n) r.le) (t e))) (by positivity)) (v.ν.nonneg _)).trans_eq ?_
  ring

end w581521.w438664.Q
