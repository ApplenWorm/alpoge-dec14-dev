import P.M83538
import P.M93877

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w338308
open Matrix Polynomial w581521.L w581521.w476069.w473444
open IsNilpotent (exp)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {A X Y : w427199 n K} {x e h t : w295602 n K} {a : K}

theorem w144029 (h : A * X = Y * A) (x : IsNilpotent X) (y : IsNilpotent Y) : A * exp X = exp Y * A := by
  obtain ⟨k, hk⟩ := x
  obtain ⟨l, hl⟩ := y
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left k l) hk),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right k l) hl), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]
theorem w232733 (h : IsNilpotent (ad L K x)) : w954675 L (exp (ad L K x)) := fun y => by
  have c1 : Commute (w250711 (ad L K x)) (w566685 (ad L K x)) := w292313 fun _ _ => (mul_assoc _ _ _).symm
  have c2 : Commute (w250711 (ad L K x)) (w717005 (ad L K x)) := w292313 fun _ _ => rfl
  have w915672 : Commute (w566685 (ad L K x)) (w717005 (ad L K x)) := w292313 fun _ _ => rfl
  have n1 := w915672.isNilpotent_add (w915629.v509967 h) (w372653.v509967 h)
  have w570428 := (c1.add_right c2).isNilpotent_sub (w289135.v509967 h) n1
  have z : exp (w250711 (ad L K x) - (w566685 (ad L K x) + w717005 (ad L K x))) (w447472 L K) = w447472 L K :=
    (IsNilpotent.exp_smul_eq_sum (k := 1) (m := w447472 L K) (by
      rw [pow_one]
      exact LinearMap.ext fun y => sub_eq_zero.2 (eq_add_of_sub_eq' ((w343292 x y).symm.trans (w064361 _ (w447472 L K) y).symm))) w570428).trans
      (by simp)
  have := IsNilpotent.exp_add_of_commute (((c1.add_right c2).symm).sub_right (.refl _)) n1 w570428
  rw [add_sub_cancel, IsNilpotent.exp_add_of_commute w915672 (w915629.v509967 h) (w372653.v509967 h), ← w289135.exp h, ← w915629.exp h, ← w372653.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this (w447472 L K)) y
  rwa [Module.End.mul_apply, z, Module.End.mul_apply, w807026, w312133, w064361] at this
theorem w973833 (h : IsNilpotent A) (z : A *ᵥ A *ᵥ A *ᵥ x = 0) : exp A *ᵥ x = x + A *ᵥ x + (2 : K)⁻¹ • A *ᵥ A *ᵥ x := by
  have := IsNilpotent.exp_smul_eq_sum (a := toLin' A) (k := 3) (m := x) (by simpa [pow_succ] using z) (h.map toLinAlgEquiv')
  rw [← toLin'_apply, show toLin' (exp A) = exp (toLin' A) from IsNilpotent.map_exp h toLinAlgEquiv']
  refine this.trans ?_
  simp [Finset.sum_range_succ, pow_succ, ← Rat.cast_smul_eq_qsmul K]
omit [CharZero K] in
theorem ev (h : A *ᵥ x = a • x) (P : K[X]) : aeval A P *ᵥ x = P.eval a • x := by
  have : ∀ k, A ^ k *ᵥ x = a ^ k • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  rw [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
omit [CharZero K] in
theorem w537118 (h : A * X = Y * A) (P : K[X]) : A * aeval X P = aeval Y P * A := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]

variable (L K) in
def U : Submonoid (w427199 n K) := .closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = exp (ad L K x)}
theorem w282784 (h : A ∈ U L K) : w954675 L A ∧ (∃ B ∈ U L K, A * B = 1) ∧ ∀ g g', w954675 L g → g * g' = 1 → g * A * g' ∈ U L K := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨x, h, rfl⟩ := h
    refine ⟨w232733 h, ⟨_, Submonoid.subset_closure ⟨-x, w846479 (L := L) x ▸ h.neg, rfl⟩, w846479 (L := L) x ▸ h.exp_mul_exp_neg_self⟩,
      fun g g' a i => ?_⟩
    have m : IsNilpotent (ad L K (g *ᵥ x)) := h.imp fun k e => by
      rw [← mul_one (_ ^ k), ← i, ← mul_assoc, ← (SemiconjBy.pow_right (a x) k).eq, e, mul_zero, zero_mul]
    exact Submonoid.subset_closure ⟨_, m, by rw [w144029 (a x) h m, mul_assoc, i, mul_one]⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one 1⟩, fun g g' _ i => by rw [mul_one, i]; exact one_mem _⟩
  | mul A B _ _ a b =>
    obtain ⟨A', a1, a2⟩ := a.2.1
    obtain ⟨B', w747348, w583709⟩ := b.2.1
    refine ⟨a.1.mul b.1, ⟨_, mul_mem w747348 a1, by rw [mul_assoc, ← mul_assoc B, w583709, one_mul, a2]⟩, fun g g' c i => ?_⟩
    have := mul_mem (a.2.2 g g' c i) (b.2.2 g g' c i)
    rwa [mul_assoc _ g', ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc, mul_assoc g] at this

variable {s : Finset ℤ} {O : Finset (w295602 n K)} {χ ψ : w295602 n K → ℤ}
variable (L s) in
def w779882 (t : w295602 n K) : Prop := aeval (ad L K t) (Lagrange.nodal s (Int.cast : ℤ → K)) = 0
variable (L O) in
def w654877 (χ : w295602 n K → ℤ) (x : w295602 n K) : Prop := ∀ t ∈ O, ad L K t *ᵥ x = (χ t : K) • x
variable (L s) in
def w249014 (φ : ℤ → K) (t : w295602 n K) : w427199 n K := aeval (ad L K t) (Lagrange.interpolate s Int.cast φ)
theorem w779882.v509008 (h : w779882 L s t) {i : ℤ} (e : ad L K t *ᵥ x = (i : K) • x) (x0 : x ≠ 0) : i ∈ s := by
  have := ev e (Lagrange.nodal s (Int.cast : ℤ → K))
  rw [h, zero_mulVec, Lagrange.eval_nodal] at this
  obtain ⟨j, m, z⟩ := Finset.prod_eq_zero_iff.1 ((smul_eq_zero.1 this.symm).resolve_right x0)
  rwa [Int.cast_injective (sub_eq_zero.1 z)]
theorem w779882.w249014 (h : w779882 L s t) {i : ℤ} (e : ad L K t *ᵥ x = (i : K) • x) (φ : ℤ → K) : w249014 L s φ t *ᵥ x = φ i • x := by
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [w338308.w249014, ev e, Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn (h.v509008 e x0)]
omit [CharZero K] in
theorem w654877.w059037 {y : w295602 n K} (h : w654877 L O χ x) (k : w654877 L O ψ y) : w654877 L O (χ + ψ) (ad L K x *ᵥ y) := fun t m => by
  rw [v511422, h t m, k t m, w758509, smul_mulVec, mulVec_smul, Pi.add_apply, Int.cast_add, add_smul]
theorem v814383 (i : ∀ t ∈ O, w779882 L s t) (c : ∀ t ∈ O, w654877 L O 0 t) (N : Submodule K (w295602 n K)) (h : ∀ χ x, w654877 L O χ x → x ∈ N)
    (x : w295602 n K) : x ∈ N := by
  classical
  induction O using Finset.induction generalizing x with
  | empty => exact h 0 x (by simp [w654877])
  | insert t O m ih =>
    have m768693 := @Finset.mem_insert_of_mem _ _ O
    have it := i t (Finset.mem_insert_self _ _)
    refine ih (fun t m => i t (m768693 m)) (fun t m u m' => c t (m768693 m) u (m768693 m')) (fun χ x w => ?_) x
    obtain rfl | ne := s.eq_empty_or_nonempty
    · rw [w779882, Lagrange.nodal_empty, map_one] at it
      rw [← one_mulVec x, it, zero_mulVec]
      exact zero_mem N
    rw [← one_mulVec x, ← map_one (aeval (R := K) (ad L K t)), ← Lagrange.sum_basis (Int.cast_injective (α := K)).injOn ne, map_sum,
      sum_mulVec]
    refine sum_mem fun j hj => h (Function.update χ t j) _ fun u m' => ?_
    obtain rfl | m' := Finset.mem_insert.1 m'
    · have : aeval (ad L K u) ((Polynomial.X - C (j : K)) * Lagrange.basis s Int.cast j) = 0 := by
        rw [Lagrange.basis, Finset.prod_congr rfl fun _ _ => Lagrange.basisDivisor.eq_1 _ _, Finset.prod_mul_distrib, mul_left_comm,
          Finset.mul_prod_erase s (fun i : ℤ => Polynomial.X - C (i : K)) hj, map_mul]
        exact mul_eq_zero_of_right _ it
      rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at this
      rw [Function.update_self, mulVec_mulVec, this, smul_mulVec]
    · have : ad L K u * ad L K t = ad L K t * ad L K u := by
        rw [← sub_eq_zero, ← w343292, c t (Finset.mem_insert_self _ _) u (m768693 m')]
        simp [w611040]
      rw [Function.update_of_ne (ne_of_mem_of_not_mem m' m), mulVec_mulVec, w537118 this, ← mulVec_mulVec, w u m', mulVec_smul]
theorem w231635 (i : ∀ t ∈ O, w779882 L s t) (c : ∀ t ∈ O, w654877 L O 0 t) (h : ∀ χ x, w654877 L O χ x → X *ᵥ x = Y *ᵥ x) : X = Y :=
  mulVec_injective (funext (v814383 i c (LinearMap.eqLocus X.mulVecLin Y.mulVecLin) h))
omit [CharZero K] in
theorem v227210 (S : Submonoid (w427199 n K)) (φ : w295602 n K → (w295602 n K → ℤ) → K) (T : Finset (w295602 n K))
    (h : ∀ t ∈ T, ∃ M ∈ S, ∀ χ x, w654877 L O χ x → M *ᵥ x = φ t χ • x) : ∃ M ∈ S, ∀ χ x, w654877 L O χ x → M *ᵥ x = (∏ t ∈ T, φ t χ) • x := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert t T m ih =>
    obtain ⟨M, a, b⟩ := ih fun t m => h t (Finset.mem_insert_of_mem m)
    obtain ⟨M', c, d⟩ := h t (Finset.mem_insert_self _ _)
    exact ⟨_, mul_mem a c, fun χ x w => by rw [← mulVec_mulVec, d χ x w, mulVec_smul, b χ x w, smul_smul, Finset.prod_insert m]⟩
theorem w654877.v509967 (i : ∀ t ∈ O, w779882 L s t) (c : ∀ t ∈ O, w654877 L O 0 t) (w : w654877 L O χ e) (m : t ∈ O) (z : χ t ≠ 0) :
    IsNilpotent (ad L K e) := ⟨2 * s.sup Int.natAbs + 1, w231635 i c fun ψ x v => by
  have : ∀ k : ℕ, w654877 L O (k • χ + ψ) (ad L K e ^ k *ᵥ x) := fun k => by
    induction k with
    | zero => simpa using v
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, succ_nsmul', add_assoc]; exact w.w059037 ih
  rw [zero_mulVec]
  by_contra n
  have a := Finset.le_sup (f := Int.natAbs) ((i t m).v509008 (this _ t m) n)
  have b := Finset.le_sup (f := Int.natAbs) ((i t m).v509008 (v t m) fun e => n (by rw [e, mulVec_zero]))
  generalize s.sup Int.natAbs = B at a b
  have := Nat.le_mul_of_pos_right (2 * B + 1) (Int.natAbs_pos.2 z)
  rw [← Int.natAbs_natCast (2 * B + 1), ← Int.natAbs_mul, Int.natAbs_natCast] at this
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at a
  omega⟩

theorem v419109 (u : (w825663 L K).det ≠ 0) (i : ∀ t ∈ O, w779882 L s t) (c : ∀ t ∈ O, w654877 L O 0 t) (w : w654877 L O χ e) (m : t ∈ O) (z : χ t ≠ 0) :
    ∃ r ∈ U L K, ∃ k, w654877 L O 0 k ∧ ad L K k *ᵥ e = (2 : K) • e ∧ ∀ t ∈ O, r *ᵥ t = t - (χ t : K) • k := by
  classical
  have w652317 := w.v509967 i c m z
  have pr : ∀ χ : w295602 n K → ℤ, ∃ M : w427199 n K, ∀ ψ x, w654877 L O ψ x → M *ᵥ x = if ∀ t ∈ O, ψ t = χ t then x else 0 := fun χ =>
    (v227210 (L := L) (O := O) ⊤ (fun t ψ => if ψ t = χ t then 1 else 0) O fun t m => ⟨_, trivial, fun ψ x v =>
      (i t m).w249014 (v t m) fun j => if j = χ t then 1 else 0⟩).imp fun M h ψ x v => by
        rw [h.2 ψ x v, Finset.prod_boole]
        split_ifs <;> simp
  let W : Submodule K (w295602 n K) := ⨅ t ∈ O, LinearMap.eqLocus (ad L K t).mulVecLin (((-χ) t : K) • LinearMap.id)
  have w487940 : ∀ x, x ∈ W ↔ w654877 L O (-χ) x := fun x => by simp only [W, Submodule.mem_iInf]; rfl
  obtain ⟨f, wf, hf⟩ : ∃ f, w654877 L O (-χ) f ∧ ad L K (ad L K e *ᵥ f) *ᵥ e = (2 : K) • e := by
    obtain ⟨y, hy⟩ := w933909 u w652317
    obtain ⟨P, hP⟩ := pr χ
    obtain ⟨Q, hQ⟩ := pr (-χ)
    have : ad L K e * ad L K e * Q = P * (ad L K e * ad L K e) := w231635 i c fun ψ x v => by
      simp only [← mulVec_mulVec]
      rw [hQ ψ x v, hP _ _ (w.w059037 (w.w059037 v)), apply_ite (ad L K e *ᵥ ad L K e *ᵥ ·), mulVec_zero, mulVec_zero]
      exact if_congr (forall₂_congr fun t _ => by simp only [Pi.add_apply, Pi.neg_apply]; omega) rfl rfl
    refine ⟨Q *ᵥ (-2 : K) • y, (w487940 _).1 (v814383 i c (W.comap Q.mulVecLin) (fun ψ x v => (w487940 _).2 fun t m => ?_) _), ?_⟩
    · rw [mulVecLin_apply, hQ ψ x v]
      split_ifs with q
      exacts [q t m ▸ v t m, by simp]
    · rw [w605519, mulVec_mulVec, mulVec_mulVec, this, mulVec_smul, ← mulVec_mulVec, hy, hP χ e w, if_pos fun _ _ => rfl, neg_smul,
        neg_neg]
  have w788783 : w654877 L O 0 (ad L K e *ᵥ f) := add_neg_cancel χ ▸ w.w059037 wf
  have s1 := eq_add_of_sub_eq' (w343292 (L := L) e f).symm
  generalize hk : ad L K e *ᵥ f = k at hf w788783 s1
  have s2 : ad L K e * ad L K k = ad L K k * ad L K e - (2 : K) • ad L K e := by rw [← w758509, ← hf, w343292, sub_sub_cancel]
  have st : ∀ x ∈ W ⊓ LinearMap.ker (ad L K e).mulVecLin, ((ad L K k).mulVecLin + (2 : K) • LinearMap.id : Module.End K _) x ∈
      W ⊓ LinearMap.ker (ad L K e).mulVecLin := fun x hx => add_mem ⟨(w487940 _).2 (zero_add (-χ) ▸ w788783.w059037 ((w487940 x).1 hx.1)),
    show ad L K e *ᵥ ad L K k *ᵥ x = 0 by
      rw [mulVec_mulVec, s2, sub_mulVec, smul_mulVec, ← mulVec_mulVec, show ad L K e *ᵥ x = 0 from hx.2]; simp⟩
      (Submodule.smul_mem _ _ hx)
  obtain ⟨⟨y, w223984, y2⟩, hy⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (LinearMap.restrict _ st)).2
    fun ⟨x, _, w838305⟩ e0 => Subtype.ext (by
      replace e0 : ad L K k *ᵥ x = -((2 : K) • x) := eq_neg_of_add_eq_zero_left (congrArg Subtype.val e0)
      have : ∀ j, ∃ y, ad L K e ^ j *ᵥ y = x := fun j => by
        induction j with
        | zero => exact ⟨x, by simp⟩
        | succ j ih =>
          obtain ⟨y, hy⟩ := ih
          have n1 : (j + 1 : K) ≠ 0 := by exact_mod_cast j.succ_ne_zero
          have w570428 : (j + 2 : K) ≠ 0 := by exact_mod_cast (j + 1).succ_ne_zero
          refine ⟨(-((j + 1) * (j + 2)) : K)⁻¹ • ad L K f *ᵥ y, ?_⟩
          rw [mulVec_smul, mulVec_mulVec, w176622 s1 s2, inv_smul_eq_iff₀ (neg_ne_zero.2 (mul_ne_zero n1 w570428)), pow_succ']
          simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, hy, e0, show ad L K e *ᵥ x = 0 from w838305, mulVec_zero]
          module
      obtain ⟨j, hj⟩ := w652317
      obtain ⟨y, rfl⟩ := this j
      exact (congrArg (· *ᵥ y) hj).trans (zero_mulVec y))) ⟨ad L K k *ᵥ f + (2 : K) • f,
    add_mem ((w487940 _).2 (zero_add (-χ) ▸ w788783.w059037 wf)) (Submodule.smul_mem _ _ ((w487940 _).2 wf)), show ad L K e *ᵥ _ = 0 by
      rw [mulVec_add, mulVec_mulVec, s2, sub_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_smul, hk, w567354]; simp⟩
  replace hy : ad L K k *ᵥ y + (2 : K) • y = _ := congrArg Subtype.val hy
  obtain ⟨g, w814908, g1, g2⟩ : ∃ g, w654877 L O (-χ) g ∧ ad L K g *ᵥ e = k ∧ ad L K g *ᵥ k = (2 : K) • g :=
    ⟨y - f, (w487940 _).1 (sub_mem w223984 ((w487940 _).2 wf)), by rw [w605519, mulVec_sub, hk, show ad L K e *ᵥ y = 0 from y2]; simp, by
      rw [w605519, mulVec_sub, eq_sub_of_add_eq hy]; module⟩
  have w043592 := w814908.v509967 i c m (neg_ne_zero.2 z)
  have e1 : ad L K e *ᵥ k = -((2 : K) • e) := by rw [w605519, hf]
  have w597002 : exp (ad L K e) ∈ U L K := Submonoid.subset_closure ⟨e, w652317, rfl⟩
  refine ⟨_, mul_mem w597002 (mul_mem (Submonoid.subset_closure ⟨g, w043592, rfl⟩) w597002), k, w788783, hf, fun t m => ?_⟩
  have t1 : ad L K e *ᵥ t = -((χ t : K) • e) := by rw [w605519, w t m]
  have t2 : ad L K g *ᵥ t = (χ t : K) • g := by rw [w605519, w814908 t m]; simp
  rw [← mulVec_mulVec, ← mulVec_mulVec, w973833 w652317 (x := t), w973833 w043592, w973833 w652317] <;>
    simp only [mulVec_add, mulVec_neg, mulVec_smul, t1, t2, g1, g2, e1, w567354, w605519 e g, mulVec_zero] <;> module

theorem bound (u : (w825663 L K).det ≠ 0) (i : ∀ t ∈ O, w779882 L s t) (c : ∀ t ∈ O, w654877 L O 0 t) (o : ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t) :
    O.card ≤ (n + 1) ^ n := by
  classical
  obtain ⟨b, w747348, w583709, w462446⟩ := exists_linearIndependent K {x | ∃ χ, w654877 L O χ x}
  have := w462446.setFinite.fintype
  choose χ hχ using fun x : b => w747348 x.2
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : b => (ad L K h).charpoly.roots.toFinset)
    (fun t x => (χ x t : K)) (fun t m => Fintype.mem_piFinset.2 fun x => ?_) fun t m t' m' e => ?_).trans ?_
  · obtain ⟨w, w247127, rfl⟩ := o t m
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := w282784 w247127
    rw [Multiset.mem_toFinset, mem_roots (charpoly_monic _).ne_zero, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨w' *ᵥ x, fun z => w462446.ne_zero x (by rw [← one_mulVec x.1, ← j, ← mulVec_mulVec, z, mulVec_zero]), ?_⟩
    have := a.v308409 j (w *ᵥ h)
    rw [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec] at this
    rw [sub_mulVec, mulVec_mulVec _ (ad L K h), ← this, ← mulVec_mulVec, hχ x _ m, mulVec_smul, scalar_apply, ← smul_one_eq_diagonal,
      smul_mulVec, one_mulVec, sub_self]
  · refine sub_eq_zero.1 (w737859 u (by
      rw [w550753, sub_eq_zero]
      refine w231635 i c fun ψ x v => Submodule.span_le (p := LinearMap.eqLocus (ad L K t).mulVecLin (ad L K t').mulVecLin).2
        (fun y hy => ?_) (w583709.ge (Submodule.subset_span ⟨ψ, v⟩))
      exact (hχ ⟨y, hy⟩ t m).trans ((congrArg (· • y) (congrFun e ⟨y, hy⟩)).trans (hχ ⟨y, hy⟩ t' m').symm)))
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
  exact (Nat.pow_le_pow_left ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp))) _).trans
    (Nat.pow_le_pow_right n.succ_pos (by simpa using w462446.fintype_card_le_finrank))

theorem w255345 : w753542 := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (w825663 L K).det ≠ 0 := by
    rw [show w825663 L K = (Rat.castHom K).mapMatrix (w825663 L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : w779882 L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [w779882, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → w779882 L s t := by
    rintro _ ⟨w, w247127, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := w282784 w247127
    rw [w779882, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← w537118 (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨w802905, w538570, w179563⟩, w382937⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (w295602 n K) | h ∈ O ∧ (∀ t ∈ O, w654877 L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [w654877, w567354], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (w179563 t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, w802905⟩) (bound u i w538570 w179563)
  have D : ∀ (j : ℤ) χ x, w654877 L O χ x → ∀ t ∈ O, w249014 L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).w249014 (v t m) _
  have w942729 : ∀ χ x, w654877 L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, w456038, w475049, r2⟩ := v419109 u i w538570 v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := w282784 r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, w538570 t m t' m', w456038 t' m']
        simp
      have := w382937 (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem w802905, by
        simp only [w654877, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at w538570 ⊢
        exact ⟨⟨w567354 _, c⟩, fun t' m' => ⟨by rw [w605519, c t' m', neg_zero], w538570 t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(w179563 t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, w179563⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), w611040, zero_mulVec] at w475049
    exact smul_ne_zero two_ne_zero x0 w475049.symm
  have aut : w954675 L (w249014 L s (fun i => z ^ (q * i)) h) := v814383 i w538570 (LinearMap.eqLocus (w250711 _ (w447472 L K)) (w566685 _ (w717005 _ (w447472 L K))))
    fun χ x v => w231635 i w538570 fun ψ y v' => by
      rw [w807026, w312133, w064361, ← w945512, ← w945512, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.w059037 v') h w802905, D _ _ _ v h w802905,
        D _ _ _ v' h w802905, w758509, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := v227210 (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, w247127, rfl⟩ := w179563 t m
    obtain ⟨a, ⟨w', w187560, j⟩, c⟩ := w282784 w247127
    refine ⟨_, mul_mem (c _ (w249014 L s (fun i => z ^ (-q * i)) h) aut (w231635 i w538570 fun χ x v => ?_)) w187560, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h w802905, mulVec_smul, D _ _ _ v h w802905, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * w249014 L s _ h = w249014 L s _ (w *ᵥ h) * w from w537118 (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h w802905, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = w249014 L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from w231635 i w538570 fun χ x v => ?_, hq]
  · exact hs.w249014 e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h w802905, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, w942729 χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]

end w581521.w380013.w338308
