import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w473444
open IsNilpotent hiding pow_succ
section
variable {A : Type} [Ring A] [Module ℚ A]
theorem w422105 {x : A} (h : IsNilpotent x) : ∃ c, exp x = 1 + x + x * x * c ∧ ∀ y, Commute y x → Commute y c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨∑ i ∈ Finset.range k, (((i + 1 + 1).factorial : ℕ) : ℚ)⁻¹ • x ^ i, ?_,
    fun y e => Commute.sum_right _ _ _ fun i _ => (e.pow_right i).smul_right _⟩
  rw [exp_eq_sum (k := k + 1 + 1) (by rw [pow_succ, pow_succ, hk, zero_mul, zero_mul]), Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.mul_sum]
  simp only [pow_succ', mul_assoc, mul_smul_comm, pow_zero, mul_one, zero_add, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul]
  abel
theorem w449977 {x y : A} (k : Commute y x) : Commute y (exp x) := Commute.sum_right _ _ _ fun i _ => (k.pow_right i).smul_right _
theorem w410350 (k : ℕ) : ∀ x : A, x ^ (k + 1) = 0 → ∃ N, IsNilpotent N ∧ exp N = 1 + x ∧ ∀ y, Commute y x → Commute y N := by
  induction k with
  | zero => exact fun x h => ⟨0, .zero, by rw [exp_zero, ← pow_one x, h, add_zero], fun y _ => .zero_right y⟩
  | succ k ih =>
    intro x h
    have w733626 : IsNilpotent x := ⟨_, h⟩
    obtain ⟨c, e, hc⟩ := w422105 w733626.neg
    have d : ∀ y, Commute y x → Commute y (c - 1 + x * c) := fun y f =>
      ((hc y f.neg_right).sub_right (.one_right y)).add_right (f.mul_right (hc y f.neg_right))
    obtain ⟨N, n1, w570428, w074350⟩ := ih (x * x * (c - 1 + x * c)) (by
      rw [((d x rfl).mul_left (d x rfl)).mul_pow, ← pow_two, ← pow_mul, pow_eq_zero_of_le (by omega) h, zero_mul])
    have w809400 : ∀ y, Commute y x → Commute y N := fun y f => w074350 y ((f.mul_right f).mul_right (d y f))
    refine ⟨N + x, (w809400 x rfl).symm.isNilpotent_add n1 w733626, ?_, fun y f => (w809400 y f).add_right f⟩
    rw [exp_add_of_commute (w809400 x rfl).symm n1 w733626, w570428, show 1 + x * x * (c - 1 + x * c) = (1 + x) * exp (-x) by rw [e]; noncomm_ring,
      mul_assoc, exp_neg_mul_exp_self w733626, mul_one]
end
variable {K : Type} [Field K]
section
variable {V : Type} [AddCommGroup V] [Module K V]
theorem w085988 {T : Module.End K V} (h : T.IsSemisimple) (M : V →ₗ[K] V) (c : ∀ v, M v = 0 → M (T v) = 0) :
    ∃ q : Submodule K V, (∀ v ∈ q, T v ∈ q) ∧ (∀ v ∈ q, M v = 0 → v = 0) ∧ ∀ v, ∃ w ∈ q, M w = M v := by
  obtain ⟨q, a, b⟩ := Module.End.isSemisimple_iff.1 h (LinearMap.ker M) ((Module.End.mem_invtSubmodule _).2 fun v w573381 => c v w573381)
  refine ⟨q, fun v w573381 => (Module.End.mem_invtSubmodule _).1 a w573381, fun v p r => Submodule.disjoint_def.1 b.disjoint v r p, fun v => ?_⟩
  obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1 (show v ∈ LinearMap.ker M ⊔ q by rw [b.sup_eq_top]; trivial)
  exact ⟨w, hw, by rw [map_add, LinearMap.mem_ker.1 hk, zero_add]⟩
theorem w707046 {D M : Module.End K V} (h : D.IsSemisimple) (n : IsNilpotent M) (c : Commute D M) {β : V} (e : D β = M β) : D β = 0 := by
  have p : ∀ k, (D ^ k) β = (M ^ k) β := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Module.End.mul_apply, e, ← Module.End.mul_apply, (c.pow_left k).eq, Module.End.mul_apply, ih, pow_succ',
        Module.End.mul_apply]
  obtain ⟨q, w087246, w105579, w358612⟩ := w085988 h D fun v z => by rw [z, map_zero]
  have r : ∀ k, ∀ w ∈ q, (D ^ k) w = 0 → w = 0 := fun k => by
    induction k with
    | zero => exact fun _ _ z => z
    | succ k ih => exact fun w a z => w105579 w a (ih _ (w087246 w a) (by rwa [pow_succ, Module.End.mul_apply] at z))
  obtain ⟨w, a, b⟩ := w358612 β
  obtain ⟨k, hk⟩ := n
  rw [← b]
  exact r k _ (w087246 w a) (by rw [b, ← Module.End.mul_apply, ← pow_succ, p, pow_succ, hk, zero_mul]; rfl)
variable {A : Type} [Ring A] [Algebra K A] {Φ : A →ₗ[K] Module.End K V}
variable (Φ) in
structure w119405 : Prop where
  one : Φ 1 = 1
  mul : ∀ {a b}, Commute a b → Φ (a * b) = Φ a * Φ b
theorem w119405.pow (h : w119405 Φ) (a) (k : ℕ) : Φ (a ^ k) = Φ a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ k ih => rw [pow_succ, pow_succ, h.mul ((Commute.refl a).pow_left k), ih]
theorem w119405.v473848 (h : w119405 Φ) {a b} (c : Commute a b) : Commute (Φ a) (Φ b) := (h.mul c).symm.trans (c.eq ▸ h.mul c.symm)
theorem w119405.v509967 (h : w119405 Φ) {a} (n : IsNilpotent a) : IsNilpotent (Φ a) := n.imp fun k e => by rw [← h.pow, e, map_zero]
theorem w119405.w833695 (h : w119405 Φ) {a} {p : Polynomial K} (s : Squarefree p) (e : Polynomial.aeval a p = 0) : (Φ a).IsSemisimple :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero s (by
    rw [Polynomial.aeval_eq_sum_range] at e ⊢
    simpa only [map_sum, map_smul, h.pow, map_zero] using congrArg Φ e)
variable [Module ℚ A] [Module ℚ (Module.End K V)]
theorem w119405.exp (h : w119405 Φ) {a} (n : IsNilpotent a) : Φ (exp a) = exp (Φ a) := by
  obtain ⟨k, e⟩ := n
  rw [exp_eq_sum e, exp_eq_sum (k := k) (by rw [← h.pow, e, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, h.pow]
theorem v975481 [FiniteDimensional K V] [PerfectField K] {L P R : A →ₗ[K] Module.End K V} (hL : w119405 L) (hP : w119405 P) (hR : w119405 R)
    (lp : ∀ a b, Commute (L a) (P b)) (w797567 : ∀ a b, Commute (L a) (R b)) (pr : ∀ a b, Commute (P a) (R b)) {s s' N : A} (i : s' * s = 1)
    (i' : s * s' = 1) (c : Commute s N) (n : IsNilpotent N) {p : Polynomial K} (sq : Squarefree p) (e : Polynomial.aeval s p = 0) {β : V}
    (h : L (s * IsNilpotent.exp N) β = (P (s * IsNilpotent.exp N) * R (s * IsNilpotent.exp N)) β) :
    L s β = (P s * R s) β ∧ L N β = (P N + R N) β := by
  have n1 := (pr N N).isNilpotent_add (hP.v509967 n) (hR.v509967 n)
  have c1 := (lp N N).add_right (w797567 N N)
  have w570428 := c1.isNilpotent_sub (hL.v509967 n) n1
  have c2 : Commute (L N - (P N + R N)) (P N + R N) := c1.sub_left rfl
  have w223984 : Commute (L s) (P N + R N) := (lp s N).add_right (w797567 s N)
  have y2 : Commute (P s * R s) (P N + R N) := ((hP.v473848 c).add_right (pr s N)).mul_left ((pr N s).symm.add_right (hR.v473848 c))
  have x1 : Commute (L s) (L N - (P N + R N)) := (hL.v473848 c).sub_right w223984
  have w838305 : Commute (P s * R s) (L N - (P N + R N)) := ((lp N s).mul_right (w797567 N s)).symm.sub_right y2
  have w915672 := (lp s s).mul_right (w797567 s s)
  rw [hL.mul (w449977 c), hP.mul (w449977 c), hR.mul (w449977 c), (pr _ s).mul_mul_mul_comm, hL.exp n, hP.exp n, hR.exp n,
    ← exp_add_of_commute (pr N N) (hP.v509967 n) (hR.v509967 n), ← add_sub_cancel (P N + R N) (L N),
    exp_add_of_commute c2.symm n1 w570428, ← mul_assoc, (w449977 w223984).eq, (w449977 y2).eq, mul_assoc, Module.End.mul_apply,
    Module.End.mul_apply (IsNilpotent.exp _)] at h
  have h := ((Module.End.isUnit_iff _).1 (isUnit_exp n1)).1 h
  rw [← sub_eq_zero (a := L N β), ← LinearMap.sub_apply]
  generalize L N - (P N + R N) = X at *
  have w905775 := (w449977 x1).sub_right (.one_right _)
  have e1 : (P s * R s - L s) β = (L s * (IsNilpotent.exp X - 1)) β := by
    rw [mul_sub, mul_one, LinearMap.sub_apply, LinearMap.sub_apply, h]
  have e2 := w707046 (.sub_of_commute w915672.symm (.mul_of_commute (pr s s) (hP.w833695 sq e) (hR.w833695 sq e)) (hL.w833695 sq e))
    ((isNilpotent_exp_sub_one w570428).imp fun k z => by rw [w905775.mul_pow, z, mul_zero])
    ((w915672.symm.sub_left rfl).mul_right (((w449977 w838305).sub_right (.one_right _)).sub_left w905775)) e1
  refine ⟨(sub_eq_zero.1 e2).symm, ?_⟩
  obtain ⟨d, d1, d2⟩ := w422105 w570428
  have w694113 := congrArg (L s') (e1.symm.trans e2)
  rw [← Module.End.mul_apply, ← mul_assoc, ← hL.mul (i.trans i'.symm), i, hL.one, one_mul, map_zero, d1,
    show 1 + X + X * X * d - 1 = (1 + X * d) * X by rw [add_mul, mul_assoc X d, ← (d2 X rfl).eq]; noncomm_ring, Module.End.mul_apply] at w694113
  exact ((Module.End.isUnit_iff _).1 (IsNilpotent.isUnit_one_add (w570428.imp fun k z => by rw [(d2 X rfl).mul_pow, z, zero_mul]))).1
    (w694113.trans (map_zero _).symm)
end
variable {A : Type} [Ring A] [Algebra K A] {E X Y : A}
theorem w543863 [CharZero K] (n : IsNilpotent E) (h : E * X = X * E + Y) (c : Commute E Y) : IsNilpotent Y := by
  obtain ⟨δ, d, k, hk⟩ : ∃ δ : Module.End K A, (∀ M, δ M = E * M - M * E) ∧ IsNilpotent δ := ⟨_, fun _ => rfl,
    (LinearMap.commute_mulLeft_right E E).isNilpotent_sub ((LinearMap.isNilpotent_mulLeft_iff K E).2 n)
      ((LinearMap.isNilpotent_mulRight_iff K E).2 n)⟩
  have d1 : ∀ M, δ (M * X) = δ M * X + M * Y := fun M => by rw [d, d, sub_mul, mul_assoc M E, h]; noncomm_ring
  have d2 : ∀ M, δ (M * Y) = δ M * Y := fun M => by rw [d, d, sub_mul, mul_assoc M E, c.eq]; noncomm_ring
  have f1 : ∀ (k : ℕ) M, (δ ^ (k + 1)) (M * X) = (δ ^ (k + 1)) M * X + (k + 1 : K) • ((δ ^ k) M * Y) := fun k M => by
    induction k with
    | zero => simp [d1]
    | succ k ih =>
      rw [pow_succ' δ (k + 1), Module.End.mul_apply, ih, map_add, map_smul, d1, d2, Module.End.mul_apply, pow_succ' δ k, Module.End.mul_apply]
      push_cast; module
  have f2 : ∀ k : ℕ, (δ ^ k) (X ^ k) = (k.factorial : K) • Y ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ X, f1, pow_succ' δ, Module.End.mul_apply, ih, map_smul, d, (c.pow_right k).eq, sub_self, smul_zero, zero_mul, zero_add,
        smul_mul_assoc, smul_smul, ← pow_succ, Nat.factorial_succ]
      push_cast; rfl
  have := f2 k
  rw [hk] at this
  exact ⟨k, (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 k.factorial_ne_zero)⟩
variable (K) in
theorem w972923 [CharZero K] (n : IsNilpotent E) (h : E * X = X * E + Y) (c : Commute E Y) : IsNilpotent (X * E) := by
  obtain ⟨m, hm⟩ := w543863 (K := K) n h c
  have g1 : ∀ p : ℕ, E ^ p * (X * E) = (X * E + (p : K) • Y) * E ^ p := fun p => by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [mul_add, ← mul_assoc, h, mul_smul_comm, c.eq, add_mul, add_mul, smul_mul_assoc]
      push_cast; module
  have g2 : ∀ p j : ℕ, ∃ a, E ^ p * (X * E) ^ j = a * E ^ (p + 1) + ((p : K) • Y) ^ j * E ^ p := fun p j => by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨a, e⟩ := ih
      refine ⟨a * (X * E + ((p + 1 : ℕ) : K) • Y) + ((p : K) • Y) ^ j * X, ?_⟩
      rw [pow_succ (X * E), ← mul_assoc, e, add_mul, mul_assoc a, mul_assoc _ (E ^ p), g1, g1, pow_succ (_ • Y), pow_succ' E p]
      noncomm_ring
  have w731638 : ∀ p : ℕ, ∃ a, ((X * E) ^ m) ^ p = a * E ^ p := fun p => by
    induction p with
    | zero => exact ⟨1, by simp⟩
    | succ p ih =>
      obtain ⟨a, e⟩ := ih
      obtain ⟨b, f⟩ := g2 p m
      exact ⟨a * b, by rw [pow_succ, e, mul_assoc, f, smul_pow, hm, smul_zero, zero_mul, add_zero, mul_assoc]⟩
  obtain ⟨k, hk⟩ := n
  obtain ⟨a, e⟩ := w731638 k
  exact ⟨m * k, by rw [pow_mul, e, hk, mul_zero]⟩
theorem w176622 (h : E * X = X * E + Y) (c : E * Y = Y * E - (2 : K) • E) (i : ℕ) :
    E ^ (i + 1) * X = X * E ^ (i + 1) + (i + 1 : K) • (Y * E ^ i) - ((i + 1) * i : K) • E ^ i := by
  induction i with
  | zero => simp [h]
  | succ i ih =>
    rw [pow_succ' E (i + 1), mul_assoc, ih, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc E X, ← mul_assoc E Y, h, c, add_mul,
      sub_mul, smul_mul_assoc, mul_assoc, mul_assoc, ← pow_succ' E i]
    push_cast; module

end w581521.w476069.w473444
