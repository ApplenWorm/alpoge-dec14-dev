import P.M76011

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w367924
open Matrix Polynomial Module LieAlgebra LieModule LieSubalgebra

variable {ι R k K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Field K] {c : ι → Matrix ι ι ℤ}
variable {P P' A B g δ : Matrix ι ι k} {d : ι → k} {v : ι → k}
theorem w232229 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra k 𝔤] [Module.Finite k 𝔤] [Infinite k] (U : LieSubalgebra k 𝔤) {x} (hx : x ∈ U)
    (m : ∀ y ∈ U, finrank k (engel k x) ≤ finrank k (engel k y)) (u) (a : u ∈ U) (b : u ∈ engel k x) : engel k x ≤ engel k u :=
  engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.infinite_iff.1 inferInstance)) (U ⊓ engel k x)
    ⟨_, x, ⟨hx, self_mem_engel k x⟩, rfl⟩ inf_le_right (by
      rintro ⟨_, y, p, rfl⟩ q
      exact (Submodule.eq_of_le_of_finrank_le (S₁ := (engel k y).toSubmodule) (S₂ := (engel k x).toSubmodule) q (m y p.1)).ge)
    ⟨_, u, ⟨a, b⟩, rfl⟩
open Classical in
theorem w256329 (e : P * P' = 1) (h : A * P = P * diagonal d) : A.charpoly.natTrailingDegree = (Finset.univ.filter fun i => d i = 0).card := by
  rw [← mul_one A, ← e, ← mul_assoc, charpoly_mul_comm, ← mul_assoc, w358394 e h, charpoly_diagonal, ← rootMultiplicity_eq_natTrailingDegree',
    ← count_roots, Finset.prod, show (Finset.univ.1.map fun i => X - C (d i)) = (Finset.univ.1.map d).map fun a => X - C a from
      (Multiset.map_map (fun a => X - C a) d _).symm, roots_multiset_prod_X_sub_C, Multiset.count_map]
  simp only [eq_comm (a := (0 : k))]; rfl
theorem w575435 (φ : K →+* k) (A : Matrix ι ι K) : (A.map φ).charpoly.natTrailingDegree = A.charpoly.natTrailingDegree := by
  rw [charpoly_map, natTrailingDegree, trailingDegree, support_map_of_injective _ φ.injective]; rfl
theorem v434556 [Algebra K k] [CharZero K] (B : Matrix ι ι K) (z : B.map (algebraMap K k) *ᵥ v = 0) : ∃ y, B *ᵥ y = 0 ∧
    (w196419 c K y).charpoly.natTrailingDegree ≤ (w196419 c k v).charpoly.natTrailingDegree := by
  obtain ⟨f, hf⟩ := (LinearMap.ker B.mulVecLin).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨π, p1⟩ : ∃ π : Matrix ι ι K, ∀ x, π *ᵥ x = (f x).1 := ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ f), fun x => by simp⟩
  have p2 := w910061 (B := π - 1) (fun x a => w423749.2 ((p1 x).trans (congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, a⟩)))) v z
  rw [w414368, w423749] at p2
  let q := (w196419 c _ ((π.map (algebraMap K k)).map MvPolynomial.C *ᵥ MvPolynomial.X : ι → MvPolynomial ι k)).charpoly.coeff
    (w196419 c k v).charpoly.natTrailingDegree
  have ev : ∀ x, MvPolynomial.eval x q = (w196419 c k (π.map (algebraMap K k) *ᵥ x)).charpoly.coeff (w196419 c k v).charpoly.natTrailingDegree :=
    fun x => by
      rw [← coeff_map, ← charpoly_map, w600122, w026011]
      congr 4
      ext
      simp [mulVec, dotProduct]
  by_contra! n
  have : q = 0 := MvPolynomial.funext_set (fun _ => Set.range (algebraMap K k))
    (fun _ => Set.infinite_range_of_injective (algebraMap K k).injective) fun x a => by
      choose t ht using fun i => a i trivial
      obtain rfl : algebraMap K k ∘ t = x := funext ht
      rw [ev, ← w026011, ← w600122, map_zero]
      exact coeff_eq_zero_of_lt_natTrailingDegree ((n _ (p1 t ▸ (f t).2)).trans_eq (w575435 _ _).symm)
  have := (ev v).symm.trans ((congrArg _ this).trans (map_zero _))
  rw [p2] at this
  exact coeff_natTrailingDegree_ne_zero.2 (charpoly_monic _).ne_zero this
theorem w392675 {κ : Type} (M : Submonoid (Matrix ι ι k)) (m : B ∈ M) (h : B * P = P * diagonal d) (j : κ → Matrix ι ι k) (e : κ → ι → k)
    (s : Finset κ) (hj : ∀ a ∈ s, j a ∈ M ∧ j a * P = P * diagonal (e a) ∧ ∀ i (m : ℕ), 0 < m → e a i ^ m = 1 → e a i = 1) :
    ∃ g ∈ M, ∃ γ, g * P = P * diagonal γ ∧ ∀ i, γ i = 1 → d i = 1 ∧ ∀ a ∈ s, e a i = 1 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨B, m, d, h, fun i p => ⟨p, by simp⟩⟩
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at hj
    obtain ⟨g, g1, γ, g2, w731638⟩ := ih hj.2
    obtain ⟨w630743, w367541, w030712⟩ := hj.1
    have w : ∀ i x y, x < y → γ i * e a i ^ x = 1 → γ i * e a i ^ y = 1 → e a i = 1 := fun i x y p q r => w030712 i (y - x) (by omega) (by
      rw [← r, ← one_mul (_ ^ (y - x)), ← q, mul_assoc, ← pow_add, Nat.add_sub_cancel' p.le])
    obtain ⟨m, hm⟩ := (Set.finite_iUnion fun i => Set.Subsingleton.finite (s := {m : ℕ | e a i ≠ 1 ∧ γ i * e a i ^ m = 1})
      fun x p y q => le_antisymm (not_lt.1 fun r => p.1 (w i _ _ r q.2 p.2)) (not_lt.1 fun r => p.1 (w i _ _ r p.2 q.2))).exists_notMem
    refine ⟨g * j a ^ m, mul_mem g1 (pow_mem w630743 m), γ * e a ^ m, by
      rw [mul_assoc, w693102 w367541, ← mul_assoc, g2, mul_assoc, diagonal_mul_diagonal]; rfl, fun i p => ?_⟩
    have q : e a i = 1 := by_contra fun q => hm (Set.mem_iUnion.2 ⟨i, q, p⟩)
    have := w731638 i (by simpa [q] using p)
    exact ⟨this.1, (Finset.forall_mem_cons ..).2 ⟨q, this.2⟩⟩
theorem w132694 (e : P * P' = 1) (h : g * P = P * diagonal d) {s s' t u : Matrix ι ι k} (i : s' * s = 1) (r : s * g = t * u * s)
    (cm : t * u = u * t) (n : IsNilpotent (u - 1)) (z : t *ᵥ v = v) : g *ᵥ s' *ᵥ v = s' *ᵥ v := by
  have : ∀ m : ℕ, t *ᵥ (u - 1) ^ m *ᵥ v = (u - 1) ^ m *ᵥ v ∧ (g - 1) ^ m *ᵥ s' *ᵥ v = s' *ᵥ (u - 1) ^ m *ᵥ v := fun m => by
    induction m with
    | zero => simpa using z
    | succ m ih =>
      simp only [pow_succ', ← mulVec_mulVec, ih.2]
      generalize (u - 1) ^ m *ᵥ v = w at ih
      have q : t *ᵥ u *ᵥ w = u *ᵥ w := by rw [mulVec_mulVec, cm, ← mulVec_mulVec, ih.1]
      simp only [sub_mulVec, mulVec_sub, one_mulVec, q, ih.1, true_and, sub_left_inj]
      rw [← q, ← one_mul g, ← i, mul_assoc, r]
      simp only [mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 i, mul_one]
  obtain ⟨m, hm⟩ := n
  exact w423749.1 (w613958 e (w693102 (w594311 h) m) (w594311 h) (fun i => eq_zero_of_pow_eq_zero) (by rw [(this m).2, hm]; simp))
section
variable {ν : AbsoluteValue k ℝ} (w173738 : IsNonarchimedean ν)
include w173738
def v142819 {t : ℝ} (h : 0 ≤ t) : AddSubgroup k where
  carrier := {x | ν x ≤ t}
  add_mem' := fun a b => (w173738 _ _).trans (max_le a b)
  zero_mem' := ν.map_zero.trans_le h
  neg_mem' := fun a => (ν.map_neg _).trans_le a
theorem w605760 (e : P * P' = 1) (h : A * P = P * diagonal d) {t : ℝ} (b : ∀ i j, ν (A i j) ≤ t) (i) : ν (d i) ≤ t := by
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a => ν (P a i)) ⟨i, Finset.mem_univ i⟩
  have t0 := (ν.nonneg _).trans (b i i)
  have p : 0 < ν (P a i) := ν.pos fun z => w591700 e i (funext fun j => ν.nonpos_iff.1 (by simpa [z] using m j (Finset.mem_univ j)))
  have : (A * P) a i ∈ v142819 w173738 (mul_nonneg t0 p.le) := sum_mem fun j _ =>
    (ν.map_mul _ _).trans_le (mul_le_mul (b a j) (m j (Finset.mem_univ j)) (ν.nonneg _) t0)
  rw [h, mul_diagonal, mul_comm (P a i)] at this
  exact le_of_mul_le_mul_right ((ν.map_mul _ _).ge.trans this) p
theorem w454651 {p N : ℕ} (hp : p.Prime) (w951349 : ν p = (p : ℝ)⁻¹) (l : N + 1 < p) {x : k} (b : ν ((x - 1) ^ N) ≤ (p : ℝ)⁻¹) {m : ℕ}
    (m0 : 0 < m) (e : x ^ m = 1) : x = 1 := by_contra fun n => by
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  rw [ν.map_pow] at b
  have w575353 : 0 < ν (x - 1) := ν.pos (sub_ne_zero.2 n)
  have r1 : ν (x - 1) < 1 := not_le.1 fun q => (b.trans_lt p1).not_ge (one_le_pow₀ q)
  have x1 : x ∈ v142819 w173738 zero_le_one := sub_add_cancel x 1 ▸ add_mem r1.le ν.map_one.le
  have w857491 : ∀ a : ℕ, ν (1 - x ^ a) ≤ ν (x - 1) := fun a => by
    rw [ν.map_sub, ← geom_sum_mul, ν.map_mul]
    exact mul_le_of_le_one_left w575353.le (sum_mem (S := v142819 w173738 zero_le_one) fun j _ => (ν.map_pow _ _).trans_le (pow_le_one₀ (ν.nonneg _) x1))
  have o := (isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, e⟩).orderOf_pos
  obtain ⟨q, hq, a, ha⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.2 n)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  have := ((IsPrimitiveRoot.orderOf x).pow o (ha.trans (mul_comm _ _))).prod_one_sub_pow_eq_order
  have w : ν ((q + 1 : ℕ) : k) ≤ ν (x - 1) ^ q := by
    rw [Nat.cast_succ, ← this, map_prod]
    exact (Finset.prod_le_prod₀ (g := fun _ => ν (x - 1)) (fun _ _ => ν.nonneg _) fun j _ => by rw [← pow_mul]; exact w857491 _).trans_eq (by simp)
  rcases eq_or_ne (q + 1) p with rfl | c
  · exact (w951349.ge.trans w).not_gt ((pow_lt_pow_right_of_lt_one₀ w575353 r1 (by omega)).trans_le b)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hp).2 c)
  have : u • ((q + 1 : ℕ) : k) + v • (p : k) ∈ v142819 w173738 (le_max_of_le_left (ν.nonneg p) : 0 ≤ max _ (ν (x - 1) ^ q)) :=
    add_mem (zsmul_mem (le_max_of_le_right w) u) (zsmul_mem (le_max_left (ν (p : k)) _) v)
  rw [show u • ((q + 1 : ℕ) : k) + v • (p : k) = 1 by simpa [mul_add] using congrArg (Int.cast : ℤ → k) huv] at this
  exact (ν.map_one.ge.trans this).not_gt (max_lt (w951349 ▸ p1) (pow_lt_one₀ w575353.le r1 (by have := hq.two_le; omega)))
end
theorem w670450.v675756 (h : w670450 c) [CharZero k] [IsAlgClosed k] {y : ι → k}
    (m : ∀ x, w496833 (w196419 c k x) → (w196419 c k y).charpoly.natTrailingDegree ≤ (w196419 c k x).charpoly.natTrailingDegree) : w496833 (w196419 c k y) := by
  have r : ∀ x : w776725 h k, finrank k (engel k x) = (w196419 c k x).charpoly.natTrailingDegree := fun x =>
    (finrank_engel k x).trans (congrArg _ (charpoly_toLin' (w196419 c k x)))
  have s : ∀ x : w776725 h k, (∀ y : w776725 h k, finrank k (engel k x) ≤ finrank k (engel k y)) → w496833 (w196419 c k x) := fun x p =>
    have : (engel k x).IsCartanSubalgebra := ⟨isNilpotent_of_forall_le_engel _ fun u => w232229 ⊤ trivial (fun y _ => p y) u trivial,
      normalizer_engel k x⟩
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (self_mem_engel k x)
  have p := fun y => Function.argmin_le (fun x : w776725 h k => finrank k (engel k x)) y
  exact s y fun z => (r y).trans_le ((m _ (s _ p)).trans ((r _).ge.trans (p z)))

end w581521.w367924
