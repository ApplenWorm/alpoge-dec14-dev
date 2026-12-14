import P.M80093

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (v080436 Eqv w277309 w962158)
variable {p n : ℕ}
abbrev w661628 (p : ℕ) := {q : Nat.Primes // q.1 ≠ p}
def w626589 (p : ℕ) : ℚ →+* w119390 p := Pi.ringHom fun _ => Rat.castHom _
theorem w237476 (α : w427199 n ℚ) : w342685 p α = (w626589 p).mapMatrix α := rfl
theorem w439922 (α β : w427199 n ℚ) : w342685 p (α * β) = w342685 p α * w342685 p β := map_mul (w626589 p).mapMatrix α β
theorem w410623 : w342685 p (1 : w427199 n ℚ) = 1 := map_one (w626589 p).mapMatrix
theorem w904070 (α : w427199 n ℚ) (k : ℕ) : w342685 p (α ^ k) = w342685 p α ^ k := map_pow (w626589 p).mapMatrix α k
theorem w391579 (α β : w427199 n ℚ) : w342685 p (α - β) = w342685 p α - w342685 p β := map_sub (w626589 p).mapMatrix α β
theorem w847931 (α : w427199 n ℚ) (x : w295602 n ℚ) : w342685 p α *ᵥ w929975 p x = w929975 p (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (w626589 p) α x i).symm
theorem w268028 (p : ℕ) : Nonempty (w661628 p) := by
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨⟨⟨q, hq⟩, fun e => by simp only at e; omega⟩⟩
theorem w979823 : Function.Injective (w626589 p) := fun _ _ h => (w268028 p).elim fun q => Rat.cast_injective (congrFun h q)
theorem w897329 : Function.Injective (w342685 p : w427199 n ℚ → _) := Matrix.map_injective w979823
theorem w651213 : Function.Injective (w929975 p : w295602 n ℚ → _) := fun _ _ h => funext fun i => w979823 (congrFun h i)
theorem w418333 (A B : w427199 n ℤ) : w277309 (A * B) = w277309 A * w277309 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w324053 (A : w427199 n ℤ) (k : ℕ) : w277309 (A ^ k) = w277309 A ^ k := map_pow (Int.castRingHom ℚ).mapMatrix A k
def w153377 (q : w661628 p) (r : ℝ) (a : w427199 n (w119390 p)) : Prop := ∀ i j, ‖a i j q‖ ≤ r
variable {q : w661628 p} {r s : ℝ} {a b a' b' : w427199 n (w119390 p)} {M : ℕ}
theorem w153377.mul (h : w153377 q r a) (h' : w153377 q s b) (hr : 0 ≤ r) (hs : 0 ≤ s) : w153377 q (r * s) (a * b) := fun i j => by
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem w153377.add (h : w153377 q r a) (h' : w153377 q r b) : w153377 q r (a + b) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem w153377.v480196 (h : w153377 q r a) : w153377 q r (-a) := fun i j => (norm_neg _).trans_le (h i j)
theorem w153377.mono (h : w153377 q r a) (e : r ≤ s) : w153377 q s a := fun i j => (h i j).trans e
theorem w153377.symm (h : w153377 q r (a - b)) : w153377 q r (b - a) := neg_sub a b ▸ h.v480196
theorem w153377.trans (h : w153377 q r (a - b)) (h' : w153377 q r (b - b')) : w153377 q r (a - b') := sub_add_sub_cancel a b b' ▸ h.add h'
theorem w688415 (A : w427199 n ℤ) : w153377 q 1 (w342685 p (w277309 A)) := fun i j =>
  (congrArg norm (Rat.cast_intCast (A i j))).trans_le (IsUltrametricDist.norm_intCast_le_one _ _)
theorem w701782 : w153377 q 1 (1 : w427199 n (w119390 p)) := by
  have := w688415 (q := q) (1 : w427199 n ℤ)
  rwa [w277309, Matrix.map_one _ Int.cast_zero Int.cast_one, w410623] at this
theorem w153377.w078504 (h : w153377 q 1 a) (h' : w153377 q 1 b) : w153377 q 1 (a * b) := one_mul (1 : ℝ) ▸ h.mul h' one_pos.le one_pos.le
theorem w153377.pow (h : w153377 q 1 a) (k : ℕ) : w153377 q 1 (a ^ k) := by
  induction k with
  | zero => exact pow_zero a ▸ w701782
  | succ k ih => exact pow_succ a k ▸ ih.w078504 h
theorem w153377.w040872 (h : w153377 q r (a - a')) (h' : w153377 q r (b - b')) (hr : 0 ≤ r) (ha : w153377 q 1 a) (hb : w153377 q 1 b') :
    w153377 q r (a * b - a' * b') := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by noncomm_ring]
  exact (one_mul r ▸ ha.mul h' one_pos.le hr).add (mul_one r ▸ h.mul hb hr one_pos.le)
theorem w238908 (hr : 0 ≤ r) : w153377 q r (a - a) := fun i j => by simpa using hr
theorem w153377.v100079 (h : w153377 q r (a - a')) (hr : 0 ≤ r) (ha : w153377 q 1 a) (ha' : w153377 q 1 a') (k : ℕ) : w153377 q r (a ^ k - a' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact w238908 hr
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.w040872 h hr (ha.pow k) ha'
theorem w206640 : w929197 M a b ↔ ∀ q : w661628 p, w153377 q ‖(M : ℚ_[q.1.1])‖ (a - b) := ⟨fun h q i j => h i j q, fun h i j q => h q i j⟩
theorem w968726 (q : w661628 p) (M : ℕ) : ‖(M : ℚ_[q.1.1])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ M
theorem w631263 (q : w661628 p) {M' : ℕ} (h : M ∣ M') : ‖(M' : ℚ_[q.1.1])‖ ≤ ‖(M : ℚ_[q.1.1])‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (w968726 q k)
theorem w153377.w471698 (h : w153377 q r (a - b)) (hr : r ≤ 1) (hb : w153377 q 1 b) : w153377 q 1 a := sub_add_cancel a b ▸ (h.mono hr).add hb
theorem w977758.int {u : ℕ → w427199 n ℤ} (h : w977758 u a) : w153377 q 1 a :=
  (w206640.1 (h 1 one_pos (Nat.coprime_one_left p)) q).symm.w471698 (w968726 q 1) (w688415 _)
theorem w454609 {x : ℚ} (h : ‖(x : ℚ_[q.1.1])‖ ≤ 1) : ¬ q.1.1 ∣ x.den := fun e => by
  have h1 : ‖((x.num : ℤ) : ℚ_[q.1.1])‖ < 1 := by
    rw [← Rat.cast_intCast, ← Rat.mul_den_eq_num, Rat.cast_mul, norm_mul, Rat.cast_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt ?_
    exact_mod_cast (Padic.norm_intCast_lt_one_iff (k := (x.den : ℤ))).2 (Int.natCast_dvd_natCast.2 e)
  exact q.1.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h1)) e)
theorem w876982 (S : Set (w661628 p)) (hM : 0 < M) {α : w427199 n ℚ} (h : ∀ q ∈ S, w153377 q ‖(M : ℚ_[q.1.1])‖ (w342685 p α)) :
    ∃ (d : ℕ) (A : w427199 n ℤ), 0 < d ∧ (∀ q ∈ S, ¬ q.1.1 ∣ d) ∧ (d : ℚ) • α = (M : ℚ) • w277309 A := by
  have h0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : ∀ i : Fin n × Fin n, ∃ k, ∏ j : Fin n × Fin n, (α j.1 j.2 / M).den = (α i.1 i.2 / M).den * k := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using h1
  refine ⟨_, .of fun i j => (α i j / M).num * k (i, j), Finset.prod_pos fun (j : Fin n × Fin n) (_ : j ∈ Finset.univ) => (α j.1 j.2 / M).den_pos, fun q hq e => ?_,
    Matrix.ext fun i j => ?_⟩
  · obtain ⟨j, -, e⟩ := (Prime.dvd_finset_prod_iff q.1.2.prime _).1 e
    refine w454609 ?_ e
    rw [Rat.cast_div, norm_div, Rat.cast_natCast]
    exact div_le_one_of_le₀ (h q hq j.1 j.2) (norm_nonneg _)
  · rw [hk (i, j)]
    simp only [w277309, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ← Rat.mul_den_eq_num]
    field_simp
theorem w557443 {α β : w427199 n ℚ} (hM : 0 < M) (h : w929197 M (w342685 p α) (w342685 p β)) : Eqv p M α β := by
  obtain ⟨d, A, h0, h1, h2⟩ := w876982 Set.univ hM (α := α - β) fun q _ => w391579 α β ▸ w206640.1 h q
  refine ⟨d.primeFactorsList.length, A, ?_⟩
  rw [← Nat.cast_pow, ← Nat.eq_prime_pow_of_unique_prime_dvd h0.ne' fun {l} hl e => by_contra fun e' =>
    h1 ⟨⟨l, hl⟩, e'⟩ trivial e, h2]
theorem w951349 (hp : p.Prime) (q : w661628 p) : ‖(p : ℚ_[q.1.1])‖ = 1 := (w968726 q p).antisymm (not_lt.1 fun h => q.2
  ((Nat.prime_dvd_prime_iff_eq q.1.2 hp).1 (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by exact_mod_cast h)))))
theorem w480588 (hp : p.Prime) {α β : w427199 n ℚ} (h : Eqv p M α β) : w929197 M (w342685 p α) (w342685 p β) := fun i j q => by
  obtain ⟨k, A, e⟩ := h
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (congrFun (congrFun e i) j)
  simp only [w277309, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, w951349 hp q,
    one_pow, one_mul, Rat.cast_intCast] at this
  rw [← w391579]
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
theorem w151568 {A B : w427199 n ℤ} (hM : 0 < M) (hc : M.Coprime p) (h : w929197 M (w342685 p (w277309 A)) (w342685 p (w277309 B))) : w217210 M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := w557443 hM h
  have := congrFun (congrFun e i) j
  simp only [w277309, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.sub_apply] at this
  refine (Nat.isCoprime_iff_coprime.2 (hc.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  rw [Matrix.sub_apply]
  exact_mod_cast this
theorem w773678 (hp : p.Prime) (h3 : 3 < p) (h : ∀ M, v080436 p M → w929197 M a b) : a = b := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => funext fun q => norm_le_zero_iff.1 ?_)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))) fun k => ?_
  refine (h (3 * q.1.1 ^ k) ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos k), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp).2 h3.ne) (((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left k)⟩
    i j q).trans ((w631263 q (dvd_mul_left _ 3)).trans_eq ?_)
  rw [Nat.cast_pow, norm_pow]

end w581521.w380013
