import Mathlib
set_option autoImplicit false

namespace w740347.w307492
open Polynomial
variable {K L Γ : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

theorem v171196 (O : ValuationSubring L) (a b : L) : O.valuation a ≤ O.valuation b ↔ (b = 0 → a = 0) ∧ a / b ∈ O := by
  by_cases h : b = 0
  · simp [h]
  · rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((O.valuation.pos_iff).2 h)]; simp [h]
theorem v888293 (O : ValuationSubring L) (f : K →+* L) (a b : K) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  simp only [v171196, ValuationSubring.mem_comap, map_div₀, map_eq_zero]
theorem w734765 [IsAlgClosed L] {P : L[X] → Prop} {Q : L → Prop} (c : ∀ a, a ≠ 0 → P (C a))
    (s : ∀ r p, p ≠ 0 → Q r → P p → P ((X - C r) * p)) (p : L[X]) (p0 : p ≠ 0) (h : ∀ r, p.IsRoot r → Q r) : P p := by
  induction e : p.natDegree generalizing p with
  | zero => rw [eq_C_of_natDegree_eq_zero e] at p0 ⊢; exact c _ (C_ne_zero.1 p0)
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hr
    have q0 := right_ne_zero_of_mul p0
    rw [natDegree_mul (X_sub_C_ne_zero r) q0, natDegree_X_sub_C] at e
    exact s r q q0 (h r hr) (ih q q0 (fun a b => h a (root_mul_left_of_isRoot _ b)) (by omega))
theorem w305471 [IsAlgClosed L] (p : L[X]) (z : L) (h : ∀ r, p ≠ 0 → p.IsRoot r → v z ≤ v (z - r)) (m : ℕ) :
    v (p.coeff m) * v z ^ m ≤ v (p.eval z) := by
  by_cases p0 : p = 0
  · simp [p0]
  refine w734765 (P := fun p => ∀ m, v (p.coeff m) * v z ^ m ≤ v (p.eval z)) (fun a _ m => by cases m <;> simp)
    (fun r p _ a b m => ?_) p p0 (h · p0) m
  have a' : v r ≤ v (z - r) := by simpa using v.map_sub_le a (le_refl (v (z - r)))
  rw [eval_mul, map_mul, eval_sub, eval_X, eval_C]
  cases m with
  | zero => simpa using mul_le_mul' a' (b 0)
  | succ m =>
    rw [coeff_X_sub_C_mul]
    refine (mul_le_mul_left (v.map_sub _ _) _).trans ?_
    rw [max_mul, map_mul, mul_assoc]
    exact max_le (by rw [pow_succ', mul_left_comm]; exact mul_le_mul' a (b m)) (mul_le_mul' a' (b _))
theorem w053241 [IsAlgClosed L] (p : L[X]) (p0 : p ≠ 0) (w : Γ) (h : ∀ r, p.IsRoot r → w < v r) (m : ℕ) :
    v (p.coeff (m + 1)) * w ^ (m + 1) < v (p.coeff 0) := by
  refine w734765 (P := fun p => ∀ m, v (p.coeff (m + 1)) * w ^ (m + 1) < v (p.coeff 0)) (fun a a0 m => by simpa [v.pos_iff] using a0)
    (fun r p _ a b m => ?_) p p0 h m
  rw [coeff_X_sub_C_mul, mul_coeff_zero, map_mul, show v ((X - C r : L[X]).coeff 0) = v r by simp]
  refine (mul_le_mul_left (v.map_sub _ _) _).trans_lt ?_
  rw [max_mul, map_mul, mul_assoc]
  refine max_lt ?_ (mul_lt_mul_of_pos_left (b m) (zero_le'.trans_lt a))
  rw [pow_succ', mul_left_comm]
  exact (mul_le_mul_right (by cases m; exacts [by simp, (b _).le]) w).trans_lt (mul_lt_mul_of_pos_right a (zero_le'.trans_lt (b 0)))
theorem w858644 (p : L[X]) (z : L) : ∃ m, v (p.eval z) ≤ v (p.coeff m) * v z ^ m := by
  obtain ⟨m, -, h⟩ := (Finset.range (p.natDegree + 1)).exists_max_image (fun m => v (p.coeff m) * v z ^ m) ⟨0, by simp⟩
  exact ⟨m, by rw [eval_eq_sum_range]; exact v.map_sum_le fun i a => by simpa using h i a⟩
theorem option {p : L[X]} (p0 : p ≠ 0) {x : L} (e : p.IsRoot x) {Z : Set Γ} (ne : Z.Nonempty) (h : ∀ w ∈ Z, v x ≤ w) :
    ∃ i < p.natDegree, p.coeff (i + 1) ≠ 0 ∧ ∀ w ∈ Z, v (p.coeff 0 / p.coeff (i + 1)) ≤ w ^ (i + 1) := by
  by_contra n
  choose w a b using fun i : Fin p.natDegree => show ∃ w ∈ Z, p.coeff (i + 1) ≠ 0 → w ^ (i.1 + 1) < v (p.coeff 0 / p.coeff (i + 1)) from
    by_contra fun c => n ⟨i, i.2, fun z => c (ne.imp fun _ a => ⟨a, (absurd z ·)⟩), fun w a => not_lt.1 fun l => c ⟨w, a, fun _ => l⟩⟩
  have d := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root p0 e)
  have c0 : p.coeff 0 ≠ 0 := fun z => by
    simpa [z] using b ⟨_, Nat.sub_lt d one_pos⟩ ((congrArg p.coeff (Nat.sub_add_cancel d)).trans_ne (leadingCoeff_ne_zero.2 p0))
  rw [IsRoot, eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_eq_zero_iff_eq_neg, Finset.sum_range] at e
  refine (v.map_sum_lt ((v.ne_zero_iff).2 c0) fun i _ => ?_).ne ((congrArg v e).trans (v.map_neg _))
  by_cases z : p.coeff (i + 1) = 0
  · simpa [z, v.pos_iff] using c0
  rw [map_mul, map_pow, ← lt_div_iff₀' (v.pos_iff.2 z), ← map_div₀]
  exact (pow_le_pow_left' (h _ (a i)) _).trans_lt (b i z)
theorem w429360 [CharZero L] (q : ∀ a : ℚ, v a ≤ 1) {l : ℕ} {t : Fin l → ℕ} (i : Function.Injective t) (h : Fin l → L) {w : Γ}
    (b : ∀ j, v (∑ k, (t j : L) ^ k.1 * h k) ≤ w) (k : Fin l) : v (h k) ≤ w := by
  have e := congrArg (fun M => ((Rat.castHom L).mapMatrix M).mulVec h k) (Matrix.nonsing_inv_mul (Matrix.vandermonde fun j => (t j : ℚ))
    (Matrix.det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp i)).isUnit)
  simp only [map_mul, map_one, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at e
  rw [← e, Matrix.mulVec, dotProduct]
  refine v.map_sum_le fun j _ => (map_mul v _ _).trans_le ((mul_le_mul' (q _) (le_of_eq_of_le (congrArg v ?_) (b j))).trans_eq (one_mul w))
  simp [Matrix.mulVec, dotProduct]
theorem v890808 {ι : Type} [Finite ι] (lo up : ι → L) (h : ∀ i j, up j ≠ 0 → v (lo i) ≤ v (up j)) :
    ∃ a, a ≠ 0 ∧ ∀ i, v (lo i) ≤ v a ∧ (up i ≠ 0 → v a ≤ v (up i)) := by
  rcases {j | up j ≠ 0}.eq_empty_or_nonempty with e | e
  · obtain ⟨o, b⟩ := Finite.exists_max fun o : Option ι => v (o.elim 1 lo)
    exact ⟨_, fun z => by simpa [z] using b none, fun i => ⟨b (some i), fun z => (e.le z).elim⟩⟩
  · obtain ⟨j, a, b⟩ := Set.exists_min_image _ (fun j => v (up j)) (Set.toFinite _) e
    exact ⟨_, a, fun i => ⟨h i j a, b i⟩⟩
theorem w357546 [IsAlgClosed K] {ι : Type} [Finite ι] (α : ι → K) (m m' e : ι → ℕ) (e0 : ∀ i, 0 < e i) : ∃ h : ι × ι → K,
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (ζ : K), ζ ≠ 0 →
      (∀ ρ, ρ ≠ 0 → (∀ i, v (α i) * ρ ^ m i ≤ ρ ^ m' i * v ζ ^ e i) → ∀ j, v (h j) ≤ v ζ) ∧
      ((∀ j, v (h j) ≤ v ζ) → ∃ a, a ≠ 0 ∧ ∀ i, v (α i) * v a ^ m i ≤ v a ^ m' i * v ζ ^ e i) := by
  choose w022064 hr using fun (x : K) (n : ℕ) => show ∃ z, 0 < n → z ^ n = x from
    (Nat.eq_zero_or_pos n).elim (fun z => ⟨0, by omega⟩) fun p => (IsAlgClosed.exists_pow_nat_eq x p).imp fun _ a _ => a
  have k : ∀ i, ∃ d d' c, m i = c + d ∧ m' i = c + d' ∧ (d = 0 ∨ d' = 0) := fun i => ⟨m i - m' i, m' i - m i, min (m i) (m' i), by omega⟩
  choose d d' c h1 h2 h3 using k
  refine ⟨fun p => if 0 < d' p.1 ∧ 0 < d p.2 then w022064 (α p.1 ^ d p.2 * α p.2 ^ d' p.1) (e p.1 * d p.2 + e p.2 * d' p.1) else
    if d p.1 = 0 ∧ d' p.1 = 0 then w022064 (α p.1) (e p.1) else 0, fun Γ _ v ζ z0 => ?_⟩
  have r : ∀ x n (w : Γ), 0 < n → (v (w022064 x n) ≤ w ↔ v x ≤ w ^ n) ∧ (w ≤ v (w022064 x n) ↔ w ^ n ≤ v x) := fun x n w p => by
    rw [← pow_le_pow_iff_left₀ zero_le' zero_le' p.ne', ← pow_le_pow_iff_left₀ (a := w) zero_le' zero_le' p.ne', ← map_pow, hr x n p]
    exact ⟨.rfl, .rfl⟩
  have s : ∀ (ρ : Γ) i, ρ ≠ 0 → (v (α i) * ρ ^ m i ≤ ρ ^ m' i * v ζ ^ e i ↔ v (α i) * ρ ^ d i ≤ ρ ^ d' i * v ζ ^ e i) := fun ρ i p => by
    rw [h1, h2, pow_add, pow_add, mul_left_comm, mul_assoc, mul_le_mul_iff_right₀ (pow_pos (zero_lt_iff.2 p) _)]
  have y : ∀ n, 0 < v ζ ^ n := pow_pos (v.pos_iff.2 z0)
  have q : ∀ i j, 0 < d j → 0 < e i * d j + e j * d' i := fun i j p => Nat.add_pos_left (mul_pos (e0 i) p) _
  refine ⟨fun ρ p h ⟨i, j⟩ => ?_, fun h => ?_⟩
  · have a := (s ρ i p).1 (h i)
    have b := (s ρ j p).1 (h j)
    dsimp only
    split_ifs with u u'
    · rw [(h3 i).resolve_right u.1.ne', pow_zero, mul_one] at a
      rw [(h3 j).resolve_left u.2.ne', pow_zero, one_mul] at b
      rw [(r _ _ _ (q i j u.2)).1, map_mul, map_pow, map_pow, pow_add, pow_mul, pow_mul]
      refine (mul_le_mul_left (pow_le_pow_left' a _) _).trans ?_
      rw [mul_pow, mul_comm (_ ^ d j), mul_assoc, ← pow_mul ρ, mul_comm (d' i), pow_mul, ← mul_pow, mul_comm (ρ ^ _)]
      exact mul_le_mul_right (pow_le_pow_left' b _) _
    · exact (r _ _ _ (e0 i)).1.2 (by simpa [u'.1, u'.2] using a)
    · simp
  obtain ⟨a, a0, b⟩ := v890808 v (fun i => if 0 < d' i then w022064 (α i / ζ ^ e i) (d' i) else 0)
    (fun i => if 0 < d i then w022064 (ζ ^ e i / α i) (d i) else 0) fun i j n => by
      have u' : 0 < d j := by_contra fun u => n (if_neg u)
      split_ifs at n ⊢ with u
      swap
      · simp
      have t := h (i, j)
      dsimp only at t
      have n' : α j ≠ 0 := fun z => pow_ne_zero _ n ((hr _ _ u').trans (by simp [z]))
      rw [if_pos ⟨u, u'⟩, (r _ _ _ (q i j u')).1, map_mul, map_pow, map_pow, pow_add, pow_mul, pow_mul] at t
      rw [(r _ _ _ u').2, ← pow_le_pow_iff_left₀ zero_le' zero_le' u.ne', ← pow_mul, mul_comm, pow_mul, ← map_pow, hr _ _ u]
      simp only [map_div₀, map_pow, div_pow]
      rwa [div_le_div_iff₀ (pow_pos (y _) _) (pow_pos (v.pos_iff.2 n') _), mul_comm (_ ^ d' i)]
  refine ⟨a, a0, fun i => (s _ i (v.ne_zero_iff.2 a0)).2 ?_⟩
  obtain ⟨w747348, w583709⟩ := b i
  by_cases n : α i = 0
  · simp [n]
  split_ifs at w747348 w583709 with u' u u
  · have := h3 i; omega
  swap
  · rw [(r _ _ _ u).2, map_div₀, map_pow, le_div_iff₀' (v.pos_iff.2 n)] at w583709
    simpa [Nat.eq_zero_of_not_pos u'] using w583709 fun z => div_ne_zero (pow_ne_zero (e i) z0) n ((hr _ _ u).symm.trans (by simp [z, u.ne']))
  · rw [(r _ _ _ u').1, map_div₀, map_pow, div_le_iff₀ (y _)] at w747348
    simpa [Nat.eq_zero_of_not_pos u] using w747348
  · have t := h (i, i)
    dsimp only at t
    rw [if_neg (fun z : _ ∧ _ => u z.2), if_pos ⟨by omega, by omega⟩, (r _ _ _ (e0 i)).1] at t
    simpa [Nat.eq_zero_of_not_pos u, Nat.eq_zero_of_not_pos u'] using t

end w740347.w307492
