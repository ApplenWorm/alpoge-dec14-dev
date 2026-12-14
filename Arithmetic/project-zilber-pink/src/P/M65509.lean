import P.M32929
import P.M37478

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix Finset Polynomial w581521.L
variable {n c : ℕ} {L : w148367 n} {F F' : Type} [Field F] [Field F'] {A κ Y Z : w427199 n F}
theorem w795195 {R : Type} [CommRing R] [Algebra R F] {b : F} (h : A * Y = b • Y) (P : R[X]) : aeval A P * Y = aeval b P • Y := by
  have k : ∀ m : ℕ, A ^ m * Y = b ^ m • Y := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ']
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add, map_add, add_mul, a, b, add_smul]
  | monomial m a => rw [aeval_monomial, aeval_monomial, mul_assoc, k, ← Algebra.smul_def, ← Algebra.smul_def, smul_assoc]
theorem w271229 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {b : F} (l : ∀ i j, v (A i j) < v b)
    (h : A * Y = b • Y) : Y = 0 := Matrix.ext fun i j => by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨a, m⟩ := Finite.exists_max fun a => v (Y a j)
  by_contra z
  have p : 0 < v (Y a j) := (v.pos_iff.2 z).trans_le (m i)
  have := v.map_sum_lt (s := univ) (f := fun k => A a k * Y k j) (mul_pos (zero_le'.trans_lt (l i j)) p).ne' fun k _ =>
    (map_mul v _ _).trans_lt ((mul_le_mul_of_nonneg_left (m k) zero_le').trans_lt (mul_lt_mul_of_pos_right (l a k) p))
  rw [← mul_apply, h, ← map_mul] at this
  exact lt_irrefl _ this
def w231743 (S : Subring F) (A : w427199 n F) : Prop := ∀ i j, A i j ∈ S
theorem w231743.mul {S : Subring F} (h : w231743 S A) (h' : w231743 S Y) : w231743 S (A * Y) := fun i j =>
  mul_apply (M := A) ▸ sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem w231743.w468006 {S : Subring F} (h : w231743 S A) (P : ℤ[X]) : w231743 S (aeval A P) := fun i j => by
  rw [show A = S.subtype.mapMatrix.toIntAlgHom (of fun i j => ⟨_, h i j⟩) from rfl, aeval_algHom_apply]
  exact Subtype.prop _
theorem w496979 {S : Subring F} {x : w295602 n F} (h : ∀ a, x a ∈ S) : w231743 S (ad L F x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sum_mem fun a _ => mul_mem (h a) (intCast_mem S _)
structure w452652 {ι : Type} (A : w427199 n F) (S : Finset ι) (l : ι → F) (E : ι → w427199 n F) : Prop where
  inj : Function.Injective l
  sum : ∑ i ∈ S, E i = 1
  le : ∀ i, A * E i = l i • E i
  w344810 : ∀ i, E i * A = l i • E i
namespace w452652
variable {ι : Type} {S : Finset ι} {l : ι → F} {E : ι → w427199 n F} (H : w452652 A S l E) {i j : ι}
include H
theorem w775305 (k : κ * A = A * κ) (ne : i ≠ j) : E i * κ * E j = 0 := by
  refine (smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 (H.inj.ne ne))
  rw [sub_smul, ← smul_mul_assoc, ← smul_mul_assoc, ← H.w344810, ← mul_smul_comm, ← H.le, mul_assoc _ A, ← k, ← mul_assoc, ← mul_assoc,
    sub_self]
theorem ext (h : ∀ i ∈ S, Y * E i = Z * E i) : Y = Z := by
  rw [← mul_one Y, ← mul_one Z, ← H.sum, mul_sum, mul_sum, sum_congr rfl h]
theorem v473848 (k : κ * A = A * κ) (i) : κ * E i = E i * κ := by
  rw [← one_mul (κ * _), ← mul_one (_ * κ), ← H.sum, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | z
  · rw [mul_assoc]
  · rw [← mul_assoc, H.w775305 k z, H.w775305 k z.symm]
theorem w132357 (ne : i ≠ j) : E i * E j = 0 := by simpa using H.w775305 (κ := 1) (by simp) ne
theorem v651521 (m : i ∉ S) : E i = 0 := H.ext fun j u => by rw [H.w132357 (ne_of_mem_of_not_mem u m).symm, zero_mul]
theorem v252668 (i) : E i * E i = E i := by
  conv_rhs => rw [← mul_one (E i), ← H.sum, mul_sum]
  exact (sum_eq_single i (fun j _ z => H.w132357 z.symm) fun m => by rw [H.v651521 m, zero_mul]).symm
end w452652
abbrev I (c : ℕ) : Finset ℤ := Icc (-(c : ℤ)) c
theorem w730209 : 0 ∈ I c := mem_Icc.2 ⟨by omega, by omega⟩
theorem w965718 {i j : ℤ} (a : i ∈ I c) (b : j ∈ I c) (ne : i ≠ j) : i - j ∣ ((2 * c).factorial : ℕ) := by
  rw [mem_Icc] at a b
  exact Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) (by omega))
structure w351293 (L : w148367 n) (c : ℕ) (h : w295602 n F) (E : ℤ → w427199 n F) : Prop extends w452652 (ad L F h) (I c) Int.cast E where
  rk : ∀ i ≠ 0, ∀ a b a' b', E i a b * E i a' b' = E i a b' * E i a' b
  w085426 : ∀ a, ad L F ((E 0)ᵀ a) * E 0 = 0
variable [CharZero F] [CharZero F'] {h h' x : w295602 n F} {E E' : ℤ → w427199 n F} {i : ℤ}
theorem w785698 (f : F →+* F') : w351293 L c (f ∘ h) (fun i => f.mapMatrix (E i)) ↔ w351293 L c h E := by
  have a : ∀ x, ad L F' (f ∘ x) = f.mapMatrix (ad L F x) := fun x => by ext; simp [ad, Matrix.sum_apply]
  have j : Function.Injective (f.mapMatrix : w427199 n F → _) := Matrix.map_injective f.injective
  have s : ∀ (i : ℤ) (Y : w427199 n F), f.mapMatrix ((i : F) • Y) = (i : F') • f.mapMatrix Y := fun i Y => by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  refine ⟨fun H => ⟨⟨Int.cast_injective, j ?_, fun i => j ?_, fun i => j ?_⟩, fun i z a b a' b' => f.injective ?_, fun b => j ?_⟩,
    fun H => ⟨⟨Int.cast_injective, ?_, fun i => ?_, fun i => ?_⟩, fun i z a b a' b' => ?_, fun b => ?_⟩⟩
  · rw [map_sum, H.sum, map_one]
  · rw [map_mul, ← a, s, H.le]
  · rw [map_mul, ← a, s, H.w344810]
  · rw [map_mul, map_mul]; exact H.rk i z a b a' b'
  · rw [map_mul, ← a, map_zero]; exact H.w085426 b
  · rw [← map_sum, H.sum, map_one]
  · rw [a, ← map_mul, H.le, s]
  · rw [a, ← map_mul, H.w344810, s]
  · exact (map_mul f _ _).symm.trans ((congrArg f (H.rk i z a b a' b')).trans (map_mul f _ _))
  · exact (congrArg (· * _) (a ((E 0)ᵀ b))).trans (by rw [← map_mul, H.w085426, map_zero])
namespace w351293
variable (H : w351293 L c h E)
include H
theorem w230757 (x : w295602 n F) : ad L F (E 0 *ᵥ x) * E 0 = 0 := by
  rw [show E 0 *ᵥ x = ∑ a, x a • (E 0)ᵀ a from funext fun i => by simp [mulVec, dotProduct, mul_comm, Finset.sum_apply], w963047, sum_mul]
  exact sum_eq_zero fun a _ => by rw [w758509, smul_mul_assoc, H.w085426, smul_zero]
theorem v062926 (e : ∀ i ≠ 0, E i *ᵥ x = 0) : E 0 *ᵥ x = x := by
  conv_rhs => rw [← one_mulVec x, ← H.sum, sum_mulVec]
  exact (sum_eq_single_of_mem 0 w730209 fun j _ z => e j z).symm
theorem self : E 0 *ᵥ h = h := H.v062926 fun i z => (smul_eq_zero.1 (show (i : F) • E i *ᵥ h = 0 by
  rw [← smul_mulVec, ← H.w344810, ← mulVec_mulVec, show ad L F h *ᵥ h = 0 from funext fun a => CharZero.eq_neg_self_iff.1
    (congrFun (w605519 h h) a), mulVec_zero])).resolve_left (Int.cast_ne_zero.2 z)
theorem w481399 (x : w295602 n F) : ad L F (E 0 *ᵥ x) * ad L F h = ad L F h * ad L F (E 0 *ᵥ x) := by
  rw [← sub_eq_zero, ← w343292, ← H.self, mulVec_mulVec, H.w230757, zero_mulVec, w611040]
theorem w443571 (k : κ * ad L F h = ad L F h * κ) (z : i ≠ 0) : κ * E i = (E i * κ).trace • E i := by
  rw [← H.v252668 i, ← mul_assoc, H.v473848 k, H.v252668]
  ext a d
  simp only [mul_apply, trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by linear_combination κ b' b * H.rk i z a b' b d
theorem v821038 (z : i ≠ 0) : ∃ u v, E i = vecMulVec u v := by
  by_cases e : ∃ a b, E i a b ≠ 0
  · obtain ⟨a, b, e⟩ := e
    exact ⟨fun a' => E i a' b / E i a b, E i a, Matrix.ext fun a' b' => by
      rw [vecMulVec_apply, div_mul_eq_mul_div, eq_div_iff e, H.rk i z]⟩
  · exact ⟨0, 0, Matrix.ext fun a b => by simpa using not_not.1 (not_exists.1 (not_exists.1 e a) b)⟩
theorem w692204 (H' : w351293 L c h' E') (e : E' 0 = E 0) (i) : ∃ u ∈ I c, ad L F h' * E i = (u : F) • E i := by
  have s := H'.self
  rw [e] at s
  rcases eq_or_ne i 0 with rfl | z
  · exact ⟨0, w730209, by rw [← s, H.w230757, Int.cast_zero, zero_smul]⟩
  by_cases o : E i = 0
  · exact ⟨0, w730209, by rw [o, mul_zero, smul_zero]⟩
  have t := H.w443571 (H.w481399 h') z
  rw [s] at t
  obtain ⟨j, m, w⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j ∈ I c, E' j * E i ≠ 0 by rwa [← sum_mul, H'.sum, one_mul])
  refine ⟨j, m, t.trans (congrArg (· • _) (smul_left_injective F w ?_))⟩
  change _ • _ = _ • _
  rw [← mul_smul_comm, ← t, ← mul_assoc, H'.w344810, smul_mul_assoc]
theorem conj {g g' : w427199 n F} (a : w954675 L g) (e : g' * g = 1) : w351293 L c (g *ᵥ h) fun i => g * E i * g' := by
  have e' := mul_eq_one_comm.1 e
  have k : ∀ x, ad L F (g *ᵥ x) = g * ad L F x * g' := fun x => by rw [a, mul_assoc, e', mul_one]
  have m : ∀ Y Z, g * Y * g' * (g * Z * g') = g * (Y * Z) * g' := fun Y Z => by
    rw [mul_assoc g Z, ← mul_assoc, mul_assoc _ g', e, mul_one, mul_assoc, mul_assoc, mul_assoc]
  refine ⟨⟨H.inj, by rw [← sum_mul, ← mul_sum, H.sum, mul_one, e'], fun i => by rw [k, m, H.le, mul_smul_comm, smul_mul_assoc],
    fun i => by rw [k, m, H.w344810, mul_smul_comm, smul_mul_assoc]⟩, fun i z a b a' b' => ?_, fun b => ?_⟩
  · obtain ⟨u, v, t⟩ := H.v821038 z
    simp only [t, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply]
    ring
  · rw [show (g * E 0 * g')ᵀ b = g *ᵥ E 0 *ᵥ g'ᵀ b by rw [mulVec_mulVec]; rfl, k, m, H.w230757, mul_zero, zero_mul]
theorem w084346 : aeval (ad L F h) (∏ i ∈ I c, (X - C i : ℤ[X])) = 0 := H.ext fun i m => by
  rw [w795195 (H.le i), map_prod, prod_eq_zero m (by simp), zero_smul, zero_mul]
theorem v509008 {S : Subring F} (u : ∀ k : ℤ, k ∣ ((2 * c).factorial : ℕ) → (k : F)⁻¹ ∈ S) (a : ∀ a, h a ∈ S) (i) : w231743 S (E i) := by
  by_cases m : i ∈ I c
  swap
  · exact fun a b => by rw [H.v651521 m]; exact zero_mem _
  have : E i = (∏ j ∈ (I c).erase i, ((i - j : ℤ) : F)⁻¹) • aeval (ad L F h) (∏ j ∈ (I c).erase i, (X - C j : ℤ[X])) :=
    H.ext fun j m' => by
      rw [smul_mul_assoc, w795195 (H.le j), map_prod, smul_smul]
      rcases eq_or_ne j i with rfl | z
      · rw [H.v252668, ← prod_mul_distrib, prod_eq_one fun k o => ?_, one_smul]
        simpa using inv_mul_cancel₀ (sub_ne_zero.2 (H.inj.ne (ne_of_mem_erase o).symm))
      · rw [H.w132357 z.symm, prod_eq_zero (f := fun k => aeval _ _) (mem_erase.2 ⟨z, m'⟩) (by simp), mul_zero, zero_smul]
  rw [this]
  exact fun a' b => mul_mem (prod_mem fun j o => u _ (w965718 m (mem_of_mem_erase o) (ne_of_mem_erase o).symm)) ((w496979 a).w468006 _ a' b)
section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem w345936 (k : κ * ad L F h = ad L F h * κ) (z : i ≠ 0) (a : w231743 v.integer κ) : v (E i * κ).trace ≤ 1 := not_lt.1 fun l => by
  rw [w271229 v (fun a' b => lt_of_le_of_lt (a a' b) l) (H.w443571 k z), zero_mul, trace_zero, map_zero] at l
  exact not_lt_zero' l
theorem int (d : v ((w825663 L ℤ).det : ℤ) = 1) (a : w231743 v.integer (E 0)) (b) : h b ∈ v.integer := by
  have k : ∀ b, (w825663 L F *ᵥ h) b ∈ v.integer := fun b => by
    have o : ∀ i ≠ 0, (E i *ᵥ Pi.single b 1) ⬝ᵥ w825663 L F *ᵥ h = 0 := fun i z => (smul_eq_zero.1 (by
      rw [← smul_dotProduct, ← smul_mulVec, ← H.le, ← mulVec_mulVec, w891079, w343292, sub_mul, trace_sub, trace_mul_cycle,
        trace_mul_cycle, sub_self])).resolve_left (Int.cast_ne_zero.2 z : (i : F) ≠ 0)
    rw [← single_one_dotProduct b (w825663 L F *ᵥ h), ← one_mulVec (Pi.single b 1), ← H.sum, sum_mulVec, sum_dotProduct,
      sum_eq_single_of_mem 0 w730209 fun j _ z => o j z, w891079, trace_mul_comm, ← one_mul (ad L F h), ← H.sum, sum_mul, sum_mul, trace_sum]
    refine sum_mem fun i _ => ?_
    rw [H.w344810, smul_mul_assoc, trace_smul]
    rcases eq_or_ne i 0 with rfl | z
    · rw [Int.cast_zero, zero_smul]; exact zero_mem _
    exact mul_mem (intCast_mem _ _) (H.w345936 v (H.w481399 _) z (w496979 fun a' => by rw [mulVec_single_one]; exact a a' b))
  have e := congrArg (fun M => ((Int.castRingHom F).mapMatrix M *ᵥ h) b) (adjugate_mul (w825663 L ℤ))
  simp only [map_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, ← mulVec_mulVec, Pi.smul_apply] at e
  have : ((w825663 L ℤ).det • h b) ∈ v.integer := by
    rw [← e, mulVec, dotProduct]
    exact sum_mem fun j _ => mul_mem (intCast_mem v.integer (adjugate (w825663 L ℤ) b j)) (k j)
  rwa [Valuation.mem_integer_iff, zsmul_eq_mul, map_mul, d, one_mul] at this
theorem w609940 (H' : w351293 L c h' E') (e : E' 0 = E 0) (u : ∀ k : ℤ, k ∣ ((2 * c).factorial : ℕ) → v k = 1)
    (l : ∀ a, v (h' a - h a) < 1) : ad L F h' = ad L F h := H.ext fun i m => by
  obtain ⟨j, m', t⟩ := H.w692204 H' e i
  rcases eq_or_ne j i with rfl | z
  · rw [t, H.le]
  rw [w271229 v (A := ad L F (h' - h)) (b := (j - i : ℤ)) (Y := E i) (fun a b => ?_) (by
    rw [w550753, sub_mul, t, H.le, Int.cast_sub, sub_smul]), mul_zero, mul_zero]
  rw [u _ (w965718 m' m z), ad, Matrix.sum_apply]
  exact v.map_sum_lt one_ne_zero fun k _ => (map_mul v _ _).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left zero_le' (l k) (intCast_mem v.integer _))
theorem v791575 {κ' : w427199 n F} (k : κ * ad L F h = ad L F h * κ) (e : κ' * κ = 1) (a : w231743 v.integer κ) (a' : w231743 v.integer κ')
    (z : κ * E 0 = E 0) : ∃ u : ℤ → F, u 0 = 1 ∧ ∀ i, v (u i) = 1 ∧ κ * E i = u i • E i := by
  have : ∀ i, ∃ u : F, (i = 0 → u = 1) ∧ v u = 1 ∧ κ * E i = u • E i := fun i => by
    rcases eq_or_ne i 0 with rfl | z'
    · exact ⟨1, fun _ => rfl, map_one v, by rw [z, one_smul]⟩
    by_cases o : E i = 0
    · exact ⟨1, fun _ => rfl, map_one v, by rw [o, mul_zero, smul_zero]⟩
    have t := H.w443571 k z'
    refine ⟨_, fun y => absurd y z', (H.w345936 v k z' a).antisymm (not_lt.1 fun l => o (w271229 v
      (A := (E i * κ).trace • κ') (b := 1) (fun b b' => ?_) ?_)), t⟩
    · rw [map_one]
      exact (map_mul v _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le' l (a' b b'))
    · rw [smul_mul_assoc, ← mul_smul_comm, ← t, ← mul_assoc, e, one_mul, one_smul]
  choose u h0 h1 using this
  exact ⟨u, h0 0 rfl, h1⟩
end
theorem w471465 {g : w427199 n F} {s : ℤ → F} (e : ∀ i, g * E i = s i • E i) (s0 : s 0 = 1) (inj : Function.Injective s)
    (ne : ∀ i ≠ 0, ∀ m, 0 < m → s i ^ m ≠ 1) : (∀ m, 0 < m → ∀ a b, g ^ m *ᵥ a = a → g ^ m *ᵥ b = b → ad L F a *ᵥ b = 0) ∧
      (g - 1).rank ≤ (minpoly F g).natDegree - 1 := by
  classical
  have k : Commute g (ad L F h) := H.ext fun i _ => by
    rw [mul_assoc, mul_assoc, H.le, e, mul_smul_comm, mul_smul_comm, H.le, e, smul_comm]
  have f : ∀ m, 0 < m → ∀ a, g ^ m *ᵥ a = a → E 0 *ᵥ a = a := fun m m0 a t => H.v062926 fun i z => by
    have := w795195 (e i) (X ^ m : ℤ[X])
    rw [map_pow, map_pow, aeval_X, aeval_X, H.v473848 (k.pow_left m)] at this
    refine (smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 (ne i z m m0))
    rw [sub_smul, ← smul_mulVec, ← this, ← mulVec_mulVec, t, one_smul, sub_self]
  refine ⟨fun m m0 a b u v => by rw [← f m m0 a u, ← f m m0 b v, mulVec_mulVec, H.w230757, zero_mulVec], ?_⟩
  let T := (I c).filter fun i => E i ≠ 0
  have r : (g - 1).rank ≤ (T.erase 0).card := by
    choose! u w t using fun i (z : i ≠ 0) => H.v821038 z
    rw [show g - 1 = ∑ i ∈ I c, (g - 1) * E i by rw [← mul_sum, H.sum, mul_one],
      ← sum_subset ((erase_subset 0 T).trans (filter_subset _ _)) fun i m o => ?_,
      show ∑ i ∈ T.erase 0, (g - 1) * E i = (of fun a (i : T.erase 0) => (s i - 1) * u i a) * of fun (i : T.erase 0) b => w i b from ?_]
    · exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_coe _))
    · ext a b
      rw [mul_apply, Matrix.sum_apply, ← sum_coe_sort]
      exact sum_congr rfl fun i _ => by
        rw [sub_mul, e, one_mul, t i (ne_of_mem_erase i.2)]; simp [vecMulVec_apply]; ring
    · rcases eq_or_ne i 0 with rfl | z
      · rw [sub_mul, e, s0, one_smul, one_mul, sub_self]
      · rw [not_not.1 fun y => o (mem_erase.2 ⟨z, mem_filter.2 ⟨m, y⟩⟩), mul_zero]
  have d : T.card ≤ (minpoly F g).natDegree := by
    rw [← card_image_of_injective T inj]
    refine card_le_degree_of_subset_roots fun b m => ?_
    obtain ⟨i, m', rfl⟩ := mem_image.1 (show b ∈ image s T from m)
    have := w795195 (e i) (minpoly F g)
    rw [minpoly.aeval, zero_mul, coe_aeval_eq_eval] at this
    exact (mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral g))).2
      ((smul_eq_zero.1 this.symm).resolve_right (mem_filter.1 m').2)
  by_cases z : 0 ∈ T
  · rw [card_erase_of_mem z] at r
    omega
  have o : h = 0 := by rw [← H.self, not_not.1 fun y => z (mem_filter.2 ⟨w730209, y⟩), zero_mulVec]
  rw [eq_empty_of_forall_notMem (s := T.erase 0) fun i m => (mem_filter.1 (mem_of_mem_erase m)).2 ((smul_eq_zero.1 (by
    rw [← H.le, o, w611040, zero_mul])).resolve_left (Int.cast_ne_zero.2 (ne_of_mem_erase m) : (i : F) ≠ 0))] at r
  exact r.trans (Nat.zero_le _)
end w351293

end w581521.w380013.A
