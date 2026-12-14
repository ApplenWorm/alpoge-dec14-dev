import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w710869
open Matrix Polynomial Finset Module

theorem v255836 {ι : Type} (s : Finset ι) (r : ι → ι → Prop) {B k : ℕ} (h : ∀ t ⊆ s, B < t.card → ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ r i j)
    (d : ∀ j ∈ s, {i | i ∈ s ∧ r i j}.encard ≤ k ∧ {i | i ∈ s ∧ r j i}.encard ≤ k) : s.card ≤ B * (2 * k + 1) := by
  classical
  obtain ⟨t, m, w382937⟩ := (s.powerset.filter fun t => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ r i j).exists_max_image card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at m w382937
  obtain ⟨w684822, w109547⟩ := m
  have : s ⊆ t.biUnion fun j => insert j (s.filter (r · j) ∪ s.filter (r j)) := fun i a => by
    by_contra n
    simp only [mem_biUnion, not_exists, not_and, mem_insert, mem_union, mem_filter, a, true_and, not_or] at n
    have := w382937 (insert i t) ⟨insert_subset a w684822, fun x hx y hy ne => by
      rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
      exacts [(ne rfl).elim, (n y hy').2.1, (n x hx').2.2, w109547 x hx' y hy' ne]⟩
    rw [card_insert_of_notMem fun b => (n i b).1 rfl] at this
    omega
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ _ fun j b => ?_).trans
    (Nat.mul_le_mul_right _ (not_lt.1 fun l => let ⟨i, a, j, b, c, e⟩ := h t w684822 l; w109547 i a j b c e)))
  obtain ⟨d1, d2⟩ := d j (w684822 b)
  rw [← coe_filter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at d1 d2
  have := card_insert_le j (s.filter (r · j) ∪ s.filter (r j))
  have := card_union_le (s.filter (r · j)) (s.filter (r j))
  omega
theorem v379607 {ι : Type} {S : Set ι} {k : ℕ} (h : ∀ s : Finset ι, ↑s ⊆ S → s.card ≤ k) : S.encard ≤ k := not_lt.1 fun l => by
  obtain ⟨t, a, b⟩ := Set.exists_subset_encard_eq (k := (k + 1 : ℕ)) (Order.add_one_le_of_lt l)
  obtain ⟨s, rfl⟩ := (Set.finite_of_encard_eq_coe b).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at b
  have := h s a
  omega

theorem w345231 {A : Type} [Ring A] (t : A) (q : ℕ) : ∃ s, (1 + t) ^ q = 1 + t * (q • 1 + q.choose 2 • t + t * t * s) := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨s, e⟩ := ih
    refine ⟨q.choose 2 • 1 + s + s * t, ?_⟩
    rw [pow_succ, e, Nat.choose_succ_succ' q 1, Nat.choose_one_right]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_smul, one_smul, mul_one, one_mul, mul_assoc]
    abel
open IsLocalRing in
theorem w589363 {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] {p n : ℕ} (hp : p.Prime) (h2 : 2 < p) (h0 : (p : A) ≠ 0)
    (hm : maximalIdeal A = Ideal.span {(p : A)}) {m : ℕ} (m0 : m ≠ 0) :
    ∀ z : Matrix (Fin n) (Fin n) A, (residue A).mapMatrix z = 1 → z ^ m = 1 → z = 1 := by
  have p0 : residue A p = 0 := (residue_eq_zero_iff _).2 (hm ▸ Ideal.mem_span_singleton_self _)
  have u : ∀ (c : ℕ) (t x : Matrix (Fin n) (Fin n) A), c.Coprime p → t * (c • 1 + p • x) = 0 → t = 0 := fun c t x h e => by
    refine (IsUnit.mul_left_eq_zero ((isUnit_iff_isUnit_det _).2 ((isUnit_map_iff (residue A) _).1 ?_))).1 e
    rw [RingHom.map_det, map_add, map_nsmul, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul (ResidueField A) p, ← map_natCast (residue A), p0,
      zero_smul, add_zero, ← Nat.cast_smul_eq_nsmul (ResidueField A), det_smul, det_one, mul_one]
    have := h.cast (R := ResidueField A)
    rw [← map_natCast (residue A) p, p0] at this
    exact (isCoprime_zero_right.1 this).pow _
  induction m using induction_on_primes with
  | zero => exact (m0 rfl).elim
  | one => exact fun z _ k => (pow_one z).symm.trans k
  | prime_mul q a hq ih =>
    refine fun z m k => ih (right_ne_zero_of_mul m0) z m ?_
    replace m : (residue A).mapMatrix (z ^ a - 1) = 0 := by rw [map_sub, map_pow, m, one_pow, map_one, sub_self]
    rw [mul_comm, pow_mul] at k
    choose t ht using fun i j => Ideal.mem_span_singleton'.1 (hm ▸ (residue_eq_zero_iff _).1 (congrFun₂ m i j))
    obtain ⟨t, ht⟩ : ∃ t : Matrix (Fin n) (Fin n) A, z ^ a = 1 + p • t := ⟨.of t, eq_add_of_sub_eq' (Matrix.ext fun i j => by
      rw [← ht, Matrix.smul_apply, nsmul_eq_mul, mul_comm]; rfl)⟩
    obtain ⟨s, e⟩ := w345231 (p • t) q
    rw [← ht, k, left_eq_add] at e
    rw [ht, add_eq_left]
    by_cases c : q = p
    · subst c
      obtain ⟨h, hh⟩ := hp.dvd_choose_self two_ne_zero h2
      refine u 1 _ (h • t + t * t * s) (Nat.coprime_one_left _) (smul_right_injective _ h0 ?_)
      simp only [Nat.cast_smul_eq_nsmul, smul_zero]
      rw [← e, hh, ← mul_smul_comm]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_smul, mul_comm, add_assoc]
    · refine u q _ (q.choose 2 • t + t * p • t * s) ((Nat.coprime_primes hq hp).2 c) ?_
      rw [← e, smul_add, smul_comm p, add_assoc, smul_mul_assoc p t (p • t), smul_mul_assoc p _ s]

theorem v516095 {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f s : End K V} {W : Submodule K V}
    (hW : ∀ a ∈ W, f a = 0 ∧ s a = a) (d : finrank K V ≤ (minpoly K f).natDegree - 1 + finrank K W) (w833695 : ∀ a, f a ∈ W → f a = 0)
    (c : Commute s f) : ∃ P : K[X], s = aeval f P := by
  obtain ⟨v, w573381⟩ := exists_ker_toSpanSingleton_eq_annihilator K[X] (AEval' f)
  obtain ⟨v, rfl⟩ := (AEval'.of f).surjective v
  have cm : ∀ (P Q : K[X]) a, aeval f P (aeval f Q a) = aeval f (P * Q) a := fun P Q a => by rw [map_mul]; rfl
  have w766565 : ∀ (P : K[X]) a, aeval f P (f a) = f (aeval f P a) := fun P a => by
    have := (cm P X a).trans (mul_comm X P ▸ (cm X P a).symm)
    rwa [aeval_X] at this
  let φ := (LinearMap.applyₗ (f v) ∘ₗ (aeval f).toLinearMap).domRestrict (degreeLT K ((minpoly K f).natDegree - 1))
  have i : Function.Injective φ := (injective_iff_map_eq_zero _).2 fun P e => Subtype.ext (by_contra fun z => by
    have : P.1 * X ∈ RingHom.ker (aeval f) := by
      rw [← AEval.annihilator_eq_ker_aeval (M := V), ← w573381, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← AEval.of_aeval_smul,
        End.smul_def, ← cm, aeval_X]
      exact (congrArg _ e).trans (map_zero _)
    have := natDegree_le_of_dvd (minpoly.dvd K f this) (mul_ne_zero z X_ne_zero)
    have := (natDegree_lt_iff_degree_lt z).2 (mem_degreeLT.1 P.2)
    rw [natDegree_mul_X z] at *
    omega)
  have r1 := LinearMap.finrank_range_of_inj i
  rw [(degreeLTEquiv K _).finrank_eq, finrank_fin_fun] at r1
  have r2 := f.finrank_range_add_finrank_ker
  have l1 : W ≤ LinearMap.ker f := fun a m => (hW a m).1
  have w079641 : LinearMap.range φ ≤ LinearMap.range f := by rintro _ ⟨P, rfl⟩; exact ⟨_, (w766565 P v).symm⟩
  have := Submodule.finrank_mono l1
  have := Submodule.finrank_mono w079641
  replace l1 := Submodule.eq_of_le_of_finrank_le l1 (by omega)
  replace w079641 : ∀ a, ∃ P : K[X], aeval f P (f v) = f a := fun a =>
    let ⟨P, e⟩ := (Submodule.eq_of_le_of_finrank_le w079641 (by omega)).ge ⟨a, rfl⟩; ⟨P, e⟩
  obtain ⟨a, ha⟩ : f v ∈ LinearMap.range (f * f) := by
    have := (f * f).finrank_range_add_finrank_ker
    have := Submodule.finrank_mono (show LinearMap.ker (f * f) ≤ LinearMap.ker f from fun a m => w833695 a (l1.ge m))
    exact (Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range f f) (show _ ≤ finrank K (LinearMap.range (f * f)) by omega)).ge ⟨v, rfl⟩
  obtain ⟨R, hR⟩ := w079641 a
  obtain ⟨P, hP⟩ := w079641 (s v)
  refine ⟨P * (X * R) + (1 - X * R), LinearMap.ext fun b => ?_⟩
  obtain ⟨Q, hQ⟩ := w079641 b
  obtain ⟨Q', hQ'⟩ := w079641 (aeval f R b)
  have e1 : b - f (aeval f R b) ∈ W := l1.ge (by
    rw [LinearMap.mem_ker, map_sub, ← w766565 R b, ← hQ, cm, mul_comm, ← cm, hR, ← w766565, ← ha]; exact sub_self _)
  have e2 := (hW _ e1).2
  have cs : ∀ (P : K[X]) a, s (aeval f P a) = aeval f P (s a) := fun P a => congrArg (· a) (show Commute s (aeval f P) from by
    rw [aeval_eq_sum_range]; exact Commute.sum_right _ _ _ fun i _ => (c.pow_right i).smul_right _).eq
  rw [map_add, map_sub, map_one, LinearMap.add_apply, LinearMap.sub_apply, ← cm, ← cm, aeval_X, End.one_apply, ← e2, map_sub, ← hQ', cs,
    show s (f v) = f (s v) from congrArg (· v) c.eq, ← hP, cm, cm, mul_comm, add_sub_cancel]

theorem w502884 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {M : ℤ} (h : M ≠ 0) : ∃ P X Y X' Y' : Matrix (Fin n) (Fin n) ℤ,
    P = B * X + M • Y ∧ B = P * X' ∧ M • 1 = P * Y' := by
  let φ := B.mulVecLin.coprod (M • LinearMap.id)
  have m : ∀ v, M • v ∈ LinearMap.range φ := fun v => ⟨(0, v), by simp [φ]⟩
  have b := finBasisOfFinrankEq ℤ (LinearMap.range φ) (n := n) (((Submodule.finrank_le _).antisymm (LinearMap.finrank_le_finrank_of_injective
    (f := (M • LinearMap.id).codRestrict _ m) fun _ _ e => smul_right_injective _ h (congrArg Subtype.val e))).trans (finrank_fin_fun ℤ))
  choose x hx using fun j => (b j).2
  have k : ∀ Z : Matrix (Fin n) (Fin n) ℤ, (∀ j, Zᵀ j ∈ LinearMap.range φ) → ∃ X', Z = (of fun i j => (b j).1 i) * X' := fun Z z =>
    ⟨of fun i j => b.repr ⟨_, z j⟩ i, Matrix.ext fun i j => by
      have := congrArg (fun v => v.1 i) (b.sum_repr ⟨_, z j⟩)
      simp only [Submodule.coe_sum, Finset.sum_apply] at this
      exact this.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
  obtain ⟨X', e1⟩ := k B fun j => ⟨(Pi.single j 1, 0), by simp [φ]; rfl⟩
  obtain ⟨Y', e2⟩ := k (M • 1) fun j => m _
  exact ⟨_, of fun i j => (x j).1 i, of fun i j => (x j).2 i, X', Y', Matrix.ext fun i j => (congrFun (hx j) i).symm, e1, e2⟩
theorem w780783 {S A : Type} [CommRing S] [Ring A] [Algebra S A] {N ε : S} {a a' P E X Y X' Y' : A} (h : ε * N = 1) (e : a' * a = 1)
    (e1 : P = (N • a + N ^ 2 • E) * X + N ^ 2 • Y) (e2 : N • a + N ^ 2 • E = P * X') (w694113 : ε • Y' * ε • P = 1) :
    a' * ε • P = X + N • a' * (E * X + Y) ∧ ε • Y' * a = X' - Y' * E := by
  have h2 : ε * N ^ 2 = N := by rw [pow_two, ← mul_assoc, h, one_mul]
  refine ⟨by simp only [e1, mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h, h2, one_smul, ← mul_assoc, e, one_mul,
    add_assoc], ?_⟩
  rw [← one_mul X', ← w694113, mul_assoc, smul_mul_assoc ε P, ← e2]
  simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h, h2, one_smul, mul_comm N ε, add_sub_cancel_right]

end w581521.w710869
