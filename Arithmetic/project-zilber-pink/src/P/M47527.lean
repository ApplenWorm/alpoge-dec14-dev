import P.M97442
import P.M95035
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w882884.w915899
open Matrix w581521.w397618 w581521.w243304 w581521.L
open w933418 (v921748 w940399 Eqv w524132 w277309 v083616 v159054 v261831)

section
variable {P Q : ∀ p, v921748 p → Prop} {p : ℕ} {v : v921748 p} {a x : ℂ}
theorem w157990 (h : v783488 P) (k : ∀ p v, p.Prime → P p v → Q p v) : v783488 Q :=
  let ⟨K, f, N, a, b⟩ := h; ⟨K, f, N, a, fun p c d V l l' s => k p _ c (b p c d V l l' s)⟩
theorem w531484 (h : v783488 P) (k : v783488 Q) : v783488 fun p v => P p v ∧ Q p v :=
  let ⟨K, _, M, a, b⟩ := h; let ⟨K', _, N, c, d⟩ := k
  ⟨K ⊔ K', inferInstance, M * N, Nat.mul_pos a c, fun p i j V l l' s =>
    ⟨b p i (mt (·.mul_right N) j) V l l' fun x m => s x (le_sup_left (a := K) m),
      d p i (mt (·.mul_left M) j) V l l' fun x m => s x (le_sup_right (b := K') m)⟩⟩
theorem w809396 (h : w119390 P) : v783488 P := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p c d V l l' _ => a.2 p c d V l l'⟩⟩
theorem w550606 (N : ℕ) : v783488 fun p _ => N < p :=
  w809396 ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem w373280 (K : w559729) (f : FiniteDimensional ℚ K) : v783488 fun p v => w565168 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem w748473 {ι : Type} [Finite ι] {P : ι → ∀ p, v921748 p → Prop} (h : ∀ i, v783488 (P i)) : v783488 fun p v => ∀ i, P i p v := by
  have k : ∀ s : Finset ι, v783488 fun p v => ∀ i ∈ s, P i p v := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact w157990 (w550606 0) fun _ _ _ _ _ m => absurd m (Finset.notMem_empty _)
    | cons i s _ e => exact w157990 (w531484 (h i) e) fun _ _ _ a => (Finset.forall_mem_cons _ _).2 a
  have := Fintype.ofFinite ι
  exact w157990 (k .univ) fun _ _ _ a i => a i (Finset.mem_univ i)
theorem w389279 (h : x ∈ v.V) : v.V.valuation x ≤ 1 := (v.V.valuation_le_one_iff x).2 h
theorem w586507 (h : v.V.valuation x ≤ 1) : x ∈ v.V := (v.V.valuation_le_one_iff x).1 h
theorem w942729 (h : x ∈ v.V) (k : v.V.valuation a < 1) : v.V.valuation (a * x) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' (w389279 h)).trans_lt k
theorem w377413 (hp : p.Prime) {k : ℤ} (h : v.V.valuation k < 1) : (p : ℤ) ∣ k := by_contra fun n => by
  obtain ⟨s, t, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 n
  have := v.V.valuation.map_add_lt (w942729 (intCast_mem _ s) v.lt) (w942729 (intCast_mem _ t) h)
  rw [show (p : ℂ) * s + k * t = 1 by exact_mod_cast (by linear_combination e : (p : ℤ) * s + k * t = 1), map_one] at this
  exact lt_irrefl _ this
theorem w925854 (hp : p.Prime) {k : ℤ} (h : ¬ (p : ℤ) ∣ k) : v.V.valuation k = 1 :=
  (w389279 (intCast_mem _ k)).eq_of_not_lt (mt (w377413 hp) h)
theorem w388324 (h : IsAlgebraic ℚ a) : v783488 fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine w809396 ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := w389279 (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, w925854 a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact w586507 this
theorem w131375 (h : IsAlgebraic ℚ a) (n : a ≠ 0) : v783488 fun _ v => v.V.valuation a = 1 :=
  w157990 (w531484 (w388324 h) (w388324 h.inv)) fun _ v _ k => (w389279 k.1).eq_of_not_lt fun l => by
    have := w942729 k.2 l
    rw [mul_inv_cancel₀ n, map_one] at this
    exact lt_irrefl _ this

def w254209 (v : v921748 p) : Subring ℂ where
  carrier := {x | ∃ k : ℤ, ∃ y ∈ v.V, x = k + p * y}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  one_mem' := ⟨1, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k + k', y + y', add_mem m m', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨k, y, m, rfl⟩
    exact ⟨-k, -y, neg_mem m, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k * k', k * y' + y * (k' + p * y'), add_mem (mul_mem (intCast_mem _ k) m')
      (mul_mem m (add_mem (intCast_mem _ k') (mul_mem (natCast_mem _ p) m'))), by push_cast; ring⟩
theorem w454151 : w254209 v ≤ v.V.toSubring := by
  rintro _ ⟨k, y, m, rfl⟩
  exact add_mem (intCast_mem v.V k) (mul_mem (natCast_mem v.V p) m)
theorem w827025 (hp : p.Prime) (h : x ∈ w254209 v) (l : v.V.valuation x < 1) : ∃ y ∈ v.V, x = p * y := by
  obtain ⟨k, y, m, rfl⟩ := h
  obtain ⟨j, rfl⟩ := w377413 (v := v) (k := k) hp (by simpa using v.V.valuation.map_sub_lt l (w942729 m v.lt))
  exact ⟨j + y, add_mem (intCast_mem _ j) m, by push_cast; ring⟩
theorem w617407 (hp : p.Prime) (h : x ∈ w254209 v) (l : v.V.valuation x = 1) : x⁻¹ ∈ w254209 v := by
  have n : x ≠ 0 := fun e => by simp [e] at l
  obtain ⟨k, y, m, e⟩ := h
  obtain ⟨s, t, b⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (show ¬ _ ∣ k by
    rintro ⟨j, rfl⟩
    refine (w942729 (add_mem (intCast_mem _ j) m) v.lt).ne (Eq.trans (congrArg _ ?_) l)
    rw [e]; push_cast; ring)
  have b' : (s : ℂ) * p + t * k = 1 := by exact_mod_cast b
  refine ⟨t, x⁻¹ * (s - t * y), mul_mem (w586507 (by simp [l])) (sub_mem (intCast_mem _ s) (mul_mem (intCast_mem _ t) m)), ?_⟩
  field_simp
  linear_combination -b' - t * e
theorem w620971 (a : v.V) : IsLocalRing.residue v.V a = 0 ↔ v.V.valuation (a : ℂ) < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (v.V.valuation_lt_one_iff a)
theorem w532367 (hp : p.Prime) : CharP (IsLocalRing.ResidueField v.V) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue v.V) p).symm.trans ((w620971 _).2 v.lt))
open Polynomial in
theorem v709014 (n : ℕ) : ∀ f : ℤ[X], f.natDegree = n → f ≠ 0 → aeval a f = 0 → ∃ g : ℤ[X], aeval a g = 0 ∧ aeval a g.derivative ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f d w085608 z
  by_cases e : aeval a f.derivative = 0
  · have k : f.natDegree ≠ 0 := fun k => by
      rw [eq_C_of_natDegree_eq_zero k] at z w085608
      exact w085608 (by simpa using z)
    exact ih _ (d ▸ natDegree_derivative_lt k) _ rfl (mt derivative_eq_zero.1 k) e
  · exact ⟨f, z, e⟩
open Polynomial IntermediateField in
theorem w946110 (h : IsAlgebraic ℚ a) : v783488 fun _ v => a ∈ w254209 v := by
  obtain ⟨f, w085608, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  obtain ⟨g, z, n⟩ := v709014 _ f rfl w085608 z
  have al : IsAlgebraic ℚ (aeval a g.derivative) := mem_algebraicClosure_iff.1 (by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => zsmul_mem (pow_mem (mem_algebraicClosure_iff.2 h) i) _)
  refine w157990 (w531484 (w373280 ℚ⟮a⟯ (adjoin.finiteDimensional h.isIntegral)) (w531484 (w388324 h) (w131375 al n))) fun p v hp ⟨s, m, u⟩ => ?_
  have := Fact.mk hp
  have := w532367 (v := v) hp
  obtain ⟨k, e⟩ := (bot_le (a := (ZMod.castHom (dvd_refl p) _).fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ p
    (x := IsLocalRing.residue v.V ⟨a, m⟩)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, w620971]; exact s a (mem_adjoin_simple_self ℚ a) m))
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  rw [map_intCast, ← map_intCast (IsLocalRing.residue v.V), ← sub_eq_zero, ← map_sub, w620971] at e
  obtain ⟨κ, b⟩ := (g.map (algebraMap ℤ v.V)).binomExpansion ⟨a, m⟩ (k - ⟨a, m⟩)
  have b' := congrArg (v.V.subtype.toIntAlgHom) b
  simp only [derivative_map, eval_map_algebraMap, add_sub_cancel, map_add, map_mul, map_pow, ← aeval_algHom_apply, map_intCast, map_sub] at b'
  change _ = aeval a g + aeval a (derivative g) * (k - a) + κ * (k - a) ^ 2 at b'
  change v.V.valuation (k - a) < 1 at e
  rw [z, show aeval (k : ℂ) g = (eval k g : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval k g] at b'
  have w : v.V.valuation (aeval a (derivative g) + (k - a) * κ) = 1 :=
    (v.V.valuation.map_add_eq_of_lt_left (u ▸ w942729 κ.2 e)).trans u
  obtain ⟨j, c⟩ := w377413 (v := v) (k := eval k g) hp (by
    refine Eq.trans_lt (congrArg _ ?_) (w942729 (w586507 w.le) e)
    rw [b']; ring)
  have n' : aeval a (derivative g) + (k - a) * κ ≠ 0 := fun e => by simp [e] at w
  refine ⟨k, -(j * (aeval a (derivative g) + (k - a) * κ)⁻¹), neg_mem (mul_mem (intCast_mem _ j) (w586507 (by simp [w]))), ?_⟩
  rw [c] at b'
  push_cast at b'
  field_simp
  linear_combination b'
end

section
variable {A : Type} [CommRing A] {S : Subring A} {l m o : Type} {n : ℕ}
def v327689 (S : Subring A) (M : Matrix l m A) : Prop := ∀ i j, M i j ∈ S
def w493594 (S : Subring A) (x : l → A) : Prop := ∀ i, x i ∈ S
variable {M M' : Matrix l m A} {x : m → A}
theorem v327689.add (h : v327689 S M) (k : v327689 S M') : v327689 S (M + M') := fun i j => add_mem (h i j) (k i j)
theorem v327689.v121055 (h : v327689 S M) (k : v327689 S M') : v327689 S (M - M') := fun i j => sub_mem (h i j) (k i j)
theorem v327689.smul (h : v327689 S M) {t : A} (k : t ∈ S) : v327689 S (t • M) := fun i j => mul_mem k (h i j)
theorem v327689.le {S' : Subring A} (h : v327689 S M) (k : S ≤ S') : v327689 S' M := fun i j => k (h i j)
theorem v327689.ad {L : w148367 n} {x : Fin n → A} (h : w493594 S x) : v327689 S (ad L A x) := fun i j => by
  rw [w581521.ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
variable [Fintype m]
theorem v327689.mul {N : Matrix m o A} (h : v327689 S M) (k : v327689 S N) : v327689 S (M * N) := fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem v327689.v821038 (h : v327689 S M) (k : w493594 S x) : w493594 S (M *ᵥ x) := fun i => sum_mem fun a _ => mul_mem (h i a) (k a)
variable [DecidableEq m] {M : Matrix m m A}
omit [Fintype m] in
theorem v327689.v122109 : v327689 S (1 : Matrix m m A) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem v327689.det (h : v327689 S M) : M.det ∈ S := by
  rw [det_apply']; exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
theorem v327689.w333840 (h : v327689 S M) {t : A} (k : t ∈ S) (e : t * M.det = 1) (b : w493594 S (M *ᵥ x)) : w493594 S x := fun i => by
  have : x = t • cramer M (M *ᵥ x) := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_smul, e, one_mulVec, one_smul]
  rw [this]
  refine mul_mem k (v327689.det fun a c => ?_)
  rw [updateCol_apply]; split_ifs; exacts [b a, h a c]
end

theorem v738330 {ι Y : Type} [Fintype ι] (μ : Y → ι → ℚ) : ∃ (J : Type) (_ : Fintype J) (a : J → Y) (Λ : Matrix J ι ℚ),
    ∀ y, μ y = ∑ j, (Λ *ᵥ μ y) j • μ (a j) := by
  classical
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ (Set.range μ)
  have := i.finite
  have := Fintype.ofFinite b
  choose a ha using fun j : b => s j.2
  obtain ⟨g, k⟩ := (Fintype.linearCombination ℚ (Subtype.val : b → _)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c e => funext (Fintype.linearIndependent_iff.1 i c e))
  refine ⟨b, inferInstance, a, LinearMap.toMatrix' g, fun y => ?_⟩
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ (v := (Subtype.val : b → _)) (x := μ y)).1 (by
    rw [Subtype.range_val, e]; exact Submodule.subset_span ⟨y, rfl⟩)
  rw [LinearMap.toMatrix'_mulVec, show g (μ y) = c from h ▸ LinearMap.congr_fun k c]
  simp only [ha, h]
theorem w698299 {n : ℕ} (T q Y r : w427199 n ℂ) : ∃ c : (Fin n → Fin n × Fin n) → ℂ, ∀ B : w427199 n ℂ,
    (T * B * q + Y * B * r).det = ∑ f, c f * ∏ i, B (f i).1 (f i).2 := by
  refine ⟨fun f => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ i, (T (σ i) (f i).1 * q (f i).2 i + Y (σ i) (f i).1 * r (f i).2 i), fun B => ?_⟩
  have e : ∀ a b, (T * B * q + Y * B * r) a b = ∑ t : Fin n × Fin n, (T a t.1 * q t.2 b + Y a t.1 * r t.2 b) * B t.1 t.2 := fun a b => by
    simp only [Matrix.add_apply, mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [det_apply', e]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm
theorem v655071 {F J : Type} [Field F] [Fintype J] (S : Finset F) {k d : ℕ} (Q : J → MvPolynomial (Fin k) F) (h : ∀ j, Q j ≠ 0)
    (b : ∀ j, (Q j).totalDegree ≤ d) (c : Fintype.card J * d < S.card) : ∃ Z : Finset (Option J × (Fin k → F)), Z.card < 2 * S.card ^ k ∧
      ∀ u, (∀ i, u i ∈ S) → (none, u) ∈ Z ∧ ∀ j, MvPolynomial.eval u (Q j) = 0 → (some j, u) ∈ Z := by
  classical
  have s0 : 0 < S.card := (Nat.zero_le _).trans_lt c
  let N := fun j => (Fintype.piFinset fun _ : Fin k => S).filter fun f => MvPolynomial.eval f (Q j) = 0
  have e : ∀ j, (N j).card * S.card ≤ d * S.card ^ k := fun j => by
    have := MvPolynomial.schwartz_zippel_totalDegree (h j) S
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul_right _ (b j))
  refine ⟨(Fintype.piFinset fun _ => S).image (none, ·) ∪ Finset.univ.biUnion fun j => (N j).image (some j, ·), ?_, fun u m =>
    ⟨by simp [m], fun j z => by simp [N, m, z]⟩⟩
  refine ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))).trans_lt ?_
  rw [Fintype.card_piFinset_const, two_mul, add_lt_add_iff_left]
  refine lt_of_mul_lt_mul_right (a := S.card) ?_ s0.le
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => e j).trans_lt ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm (_ ^ k)]
  exact mul_lt_mul_of_pos_right c (by positivity)

section
variable {D : w063846} {p d d' M n : ℕ} {α β : w427199 D.n ℚ} {v : v921748 p}
theorem w418333 (A B : w427199 n ℤ) : w277309 (A * B) = w277309 A * w277309 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w086039 : w277309 (1 : w427199 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem w096662 : Function.Injective (w277309 : w427199 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem w728465 (α β : w427199 n ℚ) : v083616 (α * β) = v083616 α * v083616 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w501138 : v083616 (1 : w427199 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem w354353 (α β : w427199 D.n ℚ) (y) : v159054 (α * β) y = v159054 α (v159054 β y) := (congrArg (· *ᵥ y) (w932100 α β)).trans (mulVec_mulVec ..).symm
theorem w221738 (y) : v159054 (1 : w427199 D.n ℚ) y = y := (congrArg (· *ᵥ y) w261683).trans (one_mulVec y)
theorem w110854 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨L.w954675.mul h.1 h'.1, fun y a => Set.mem_of_eq_of_mem (w354353 α β y) (h.2 _ (h'.2 y a))⟩
theorem w616951 : D.Hom D 1 := ⟨fun x => by simp, fun y a => Set.mem_of_eq_of_mem (w221738 y) a⟩
theorem w912447 {α : w427199 n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, w277309 A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem w991203 : w940399 D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, w277309 A = (d : ℚ) • α) ∧
    ∃ A, w277309 A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨w912447.2 h4 i j, w912447.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, w912447.1 fun i j => (h4 i j).1, w912447.1 fun i j => (h4 j i).2⟩
theorem w518282 (h : w940399 D D d α) : α * α⁻¹ = 1 := (w991203.1 h).2.1
theorem w840396 (h : w940399 D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (w518282 h)
theorem w657196 (h : w940399 D D d α) : α⁻¹⁻¹ = α := inv_eq_right_inv (w840396 h)
theorem w991288 (h : w940399 D D d α) : w940399 D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w991203.1 h
  exact ⟨h0, h3, _, h2, h1, w840396 h, fun i j => ⟨w912447.2 h5 i j, w912447.2 h4 j i⟩⟩
theorem w138600 (h : w940399 D D d α) (h' : w940399 D D d' β) : w940399 D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := w991203.1 h
  obtain ⟨w586492, g1, g2, w731638, ⟨A', w969539⟩, B', w120277⟩ := w991203.1 h'
  rw [w991203, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 w586492, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], w110854 h2 g2, w110854 w731638 h3,
    ⟨A * A', by rw [w418333, h4, w969539, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [w418333, h5, w120277, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem w089934 (h : 0 < d) : w940399 D D d 1 := ⟨h, w616951, 1, w616951, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem w233892 (h : w940399 D D d α) : v083616 α * v083616 α⁻¹ = 1 := by rw [← w728465, w518282 h, w501138]
theorem w625542 (h : w940399 D D d α) : v083616 α⁻¹ * v083616 α = 1 := by rw [← w728465, w840396 h, w501138]
theorem w887630 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v159054 (w277309 γ.1) y = v089970 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem w600122 {L : w148367 n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : w295602 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
theorem w329596 (h : w940399 D D d α) {A B : w427199 D.n ℤ} (e : w277309 A = α) (e' : w277309 B = α⁻¹) : ∃ γ, w323984 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 h
  have i : A * B = 1 := w096662 (by rw [w418333, e, e', h1, w086039])
  let γ : w473129 D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, v089970 γ y = v159054 α y := fun y => e ▸ (w887630 γ y).symm
  have z : ∀ x, w277309 (ad D.L ℤ x) = ad D.L ℚ (w684624 x) := w600122 (Int.castRingHom ℚ)
  refine ⟨γ, ⟨fun x => w096662 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((w354353 _ _ y).symm.trans (by rw [h1, w221738]))⟩⟩, rfl⟩
  rw [w418333, w418333, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem w320326 (h : w940399 D D d α) : L.w954675 D.L (v083616 α) := fun x => by
  have e : ∀ i, v083616 α * w447472 D.L ℂ (Pi.single i 1) = w447472 D.L ℂ (v083616 α *ᵥ Pi.single i 1) * v083616 α := fun i => by
    have := congrArg v083616 (h.2.1.1 (Pi.single i 1))
    rw [w728465, w728465] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (w600122 (Rat.castHom ℂ) _).symm)).trans
      (this.trans (congrArg (· * v083616 α) ((w600122 (Rat.castHom ℂ) _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    · simp
  rw [w945512, w945512, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem w124005 (α : w427199 D.n ℚ) (y) : v337716 (v159054 α y) = v083616 α *ᵥ v337716 y :=
  (w801708 _ y).trans (congrArg (· *ᵥ v337716 y) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
theorem w717904 (hp : p.Prime) (c : d.Coprime p) (h : w940399 D D d α) : v327689 (w254209 v) (v083616 α) := fun i j => by
  obtain ⟨d0, -, -, -, ⟨A, e⟩, -⟩ := w991203.1 h
  have k := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  have := mul_mem (w617407 hp (intCast_mem (w254209 v) (d : ℤ)) (w925854 hp (mt Int.natCast_dvd_natCast.1
    (hp.coprime_iff_not_dvd.1 c.symm)))) (intCast_mem _ (A i j))
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at k
  rwa [k, Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d0.ne')] at this
theorem w110703 (hp : p.Prime) {α : w427199 n ℚ} (h : v327689 v.V.toSubring (v083616 α)) (k : ℕ) : (∃ A, w277309 A = (p ^ k : ℚ) • α) → ∃ A, w277309 A = α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro ⟨A, e⟩
    have : ∀ i j, (p : ℤ) ∣ A i j := fun i j => w377413 (v := v) hp (by
      refine Eq.trans_lt (congrArg _ ?_) (w942729 (mul_mem (pow_mem (natCast_mem _ p) k) (h i j)) v.lt)
      simpa [pow_succ', mul_assoc] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))
    choose B b using this
    refine ih ⟨of B, Matrix.ext fun i j => mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) ?_⟩
    simpa [pow_succ', mul_assoc, b] using congrFun₂ e i j
theorem w151568 (c : M.Coprime p) {A B : w427199 n ℤ} (h : Eqv p M (w277309 A) (w277309 B)) : w217210 M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := h
  refine (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  have := congrFun₂ e i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at this ⊢
  exact_mod_cast this
theorem w136838 {α β : w427199 n ℚ} (h : Eqv p M α β) : Eqv p M β α :=
  let ⟨k, A, e⟩ := h; ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (map_neg (Int.castRingHom ℚ).mapMatrix A).symm⟩
theorem w693582 (k : ℤ) (A : w427199 n ℤ) : w277309 (k • A) = (k : ℚ) • w277309 A := Matrix.ext fun i j => Int.cast_mul k (A i j)
theorem w104452 {α β γ : w427199 n ℚ} (h : Eqv p M α β) (h' : Eqv p M β γ) : Eqv p M α γ :=
  let ⟨k, A, e⟩ := h; let ⟨k', A', e'⟩ := h'
  ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A', by
    rw [show w277309 (_ + _) = w277309 _ + w277309 _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, w693582, w693582]
    push_cast
    linear_combination (norm := module) (p : ℚ) ^ k' • e + (p : ℚ) ^ k • e'⟩
theorem w039007 {α β γ : w427199 n ℚ} {j : ℕ} (g : ∃ A, w277309 A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (γ * α) (γ * β) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨j + k, B * A, by rw [w418333, b, ← mul_smul_comm, ← e, smul_mul_smul_comm, mul_sub, pow_add, Nat.cast_pow]⟩
theorem w742393 {α β γ : w427199 n ℚ} {j : ℕ} (g : ∃ A, w277309 A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (α * γ) (β * γ) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨k + j, A * B, by rw [w418333, b, ← smul_mul_assoc, ← e, smul_mul_smul_comm, sub_mul, pow_add, Nat.cast_pow]⟩
theorem w196704 {α β : w427199 n ℚ} {N : ℕ} (d : N ∣ M) (h : Eqv p M α β) : Eqv p N α β :=
  let ⟨k, A, e⟩ := h; let ⟨c, b⟩ := d
  ⟨k, (c : ℤ) • A, by rw [e, w693582, smul_smul, b]; push_cast; rfl⟩
theorem w728312 (hp : p.Prime) (c : M.Coprime p) {j j' : ℕ} (h : w940399 D D (p ^ j) α) (h' : w940399 D D (p ^ j') β) (e : Eqv p M α β)
    (m : v327689 v.V.toSubring (v083616 (α⁻¹ * β))) (m' : v327689 v.V.toSubring (v083616 (β⁻¹ * α))) : ∃ γ ∈ D.w499190 M, β = α * w277309 γ.1 := by
  have k := w138600 (w991288 h) h'
  obtain ⟨-, -, -, -, a, b⟩ := w991203.1 k
  rw [← pow_add, Nat.cast_pow] at a b
  obtain ⟨A, a⟩ := w110703 hp m _ a
  obtain ⟨B, b⟩ := w110703 hp (by rwa [Matrix.mul_inv_rev, w657196 h]) _ b
  obtain ⟨γ, g, rfl⟩ := w329596 k a b
  refine ⟨γ, Subgroup.subset_closure ⟨g, w151568 c ?_⟩, by rw [a, ← mul_assoc, w518282 h, one_mul]⟩
  rw [a, w086039, ← w840396 h]
  exact w039007 (w991203.1 h).2.2.2.2.2 (w136838 e)
theorem w048594 (hp : p.Prime) {j : ℕ} (h : w940399 D D (p ^ j) α) (k : v327689 v.V.toSubring ((p : ℂ) • v083616 α)) : ∃ A, w277309 A = (p : ℚ) • α :=
  let ⟨A, e⟩ := (w991203.1 h).2.2.2.2.1
  w110703 hp (fun i j => by simpa using k i j) j ⟨(p : ℤ) • A, by rw [w693582, e, smul_comm]; push_cast; rfl⟩
theorem w942833 {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : v327689 w340002.toSubalgebra.toSubring A) : v783488 fun _ v => v327689 (w254209 v) A :=
  w748473 fun i => w748473 fun j => w946110 (mem_algebraicClosure_iff.1 (h i j))
theorem w614842 {l m : Type} (A : Matrix l m ℚ) : v327689 w340002.toSubalgebra.toSubring (A.map Rat.cast) := fun _ _ => SubfieldClass.ratCast_mem w340002 _
end

end w581521.w882884.w915899
