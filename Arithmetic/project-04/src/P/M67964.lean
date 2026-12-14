import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w803620.w186228.w254209
open Polynomial Set Filter

section w455305
variable {R B : Type} [CommRing R] [CommRing B] {n : ℕ}
def w455305 (c : Fin n → R) : R[X] := X ^ n + ∑ l, C (c l) * X ^ (l : ℕ)
def v994369 (c : Fin n → R) (x : R) : R := x ^ n + ∑ l, c l * x ^ (l : ℕ)
def v357555 (c : Fin n → R) (x : R) : R := n * x ^ (n - 1) + ∑ l, c l * (((l : ℕ) : R) * x ^ ((l : ℕ) - 1))
theorem w571955 (f : R →+* B) (c : Fin n → R) (x : R) : f (v994369 c x) = v994369 (f ∘ c) (f x) := by simp [v994369, map_sum]
theorem w409665 (f : R →+* B) (c : Fin n → R) (x : R) : f (v357555 c x) = v357555 (f ∘ c) (f x) := by simp [v357555, map_sum]
theorem w547743 {Z : Subring R} {c : Fin n → R} {x : R} (h : ∀ l, c l ∈ Z) (m : x ∈ Z) : v994369 c x ∈ Z :=
  add_mem (pow_mem m _) (sum_mem fun l _ => mul_mem (h l) (pow_mem m _))
theorem w049706 {Z : Subring R} {c : Fin n → R} {x : R} (h : ∀ l, c l ∈ Z) (m : x ∈ Z) : v357555 c x ∈ Z :=
  add_mem (mul_mem (natCast_mem Z _) (pow_mem m _)) (sum_mem fun l _ => mul_mem (h l) (mul_mem (natCast_mem Z _) (pow_mem m _)))
theorem w981152 (c : Fin n → R) : (w455305 c).Monic := monic_X_pow_add (degree_sum_fin_lt c)
theorem w447316 [Nontrivial R] (c : Fin n → R) : (w455305 c).natDegree = n := by
  rw [w455305, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c), natDegree_X_pow]
theorem w591386 {μ : R[X]} (h : μ.Monic) : μ = w455305 fun l : Fin μ.natDegree => μ.coeff l :=
  h.as_sum.trans (by rw [w455305, Finset.sum_range])
variable [Algebra R B]
theorem w018902 (c : Fin n → R) (x : B) : aeval x (w455305 c) = v994369 (algebraMap R B ∘ c) x := by simp [w455305, v994369, map_sum]
theorem w053845 (c : Fin n → R) (x : B) : aeval x (w455305 c).derivative = v357555 (algebraMap R B ∘ c) x := by
  simp [w455305, v357555, map_sum, derivative_X_pow]

theorem v294300 {T : Type} [CommRing T] [Algebra R T] {p : ℕ} (hp : p.Prime) (p0 : (p : B) = 0) {x : B} {c : R} (hc : algebraMap R B c = x ^ p)
    {μ : R[X]} (h0 : aeval x μ = 0) (h1 : IsUnit (aeval x μ.derivative)) (l r : B →ₐ[R] T) : l x = r x := by
  nontriviality T
  have := Fact.mk hp
  have : CharP T p := (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast l, p0, map_zero])
  have nil : IsNilpotent (l x - r x) := ⟨p, by rw [sub_pow_char, ← map_pow, ← map_pow, ← hc, l.commutes, r.commutes, sub_self]⟩
  obtain ⟨z, e⟩ := (μ.map (algebraMap R T)).binomExpansion (r x) (l x - r x)
  rw [add_sub_cancel, derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap, aeval_algHom_apply,
    aeval_algHom_apply, aeval_algHom_apply, h0, map_zero, map_zero] at e
  obtain ⟨m, hm⟩ := nil
  have u := (show IsNilpotent (z * (l x - r x)) from ⟨m, by rw [mul_pow, hm, mul_zero]⟩).isUnit_add_left_of_commute (h1.map r) (Commute.all _ _)
  exact sub_eq_zero.1 (u.mul_right_eq_zero.1 (by linear_combination -e))
end w455305

theorem v254319 {B : Type} [CommRing B] (R : Subring B) {p n : ℕ} (hp : p.Prime) (p0 : (p : B) = 0) {x v : B} (w555256 : x ^ p ∈ R) {c : Fin n → B}
    (hc : ∀ l, c l ∈ R) (h0 : v994369 c x = 0) (h1 : v * v357555 c x = 1) (vp : v ^ p ∈ R) : x ∈ R := by
  have hi : IsIntegral R x := IsIntegral.of_pow hp.pos (isIntegral_algebraMap (x := (⟨_, w555256⟩ : R)))
  have := Algebra.finite_adjoin_simple_of_isIntegral hi
  let y : Algebra.adjoin R {x} := ⟨x, Algebra.subset_adjoin rfl⟩
  have ev : ∀ q : R[X], ((aeval y q : Algebra.adjoin R {x}) : B) = aeval x q := fun q =>
    (aeval_algHom_apply (Algebra.adjoin R {x}).val y q).symm
  let μ := w455305 fun l => (⟨c l, hc l⟩ : R)
  have u : IsUnit (aeval y μ.derivative) := by
    refine IsUnit.of_mul_eq_one (algebraMap R _ ⟨_, vp⟩ * aeval y μ.derivative ^ (p - 1)) (Subtype.ext ?_)
    have e : aeval x μ.derivative = v357555 c x := w053845 _ _
    show (aeval y μ.derivative : Algebra.adjoin R {x}).1 * (v ^ p * (aeval y μ.derivative : Algebra.adjoin R {x}).1 ^ (p - 1)) = 1
    rw [ev, e, mul_left_comm, mul_pow_sub_one hp.ne_zero, ← mul_pow, h1, one_pow]
  have e : (Algebra.TensorProduct.includeRight : Algebra.adjoin R {x} →ₐ[R] TensorProduct R (Algebra.adjoin R {x}) (Algebra.adjoin R {x})) =
      Algebra.TensorProduct.includeLeft := AlgHom.ext_of_adjoin_eq_top Algebra.adjoin_adjoin_coe_preimage fun a ha => by
    obtain rfl : a = y := Subtype.ext ha
    exact v294300 hp (Subtype.ext p0) (c := ⟨_, w555256⟩) (Subtype.ext rfl) (μ := μ) (Subtype.ext ((ev _).trans ((w018902 _ _).trans h0))) u _ _
  obtain ⟨a, ha⟩ := (Algebra.isEpi_iff_surjective_algebraMap_of_finite (R := R) (A := Algebra.adjoin R {x})).1
    ((Algebra.isEpi_iff_forall_one_tmul_eq (R := R) (A := Algebra.adjoin R {x})).2 fun a => DFunLike.congr_fun e a) y
  have e' : (a : B) = x := congrArg Subtype.val ha
  exact e' ▸ a.2

section loc
variable {L S : Type} [Field L] [Field S] {B B' : Subring (L × S)}
def v807956 (B : Subring (L × S)) : Subring (L × S) where
  carrier := {x | ∃ q ∈ B, q.2 ≠ 0 ∧ x * q ∈ B}
  mul_mem' := fun ⟨q, a, b, c⟩ ⟨q', a', b', c'⟩ => ⟨q * q', mul_mem a a', mul_ne_zero b b', by rw [mul_mul_mul_comm]; exact mul_mem c c'⟩
  one_mem' := ⟨1, one_mem B, one_ne_zero, by rw [mul_one]; exact one_mem B⟩
  add_mem' := fun ⟨q, a, b, c⟩ ⟨q', a', b', c'⟩ => ⟨q * q', mul_mem a a', mul_ne_zero b b', by
    rw [add_mul, ← mul_assoc, mul_left_comm]; exact add_mem (mul_mem c a') (mul_mem a c')⟩
  zero_mem' := ⟨1, one_mem B, one_ne_zero, by rw [zero_mul]; exact zero_mem B⟩
  neg_mem' := fun ⟨q, a, b, c⟩ => ⟨q, a, b, by rw [neg_mul]; exact neg_mem c⟩
theorem w221294 : ((0 : L), (0 : S)) ∈ B := zero_mem B
theorem w324938 : B ≤ v807956 B := fun x h => ⟨1, one_mem B, one_ne_zero, by rwa [mul_one]⟩
theorem w028530 (h : B ≤ B') : v807956 B ≤ v807956 B' := fun _ ⟨q, a, b, c⟩ => ⟨q, h a, b, h c⟩
theorem w733670 : v807956 (v807956 B) ≤ v807956 B := fun x ⟨q, ⟨s, a, b, c⟩, d, t, a', b', c'⟩ =>
  ⟨q * s * t, mul_mem c a', mul_ne_zero (mul_ne_zero d b) b', by
    rw [show x * (q * s * t) = x * q * t * s by ring]; exact mul_mem c' a⟩
def w265480 (B : Subring (L × S)) : Prop := ∀ x ∈ B, x.1 = 0 → x.2 = 0
theorem w265480.v807956 (g : w265480 B) : w265480 (v807956 B) := fun x ⟨q, _, b, c⟩ z =>
  (mul_eq_zero.1 (g _ c (by rw [Prod.fst_mul, z, zero_mul]))).resolve_right b
theorem w265480.v308409 (g : w265480 B) {d : L × S} (m : d ∈ w254209.v807956 B) (z : d.2 ≠ 0) : ∃ v ∈ w254209.v807956 B, v * d = 1 :=
  have e : (d.1⁻¹, d.2⁻¹) * d = 1 := Prod.ext (inv_mul_cancel₀ fun n => z (g.v807956 d m n)) (inv_mul_cancel₀ z)
  ⟨_, w733670 ⟨d, m, z, e ▸ one_mem _⟩, e⟩

variable {F σ : Type} [Field F] [Algebra F L] [Algebra F S] {U : σ → L × S} {Θ : L × S} {n p : ℕ} {c : Fin n → L × S}
variable (F) in
def w744651 (U : σ → L × S) : Set (L × S) := range (algebraMap F (L × S)) ∪ range U

theorem w230021 (w465623 : AlgebraicIndependent F fun j => (U j).1) : w265480 (Subring.closure (w744651 F U)) := fun x m z => by
  obtain ⟨P, rfl⟩ : x ∈ (MvPolynomial.aeval (R := F) U).range.toSubring := Subring.closure_le.2 (by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    exacts [Subalgebra.algebraMap_mem _ a, ⟨MvPolynomial.X j, MvPolynomial.aeval_X _ _⟩]) m
  obtain rfl := algebraicIndependent_iff.1 w465623 P ((MvPolynomial.comp_aeval_apply U (AlgHom.fst F L S) P).symm.trans z)
  simp

theorem w115076 (w465623 : AlgebraicIndependent F fun j => (U j).1) (E : Subfield L) (hE : ∀ x ∈ w744651 F U, x.1 ∈ E)
    (li : ∀ a : Fin n → L, (∀ l, a l ∈ E) → ∑ l, a l * Θ.1 ^ (l : ℕ) = 0 → ∀ l, a l = 0)
    (hc : ∀ l, c l ∈ v807956 (Subring.closure (w744651 F U))) (h0 : v994369 c Θ = 0) : w265480 (Subring.closure (insert Θ (w744651 F U))) := fun x m z => by
  have g := w230021 w465623
  have b : ∀ x ∈ Subring.closure (w744651 F U), x.1 ∈ E := Subring.closure_le (t := E.toSubring.comap (RingHom.fst L S)).2 hE
  generalize hA : v807956 (Subring.closure (w744651 F U)) = A at hc
  have a1 : ∀ a : A, a.1.1 ∈ E := fun a => by
    obtain ⟨q, s, t, u⟩ := hA.ge a.2
    have := div_mem (b _ u) (b _ s)
    rwa [Prod.fst_mul, mul_div_cancel_right₀ _ fun n => t (g q s n)] at this
  obtain ⟨q, rfl⟩ : x ∈ (aeval (R := A) Θ).range.toSubring := Subring.closure_le.2 (by
    rintro y (rfl | h)
    exacts [⟨X, aeval_X _⟩, Subalgebra.algebraMap_mem _ (⟨y, hA.le (w324938 (Subring.subset_closure h))⟩ : A)]) m
  let μ := w455305 fun l => (⟨c l, hc l⟩ : A)
  have r : aeval Θ μ = 0 := (w018902 _ _).trans h0
  have d := natDegree_modByMonic_lt q (w981152 _ : μ.Monic) fun e : μ = 1 => one_ne_zero ((map_one (aeval Θ)).symm.trans (e ▸ r))
  rw [w447316] at d
  have e : aeval Θ q = ∑ l : Fin n, ((q %ₘ μ).coeff l : L × S) * Θ ^ (l : ℕ) := by
    have s := congrArg (aeval Θ) (modByMonic_add_div q μ)
    rw [map_add, map_mul, r, zero_mul, add_zero] at s
    rw [← s, aeval_eq_sum_range' d, Finset.sum_range]
    rfl
  replace z : (aeval Θ q).1 = 0 := z
  show (aeval Θ q).2 = 0
  rw [e, Prod.fst_sum] at z
  rw [e, Prod.snd_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Prod.snd_mul, g.v807956 _ (hA.ge ((q %ₘ μ).coeff l).2) (li _ (fun l => a1 _) z l), zero_mul]

theorem w944889 [CharP F p] [PerfectField F] (hp : p.Prime) (g : w265480 (Subring.closure (insert Θ (w744651 F U))))
    (hc : ∀ l, c l ∈ v807956 (Subring.closure (w744651 F U))) (h0 : v994369 c Θ = 0) (h1 : (v357555 c Θ).2 ≠ 0) (R : Subring (L × S))
    (r : ∀ h ∈ v807956 (Subring.closure (insert Θ (w744651 F U))), h ^ p ∈ R) (u : ∀ j, U j ∈ R) : v807956 (Subring.closure (insert Θ (w744651 F U))) ≤ R := by
  have := Fact.mk hp
  have s : ∀ x ∈ insert Θ (w744651 F U), x ∈ v807956 (Subring.closure (insert Θ (w744651 F U))) := fun x h => w324938 (Subring.subset_closure h)
  have t : w744651 F U ⊆ R := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨d, rfl⟩ := surjective_frobenius F p a
      rw [frobenius_def, map_pow]
      exact r _ (s _ (.inr (.inl ⟨d, rfl⟩)))
    · exact u j
  have l : ∀ B ≤ Subring.closure (insert Θ (w744651 F U)), B ≤ R → v807956 B ≤ R := fun B a b x ⟨q, m, z, m'⟩ => by
    obtain ⟨v, w573381, e⟩ := g.v308409 (w324938 (a m)) z
    have : x = x * q * q ^ (p - 1) * v ^ p := by
      rw [mul_assoc x, mul_pow_sub_one hp.ne_zero, mul_assoc, ← mul_pow, mul_comm q, e, one_pow, mul_one]
    rw [this]
    exact mul_mem (mul_mem (b m') (pow_mem (b m) _)) (r v w573381)
  have o := Subring.closure_mono (subset_insert Θ (w744651 F U))
  obtain ⟨v, w573381, e⟩ := g.v308409 (w049706 (fun l => w028530 o (hc l)) (s _ (.inl rfl))) h1
  exact l _ le_rfl (Subring.closure_le.2 (insert_subset (v254319 R hp (by rw [← map_natCast (algebraMap F _), CharP.cast_eq_zero, map_zero])
    (r _ (s _ (.inl rfl))) (fun j => l _ o (Subring.closure_le.2 t) (hc j)) h0 e (r v w573381)) t))

theorem w094945 [Fintype σ] [DecidableEq σ] {i : σ} (p0 : 0 < p) {C : L →+ L} {C' : S →+ S} (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ j, (U j).1 ^ (α j).1) = if ∀ j, (α j).1 + 1 = p then 1 else 0) (w976354 : ∀ a b, C' (a ^ p * b) = a * C' b)
    (w186667 : ∀ α : {j // j ≠ i} → Fin p, C' (∏ j, (U j.1).2 ^ (α j).1) = if ∀ j, (α j).1 + 1 = p then 1 else 0)
    (z : (U i).1 ≠ 0) (z' : (U i).2 = 0) (u : ∀ j, U j ∈ B) (h : ∀ R : Subring (L × S), (∀ h ∈ B, h ^ p ∈ R) → (∀ j, U j ∈ R) → B ≤ R)
    (x : L × S) (m : x ∈ B) : ((U i).1 * C (x.1 / (U i).1), C' x.2) ∈ B := by
  have w097175 : ∀ (e : Fin p) (γ : {j // j ≠ i} → Fin p), C ((U i).1 ^ e.1 * ∏ j, (U j.1).1 ^ (γ j).1) =
      if e.1 + 1 = p ∧ ∀ j, (γ j).1 + 1 = p then 1 else 0 := fun e γ => by
    have t := mon fun j => if h : j = i then e else γ ⟨j, h⟩
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, dif_pos rfl, Finset.prod_congr rfl fun j _ => by rw [dif_neg j.2]] at t
    refine t.trans (if_congr ⟨fun a => ⟨by simpa using a i, fun j => by simpa [j.2] using a j.1⟩, fun a j => ?_⟩ rfl rfl)
    split_ifs
    exacts [a.1, a.2 _]
  have m' := Subring.mem_closure_iff.1 (h (Subring.closure ((· ^ p) '' B ∪ range U)) (fun a b => Subring.subset_closure (.inl ⟨a, b, rfl⟩))
    (fun j => Subring.subset_closure (.inr ⟨j, rfl⟩)) m)
  clear m
  induction m' using AddSubgroup.closure_induction with
  | zero => simp [w221294]
  | add a b _ _ s t => simpa [add_div, mul_add] using add_mem s t
  | neg a _ s => simpa [neg_div] using neg_mem s
  | mem x m =>
  have ex : ∃ a ∈ B, ∃ ν : σ → ℕ, x = a ^ p * ∏ j, U j ^ ν j := by
    induction m using Submonoid.closure_induction with
    | one => exact ⟨1, one_mem B, 0, by simp⟩
    | mul a b _ _ s t =>
      obtain ⟨a, s, ν, rfl⟩ := s
      obtain ⟨b, t, ν', rfl⟩ := t
      exact ⟨a * b, mul_mem s t, ν + ν', by simp only [Pi.add_apply, pow_add, mul_pow, Finset.prod_mul_distrib]; ring⟩
    | mem x m =>
      rcases m with ⟨a, s, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨a, s, 0, by simp⟩
      · exact ⟨1, one_mem B, Pi.single j 1, by
          rw [one_pow, one_mul, Finset.prod_eq_single j (fun b _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one]⟩
  obtain ⟨a, s, ν, rfl⟩ := ex
  have sp : a ^ p * ∏ j, U j ^ ν j = (a * ∏ j, U j ^ (ν j / p)) ^ p * (U i ^ (ν i % p) * ∏ j : {j // j ≠ i}, U j.1 ^ (ν j.1 % p)) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun j => U j ^ (ν j % p)) i, mul_pow, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [← pow_mul, ← pow_add, Nat.div_add_mod'])
  have s' := mul_mem s (prod_mem fun j (_ : j ∈ Finset.univ) => pow_mem (u j) (ν j / p))
  rw [sp]
  generalize a * ∏ j, U j ^ (ν j / p) = b at s'
  have k := fun e => w097175 e fun j => ⟨ν j.1 % p, Nat.mod_lt _ p0⟩
  have k' := w186667 fun j => ⟨ν j.1 % p, Nat.mod_lt _ p0⟩
  have lt := Nat.mod_lt (ν i) p0
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd, Prod.fst_prod, Prod.snd_prod, mul_div_assoc, lin, w976354, z'] at k k' ⊢
  generalize ν i % p = e at lt
  generalize ∏ j : {j // j ≠ i}, (U j.1).1 ^ (ν j.1 % p) = y at k ⊢
  cases e with
  | zero =>
    have e : (U i).1 ^ 0 * (y / (U i).1) = (U i).1⁻¹ ^ p * ((U i).1 ^ (p - 1) * y) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0.ne'
      rw [Nat.add_sub_cancel, inv_pow, pow_succ]
      field_simp
    rw [e, lin, k ⟨p - 1, by omega⟩, pow_zero, one_mul, k']
    by_cases q : ∀ j : {j // j ≠ i}, ν j.1 % p + 1 = p
    · rw [if_pos q, if_pos ⟨Nat.sub_add_cancel p0, q⟩, mul_one, mul_one, mul_left_comm, mul_inv_cancel₀ z, mul_one]
      exact s'
    · rw [if_neg q, if_neg fun a => q a.2]
      simp [w221294]
  | succ e =>
    rw [pow_succ, mul_assoc, mul_div_cancel₀ _ z, k ⟨e, by omega⟩, if_neg fun a => lt.ne a.1]
    simp [w221294]

open Submodule in
theorem v761359 (g : w265480 B) (o : ∀ a, algebraMap F (L × S) a ∈ B) {t : L} (z : t ≠ 0) {C : L → L} {C' : S → S}
    (k : ∀ x ∈ B, (t * C (x.1 / t), C' x.2) ∈ B) {α β γ : Type} {a : α → L} {a' : α → S} {b : β → L} {b' : β → S} {d : γ → L} {d' : γ → S}
    (ha : ∀ l, (1 * a l, a' l) ∈ B) (hb : ∀ l, (t * b l, b' l) ∈ B) (hd : ∀ l, (t * d l, d' l) ∈ B) (j : ℕ)
    (h : ∀ x ∈ span F (range a) ^ j * span F (range b), C x ∈ span F (range d)) :
    ∀ y ∈ span F (range a') ^ j * span F (range b'), C' y ∈ span F (range d') := by
  have lc : ∀ {ι : Type} (t : L) (f : ι → L) (f' : ι → S), (∀ l, (t * f l, f' l) ∈ B) → ∀ w : ι →₀ F,
      (t * Finsupp.linearCombination F f w, Finsupp.linearCombination F f' w) ∈ B := fun t f f' h w => by
    induction w using Finsupp.induction_linear with
    | zero => simp [w221294]
    | add v w r s => simpa [mul_add] using add_mem r s
    | single l c => simpa [Algebra.smul_def, mul_left_comm] using mul_mem (o c) (h l)
  have sp : ∀ {ι : Type} (t : L) (f : ι → L) (f' : ι → S), (∀ l, (t * f l, f' l) ∈ B) →
      ∀ y ∈ span F (range f'), ∃ x ∈ span F (range f), (t * x, y) ∈ B := fun t f f' h y m => by
    rw [← Finsupp.range_linearCombination] at m ⊢
    obtain ⟨w, rfl⟩ := m
    exact ⟨_, ⟨w, rfl⟩, lc t f f' h w⟩
  have w222759 : ∀ (t : L) (V V₁ : Submodule F L) (V' V₁' : Submodule F S), (∀ y ∈ V', ∃ x ∈ V, (1 * x, y) ∈ B) → (∀ y ∈ V₁', ∃ x ∈ V₁, (t * x, y) ∈ B) →
      ∀ y ∈ V' * V₁', ∃ x ∈ V * V₁, (t * x, y) ∈ B := fun t V V₁ V' V₁' r s y m => by
    refine Submodule.mul_induction_on m (fun y m y₁ m₁ => ?_) fun _ _ ⟨x, m, e⟩ ⟨x₁, m₁, e₁⟩ => ⟨x + x₁, add_mem m m₁, by simpa [mul_add] using add_mem e e₁⟩
    obtain ⟨x, m, e⟩ := r y m
    obtain ⟨x₁, m₁, e₁⟩ := s y₁ m₁
    exact ⟨x * x₁, mul_mem_mul m m₁, by simpa [mul_left_comm] using mul_mem e e₁⟩
  have w857491 : ∀ j : ℕ, ∀ y ∈ span F (range a') ^ j, ∃ x ∈ span F (range a) ^ j, (1 * x, y) ∈ B := fun j => by
    induction j with
    | zero =>
      rw [_root_.pow_zero, _root_.pow_zero]
      intro y m
      obtain ⟨c, rfl⟩ := mem_one.1 m
      exact ⟨_, algebraMap_mem c, by rw [one_mul]; exact o c⟩
    | succ j ih =>
      rw [_root_.pow_succ, _root_.pow_succ]
      exact w222759 _ _ _ _ _ ih (sp _ _ _ ha)
  intro y m
  obtain ⟨x, m, e⟩ := w222759 _ _ _ _ _ (w857491 j) (sp _ _ _ hb) y m
  have q := k _ e
  have r := h x m
  rw [← Finsupp.range_linearCombination] at r ⊢
  obtain ⟨w, r⟩ := r
  rw [mul_div_cancel_left₀ _ z, ← r] at q
  exact ⟨w, sub_eq_zero.1 (g _ (sub_mem (lc t d d' hd w) q) (sub_self _))⟩
end loc

structure w849040 (𝓕 : Filter ℕ) {A : Type} [CommRing A] {B : ℕ → Type} [∀ p, CommRing (B p)] (r : ∀ p, A → B p) : Prop where
  zero : ∀ p, r p 0 = 0
  one : ∀ p, r p 1 = 1
  add : ∀ a b, ∀ᶠ p in 𝓕, r p (a + b) = r p a + r p b
  mul : ∀ a b, ∀ᶠ p in 𝓕, r p (a * b) = r p a * r p b

namespace w849040
variable {𝓕 : Filter ℕ} {A : Type} [CommRing A] {B : ℕ → Type} [∀ p, CommRing (B p)] {r : ∀ p, A → B p} (h : w849040 𝓕 r)
include h
theorem v480196 (a : A) : ∀ᶠ p in 𝓕, r p (-a) = -r p a := (h.add (-a) a).mono fun p e => by
  rw [neg_add_cancel, h.zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm
def w779923 : Subring (A × ∀ p, B p) where
  carrier := {x | ∀ᶠ p in 𝓕, r p x.1 = x.2 p}
  mul_mem' {a b} s t := by filter_upwards [s, t, h.mul a.1 b.1] with p s t e using e.trans (congrArg₂ _ s t)
  one_mem' := .of_forall h.one
  add_mem' {a b} s t := by filter_upwards [s, t, h.add a.1 b.1] with p s t e using e.trans (congrArg₂ _ s t)
  zero_mem' := .of_forall h.zero
  neg_mem' {a} s := by filter_upwards [s, h.v480196 a.1] with p s e using e.trans (congrArg _ s)
theorem w221971 {n : ℕ} (c : Fin n → A) (x : A) : ∀ᶠ p in 𝓕, r p (v994369 c x) = v994369 (r p ∘ c) (r p x) ∧ r p (v357555 c x) = v357555 (r p ∘ c) (r p x) := by
  have m : ∀ a, (a, fun p => r p a) ∈ h.w779923 := fun a => Eventually.of_forall fun _ => rfl
  filter_upwards [w547743 (fun l => m (c l)) (m x), w049706 (fun l => m (c l)) (m x)] with p s t
  exact ⟨(congrArg _ (w571955 (RingHom.fst A (∀ p, B p)) _ _).symm).trans (s.trans (w571955 ((Pi.evalRingHom B p).comp (RingHom.snd A _)) _ _)),
    (congrArg _ (w409665 (RingHom.fst A (∀ p, B p)) _ _).symm).trans (t.trans (w409665 ((Pi.evalRingHom B p).comp (RingHom.snd A _)) _ _))⟩
theorem w884758 {T : Set A} {x : A} (m : x ∈ Subring.closure T) : ∀ᶠ p in 𝓕, r p x ∈ Subring.closure (r p '' T) := by
  induction m using Subring.closure_induction with
  | mem x m => exact .of_forall fun p => Subring.subset_closure ⟨x, m, rfl⟩
  | zero => exact .of_forall fun p => h.zero p ▸ zero_mem _
  | one => exact .of_forall fun p => h.one p ▸ one_mem _
  | add a b _ _ s t => filter_upwards [s, t, h.add a b] with p s t e using e ▸ add_mem s t
  | neg a _ s => filter_upwards [s, h.v480196 a] with p s e using e ▸ neg_mem s
  | mul a b _ _ s t => filter_upwards [s, t, h.mul a b] with p s t e using e ▸ mul_mem s t
end w849040

variable {𝓕 : Filter ℕ} {L S : Type} [Field L] [Field S] {L' S' : ℕ → Type} [∀ p, Field (L' p)] [∀ p, Field (S' p)]
  {r : ∀ p, L → L' p} {s : ∀ p, S → S' p}
theorem w849040.nz (h : w849040 𝓕 r) {a : L} (z : a ≠ 0) : ∀ᶠ p in 𝓕, r p a ≠ 0 := (h.mul a a⁻¹).mono fun p e => by
  rw [mul_inv_cancel₀ z, h.one] at e
  exact left_ne_zero_of_mul_eq_one e.symm
theorem w849040.v227210 (h : w849040 𝓕 r) (g : w849040 𝓕 s) : w849040 𝓕 fun p => Prod.map (r p) (s p) :=
  ⟨fun p => Prod.ext (h.zero p) (g.zero p), fun p => Prod.ext (h.one p) (g.one p),
    fun a b => ((h.add a.1 b.1).and (g.add a.2 b.2)).mono fun _ e => Prod.ext e.1 e.2,
    fun a b => ((h.mul a.1 b.1).and (g.mul a.2 b.2)).mono fun _ e => Prod.ext e.1 e.2⟩
theorem w849040.v714144 (h : w849040 𝓕 r) (g : w849040 𝓕 s) {T : Set (L × S)} {x : L × S} (m : x ∈ v807956 (Subring.closure T)) :
    ∀ᶠ p in 𝓕, Prod.map (r p) (s p) x ∈ v807956 (Subring.closure (Prod.map (r p) (s p) '' T)) := by
  obtain ⟨q, a, b, c⟩ := m
  filter_upwards [(h.v227210 g).w884758 a, (h.v227210 g).w884758 c, g.nz b, (h.v227210 g).mul x q] with p a c b e using ⟨_, a, b, e ▸ c⟩

variable {k σ : Type} [Field k] [Algebra k L] [Algebra k S] {O : ValuationSubring L} (φ : O →+* S)
  (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c)
include hc

open Submodule in
theorem gen {G : Submodule k L} (f : G.FG) (t : L) (m : ∀ g ∈ G, t * g ∈ O) : ∃ (n : ℕ) (g : Fin n → L) (a : Fin n → O),
    (∀ l, (a l : L) = t * g l) ∧ span k (range g) = G ∧ (span k (range (φ ∘ a)) : Set S) = φ '' {x | x.1 ∈ (t * ·) '' G} := by
  have : Module.Finite k G := Module.Finite.iff_fg.2 f
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := k) (M := G)
  let ψ : G →ₗ[k] S :=
    { toFun := fun x => φ ⟨t * x, m _ x.2⟩
      map_add' := fun x y => by
        rw [← map_add]
        exact congrArg φ (Subtype.ext (mul_add _ _ _))
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def c (φ _), ← (hc c).2, ← map_mul]
        exact congrArg φ (Subtype.ext ((congrArg (t * ·) (Algebra.smul_def c (x : L))).trans (mul_left_comm _ _ _))) }
  refine ⟨n, G.subtype ∘ g, fun l => ⟨_, m _ (g l).2⟩, fun _ => rfl, by rw [range_comp, span_image, hg, map_subtype_top], ?_⟩
  show (span k (range (ψ ∘ g)) : Set S) = _
  rw [range_comp, span_image, hg]
  ext y
  exact ⟨fun ⟨x, _, e⟩ => ⟨_, ⟨x, x.2, rfl⟩, e⟩, fun ⟨x, ⟨z, hz, e⟩, e'⟩ => ⟨⟨z, hz⟩, trivial, (congrArg φ (Subtype.ext e)).trans e'⟩⟩

theorem v044035 (hr : w849040 𝓕 r) (hs : w849040 𝓕 s) (u : σ → O) (E : Set L) {n : ℕ} (c : Fin n → O) (θ : O) (w879939 : ∀ l, (c l : L) ∈ E)
    (hE : ∀ a ∈ E, a ∈ O → ∃ P Q : MvPolynomial σ k, O.valuation (MvPolynomial.aeval (fun j => (u j : L)) Q) = 1 ∧
      a * MvPolynomial.aeval (fun j => (u j : L)) Q = MvPolynomial.aeval (fun j => (u j : L)) P)
    (h0 : v994369 (fun l => (c l : L)) θ = 0) (h1 : O.valuation (v357555 (fun l => (c l : L)) θ) = 1)
    (w512847 : ∀ Z : Subring L, (θ : L) ∈ Z → (∀ x ∈ E, x ∈ O → x ∈ Z) → ∀ a ∈ O, ∃ q ∈ Z, O.valuation q = 1 ∧ a * q ∈ Z)
    {ι : Type} [Finite ι] (a : ι → O) : ∀ᶠ p in 𝓕, ∀ (F : Type) [Field F] [Algebra F (L' p)] [Algebra F (S' p)] [CharP F p] [PerfectField F],
      p.Prime → (∀ c : k, ∃ d : F, r p (algebraMap k L c) = algebraMap F _ d ∧ s p (algebraMap k S c) = algebraMap F _ d) →
      AlgebraicIndependent F (fun j => r p (u j)) → ∀ E' : Subfield (L' p), (∀ d : F, algebraMap F _ d ∈ E') → (∀ j, r p (u j) ∈ E') →
      (∀ b : Fin n → L' p, (∀ l, b l ∈ E') → ∑ l, b l * r p θ ^ (l : ℕ) = 0 → ∀ l, b l = 0) →
      ∃ B : Subring (L' p × S' p), w265480 B ∧ (∀ d, algebraMap F _ d ∈ B) ∧ (∀ l, (r p (a l), s p (φ (a l))) ∈ B) ∧ (∀ j, (r p (u j), s p (φ (u j))) ∈ B) ∧
        ∀ R : Subring (L' p × S' p), (∀ h ∈ B, h ^ p ∈ R) → (∀ j, (r p (u j), s p (φ (u j))) ∈ R) → B ≤ R := by
  let π : O →+* L × S := O.subtype.prod φ
  have w622489 : ∀ (B : Subring (L × S)) (x : O), (x : L) ∈ (B.comap π).map O.subtype ↔ π x ∈ B := fun B x =>
    ⟨fun ⟨b, hb, e⟩ => (Subtype.ext e : b = x) ▸ hb, fun h => ⟨x, h, rfl⟩⟩
  have w954871 : ∀ (B : Subring (L × S)) (x : O), ∀ q ∈ (B.comap π).map O.subtype, O.valuation q = 1 → x * q ∈ (B.comap π).map O.subtype →
      π x ∈ v807956 B := by
    rintro B x _ ⟨q, hq, rfl⟩ v m
    exact ⟨π q, hq, (((O.valuation_eq_one_iff q).2 v).map φ).ne_zero, by rw [← map_mul]; exact (w622489 B _).1 m⟩
  have w276667 : ∀ P : MvPolynomial σ k, MvPolynomial.aeval (fun j => (u j : L)) P ∈ ((Subring.closure (w744651 k (π ∘ u))).comap π).map O.subtype := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact (w622489 _ ⟨_, (hc c).1⟩).2 (Subring.subset_closure (.inl ⟨c, Prod.ext rfl (hc c).2.symm⟩))
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp ((w622489 _ _).2 (Subring.subset_closure (.inr ⟨j, rfl⟩)))
  have c1 : ∀ x : O, (x : L) ∈ E → π x ∈ v807956 (Subring.closure (w744651 k (π ∘ u))) := fun x m => by
    obtain ⟨P, Q, v, e⟩ := hE x m x.2
    exact w954871 _ x _ (w276667 Q) v (e ▸ w276667 P)
  have c2 : ∀ x : O, π x ∈ v807956 (Subring.closure (insert (π θ) (w744651 k (π ∘ u)))) := fun x => by
    obtain ⟨q, m, v, e⟩ := w512847 (((v807956 (Subring.closure (insert (π θ) (w744651 k (π ∘ u))))).comap π).map O.subtype)
      ((w622489 _ _).2 (w324938 (Subring.subset_closure (.inl rfl))))
      (fun y m o => (w622489 _ ⟨y, o⟩).2 (w028530 (Subring.closure_mono (subset_insert _ _)) (c1 _ m))) x x.2
    exact w733670 (w954871 _ x q m v e)
  have d0 : v994369 (π ∘ c) (π θ) = 0 := by
    rw [← w571955, show v994369 c θ = 0 from Subtype.ext ((w571955 O.subtype c θ).trans h0), map_zero]
  have d1 : (v357555 (π ∘ c) (π θ)).2 ≠ 0 := by
    rw [← w409665]
    exact (((O.valuation_eq_one_iff _).2 ((congrArg O.valuation (w409665 O.subtype c θ)).trans h1)).map φ).ne_zero
  filter_upwards [eventually_all.2 fun l => hr.v714144 hs (c1 _ (w879939 l)), eventually_all.2 fun l => hr.v714144 hs (c2 (a l)), (hr.v227210 hs).w221971 (π ∘ c) (π θ),
    hs.nz d1] with p w747348 w583709 w462446 w810668 F _ _ _ _ _ hp cs w465623 E' f1 f2 li
  have t : Prod.map (r p) (s p) '' w744651 k (π ∘ u) ⊆ w744651 F fun j => (r p (u j), s p (φ (u j))) := by
    rintro _ ⟨_, ⟨x, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · obtain ⟨d, e, e'⟩ := cs x
      exact .inl ⟨d, Prod.ext e.symm e'.symm⟩
    · exact .inr ⟨j, rfl⟩
  have w887293 := fun l => w028530 (Subring.closure_mono t) (w747348 l)
  have z0 := w462446.1.symm.trans ((congrArg _ d0).trans ((hr.v227210 hs).zero p))
  have g := w115076 (U := fun j => (r p (u j), s p (φ (u j)))) (Θ := Prod.map (r p) (s p) (π θ)) w465623 E' (by
    rintro _ (⟨d, rfl⟩ | ⟨j, rfl⟩)
    exacts [f1 d, f2 j]) li w887293 z0
  refine ⟨_, g.v807956, fun d => w324938 (Subring.subset_closure (.inr (.inl ⟨d, rfl⟩))), fun l => w028530 (Subring.closure_mono ?_) (w583709 l),
    fun j => w324938 (Subring.subset_closure (.inr (.inr ⟨j, rfl⟩))), w944889 hp g w887293 z0 fun z => w810668 ((congrArg Prod.snd w462446.2).trans z)⟩
  rw [image_insert_eq]
  exact insert_subset_insert t

end w803620.w186228.w254209
