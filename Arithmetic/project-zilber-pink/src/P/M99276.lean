import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w358809
open Subring Polynomial
open Ideal (span mem_span_singleton)
variable {p : ℕ} {A B Q R R' ι : Type} [CommRing A] [CommRing B] [CommRing Q] [CommRing R] [CommRing R']

abbrev w927134 (A : Type) [CommRing A] := Derivation ℤ A A
def w833574 (δ : A →+ A) (h : ∀ a b, δ (a * b) = a • δ b + b • δ a) : w927134 A := .mk' δ.toIntLinearMap h
theorem w079127 (d : w927134 A) (T : Subring A) (h : ∀ a ∈ T, d a ∈ T) : ∃ d' : w927134 T, ∀ a, (d' a).1 = d a :=
  ⟨w833574 (.mk' (fun a => ⟨d a, h a a.2⟩) fun a b => Subtype.ext (map_add d a.1 b.1)) fun a b => Subtype.ext (d.leibniz a.1 b.1), fun _ => rfl⟩
theorem w882982 (d : w927134 A) (ι : Type) : ∃ d' : w927134 (ι → A), ∀ a i, d' a i = d (a i) :=
  ⟨w833574 (.mk' (fun a i => d (a i)) fun a b => funext fun i => map_add d (a i) (b i)) fun a b => funext fun i => d.leibniz (a i) (b i),
    fun _ _ => rfl⟩
def v853596 (d : w927134 A) (T : Subring A) : Subring A where
  carrier := {a | a ∈ T ∧ d a ∈ T}
  mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [d.leibniz]; exact add_mem (mul_mem a.1 b.2) (mul_mem b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by rw [d.map_one_eq_zero]; exact zero_mem _⟩
  add_mem' := fun a b => ⟨add_mem a.1 b.1, by rw [map_add]; exact add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  neg_mem' := fun a => ⟨neg_mem a.1, by rw [map_neg]; exact neg_mem a.2⟩
theorem w204473 {d : w927134 A} {T : Subring A} {a b : A} (h : a ∈ v853596 d T) (m : b ∈ T) (e : b * a = 1) : b ∈ v853596 d T :=
  ⟨m, by rw [d.leibniz_of_mul_eq_one e]; exact mul_mem (neg_mem (pow_mem m 2)) h.2⟩
theorem w771749 [IsDomain A] [CharZero A] (d : w927134 A) {τ : A} {n : ℕ} (z : n ≠ 0) (h : τ ^ n = 1) : d τ = 0 := by
  have := d.leibniz_pow τ n
  rw [h, d.map_one_eq_zero, eq_comm, smul_eq_zero, smul_eq_mul, mul_eq_zero] at this
  exact (this.resolve_left z).resolve_left (pow_ne_zero _ (IsUnit.of_pow_eq_one h z).ne_zero)
theorem w835024 {n : ℕ} {T : Subring A} {c : Matrix (Fin n) (Fin n) A} (h : ∀ a b, c a b ∈ T) : c.det ∈ T := by
  rw [Matrix.det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)
theorem w925655 {κ κ' : Type} [Fintype ι] {T : Subring A} {c : Matrix κ ι A} {c' : Matrix ι κ' A} (h : ∀ a b, c a b ∈ T)
    (h' : ∀ a b, c' a b ∈ T) (a b) : (c * c') a b ∈ T := sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)

variable (p) in
def w731077 (S : Subring Q) : Subring Q where
  carrier := {a | ∃ k : ℕ, p ^ k * a ∈ S}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by
    convert add_mem (mul_mem (pow_mem (natCast_mem S p) k) u) (mul_mem (pow_mem (natCast_mem S p) n) w) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩
variable {S T : Subring Q} {a : Q}
theorem w807713 : S ≤ w731077 p S := fun a u => ⟨0, by simpa using u⟩
theorem w904997 {k l : ℕ} (h : (p : Q) ^ k * a ∈ S) (e : k ≤ l) : (p : Q) ^ l * a ∈ S := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' e
  rw [pow_add, mul_assoc]
  exact mul_mem (pow_mem (natCast_mem S p) l) h
theorem w405995 [Finite ι] {a : ι → Q} (h : ∀ i, a i ∈ w731077 p S) : ∃ k : ℕ, ∀ i, p ^ k * a i ∈ S := by
  choose k h using h
  obtain ⟨l, e⟩ := (Set.finite_range k).bddAbove
  exact ⟨l, fun i => w904997 (h i) (e ⟨i, rfl⟩)⟩
theorem w769970 (f : A →+* Q) (i : Function.Injective f) (u : IsUnit (p : Q)) (h : ∀ a, ∃ (k : ℕ) (b : A), p ^ k * a = f b) :
    letI := f.toAlgebra; IsLocalization.Away (p : A) Q :=
  letI := f.toAlgebra
  .mk _ (map_natCast (algebraMap A Q) p ▸ u) (fun a => let ⟨k, b, e⟩ := h a; ⟨k, b, by rw [map_natCast, mul_comm]; exact e⟩)
    fun _ _ e => ⟨0, congrArg _ (i e)⟩
variable (u : IsUnit (p : Q))
include u
theorem w428101 (h : ∀ q, q ∈ w731077 p S) (z : S →+* A) (v : IsUnit (p : A)) : ∃ z' : Q →+* A, z'.comp S.subtype = z :=
  have : IsLocalization.Away (p : S) Q := w769970 S.subtype Subtype.val_injective u fun a => let ⟨k, m⟩ := h a; ⟨k, ⟨_, m⟩, rfl⟩
  ⟨IsLocalization.Away.lift (p : S) (g := z) (map_natCast z p ▸ v), IsLocalization.Away.lift_comp _ _⟩
theorem w931938 (i : IsIntegral (w731077 p S) a) : ∃ k : ℕ, IsIntegral S (p ^ k * a) := by
  let := (inclusion (w807713 (p := p) (S := S))).toAlgebra
  have : IsScalarTower S (w731077 p S) Q := .of_algebraMap_eq' rfl
  have := w769970 (inclusion (w807713 (p := p) (S := S))) (inclusion_injective _)
    (.of_mul_eq_one ⟨u.unit⁻¹.1, 1, by simp⟩ (Subtype.ext u.mul_val_inv)) fun ⟨a, k, m⟩ => ⟨k, ⟨_, m⟩, rfl⟩
  obtain ⟨⟨_, k, rfl⟩, h⟩ := i.exists_multiple_integral_of_isLocalization (.powers (p : S))
  exact ⟨k, h⟩
theorem order [Finite ι] (η : R →+* Q) (η' : R' →+* Q) (g : ι → Q) (ω : Q) (h : ∀ i, IsIntegral (w731077 p (η.range ⊔ η'.range)) (g i))
    (hω : IsIntegral ℤ ω) (gen : ∀ T, w731077 p (η.range ⊔ η'.range) ≤ T → (∀ i, g i ∈ T) → ω ∈ T → ∀ q, q ∈ T) :
    ∃ (B : Subring Q) (j : R →+* B) (j' : R' →+* B), B.subtype.comp j = η ∧ B.subtype.comp j' = η' ∧ (j.range ⊔ j'.range).subtype.Finite ∧
      ω ∈ B ∧ (∀ q, q ∈ w731077 p B) ∧ ∀ (d : w927134 Q) (k : ℕ), (∀ r, p ^ k * d (η r) ∈ B) → (∀ r, p ^ k * d (η' r) ∈ B) →
        ∃ (k : ℕ) (d' : w927134 B), ∀ b, (d' b).1 = p ^ k * d b := by
  choose k h using fun i => w931938 u (h i)
  set P := η.range ⊔ η'.range
  let E : Option ι → Q := fun o => o.elim ω fun i => p ^ k i * g i
  let B := Algebra.adjoin P (Set.range E)
  have l : P ≤ B.toSubring := fun a m => B.algebraMap_mem ⟨a, m⟩
  have e : ∀ o, E o ∈ B.toSubring := fun o => Algebra.subset_adjoin ⟨o, rfl⟩
  have f : Module.Finite P B := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range E) (by
    rintro _ ⟨_ | i, rfl⟩
    exacts [hω.tower_top, h i])
  have t := gen (w731077 p B.toSubring) (fun a ⟨k, m⟩ => ⟨k, l m⟩) (fun i => ⟨_, e (some i)⟩) (w807713 (e none))
  let j := η.codRestrict B.toSubring fun r => l (le_sup_left (a := η.range) ⟨r, rfl⟩)
  let j' := η'.codRestrict B.toSubring fun r => l (le_sup_right (a := η.range) ⟨r, rfl⟩)
  have r : ∀ a : P, inclusion l a ∈ j.range ⊔ j'.range := fun a => by
    obtain ⟨b, m, w⟩ : a.1 ∈ (j.range ⊔ j'.range).map B.toSubring.subtype := by
      rw [Subring.map_sup, RingHom.map_range, RingHom.map_range]; exact a.2
    exact (Subtype.ext w : b = inclusion l a) ▸ m
  refine ⟨B.toSubring, j, j', rfl, rfl, .of_comp_finite (f := (inclusion l).codRestrict _ r) f, e none, t, fun d n v v' => ?_⟩
  obtain ⟨n', w⟩ := w405995 fun o => t (d (E o))
  refine ⟨n + n', w079127 (((p : Q) ^ (n + n')) • d) _ fun a m => And.right (show a ∈ v853596 _ _ from ?_)⟩
  rw [Algebra.adjoin_eq_ring_closure] at m
  refine closure_le.2 (Set.union_subset ?_ ?_) m
  · rintro _ ⟨b, rfl⟩
    refine (sup_le ?_ ?_ : P ≤ v853596 _ _) b.2 <;> rintro _ ⟨r, rfl⟩
    exacts [⟨(j r).2, w904997 (v r) (by omega)⟩, ⟨(j' r).2, w904997 (v' r) (by omega)⟩]
  · rintro _ ⟨o, rfl⟩
    exact ⟨e o, w904997 (w o) (by omega)⟩
omit u
theorem w146599 (l : S ≤ T) (e : T →+* A) (U : Subring A) (h : ∀ s : S, e (inclusion l s) ∈ U) {a : T} (i : IsIntegral S a.1) :
    IsIntegral U (e a) := by
  obtain ⟨q, m, z⟩ := i
  refine ⟨q.map ((e.comp (inclusion l)).codRestrict U h), m.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ q (inclusion l) e a).symm.trans ((congrArg e (Subtype.ext ((hom_eval₂ q _ T.subtype a).trans z))).trans (map_zero e))

section
variable [Finite ι] {pr : ι → B →+* A} (inj : ∀ b, (∀ i, pr i b = 0) → b = 0)
include inj
theorem v236714 [IsDomain R] (z : B →+* R) : ∃ (i : ι) (ε : (pr i).range →+* R), ε.comp (pr i).rangeRestrict = z := by
  have := Fintype.ofFinite ι
  obtain ⟨i, -, h⟩ := (RingHom.ker_isPrime z).inf_le'.1 (show Finset.univ.inf (fun i => RingHom.ker (pr i)) ≤ _ from fun b m => by
    rw [inj b fun i => Finset.inf_le (f := fun i => RingHom.ker (pr i)) (Finset.mem_univ i) m]; exact zero_mem _)
  exact ⟨i, _, RingHom.liftOfSurjective_comp _ (pr i).rangeRestrict_surjective ⟨z, (pr i).ker_rangeRestrict.trans_le h⟩⟩
theorem w846476 {P : Subring B} {b : B} (h : ∀ i, IsIntegral (P.map (pr i)) (pr i b)) : IsIntegral P b := by
  have := Fintype.ofFinite ι
  have : ∀ i, ∃ q : P[X], q.Monic ∧ pr i (aeval b q) = 0 := fun i => by
    obtain ⟨q, m, z⟩ := h i
    let f : P →+* P.map (pr i) := ((pr i).comp P.subtype).codRestrict _ fun a => ⟨a, a.2, rfl⟩
    obtain ⟨q, rfl, -, m⟩ := lifts_and_natDegree_eq_and_monic (map_surjective f (fun ⟨_, a, m, e⟩ => ⟨⟨a, m⟩, Subtype.ext e⟩) q) m
    exact ⟨q, m, (hom_eval₂ q _ (pr i) b).trans ((eval₂_map f _ _).symm.trans z)⟩
  choose q m z using this
  refine ⟨∏ i, q i, monic_prod_of_monic _ _ fun i _ => m i, inj _ fun i => ?_⟩
  rw [← aeval_def, map_prod, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (z i)
end
theorem w824927 [IsDomain R] [CharZero R] (j : R →+* B) (b : B)
    (h : ∀ (F : Type) [Field F] [CharZero F] (z : B →+* F), IsAlgebraic (z.comp j).range (z b)) : ∃ P : R[X], P ≠ 0 ∧ P.eval₂ j b = 0 := by
  by_contra! n
  obtain ⟨I, _, e⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective (f := eval₂RingHom j b)
    ((injective_iff_map_eq_zero _).2 fun P z => by_contra fun k => n P k z) ⊥ (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl)
  let z := (algebraMap _ (FractionRing (B ⧸ I))).comp (Ideal.Quotient.mk I)
  have i : Function.Injective (z.comp (eval₂RingHom j b)) := (injective_iff_map_eq_zero _).2 fun P w =>
    e.le (Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ I) _)).1 w)))
  have := charZero_of_injective_ringHom i
  obtain ⟨P, k, w⟩ := h _ z
  obtain ⟨P, rfl⟩ := map_surjective _ (z.comp j).rangeRestrict_surjective P
  rw [aeval_def, eval₂_map] at w
  exact k (by rw [i ((hom_eval₂ P j z b).trans (w.trans (map_zero _).symm)), Polynomial.map_zero])
section
variable (R) (Ω : Type) [Field Ω] [IsDomain R] [Algebra R Ω]
def w362915 : Subfield Ω := { (Subalgebra.algebraicClosure R Ω).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv_iff.2 h }
variable {R Ω}
theorem w048256 {x : Ω} (h : IsIntegral (w362915 R Ω) x) : x ∈ w362915 R Ω :=
  have : Algebra.IsAlgebraic R (Subalgebra.algebraicClosure R Ω) := (Subalgebra.isAlgebraic_iff _).1 fun _ h => h
  (show IsIntegral (Subalgebra.algebraicClosure R Ω) x from h).trans_isAlgebraic R
end
theorem w541737 {k : Type} [Field k] {η : k →+* Q} (h : η.Etale) : η.IsIntegral := by
  algebraize [η]
  exact (show η.Finite from Algebra.FormallyUnramified.finite_of_free k Q).to_isIntegral
theorem w881948 {F k : Type} [Field F] [Field k] {Q : Subring F} (z : Q →+* k) : ∃ (Q' : Subring F) (z' : Q' →+* k), ∀ b c : Q, z c ≠ 0 →
    ∃ h : b.1 / c.1 ∈ Q', z' ⟨_, h⟩ = z b / z c := by
  have := RingHom.ker_isPrime z
  let L := (LocalSubring.ofPrime Q (RingHom.ker z)).toSubring
  refine ⟨L, IsLocalization.lift (M := (RingHom.ker z).primeCompl) (g := z) fun y => Ne.isUnit y.2, fun b c n => ?_⟩
  obtain ⟨x, e⟩ : ∃ x : L, x * algebraMap Q L c = algebraMap Q L b := ⟨_, IsLocalization.mk'_spec L b (⟨c, n⟩ : (RingHom.ker z).primeCompl)⟩
  have c0 : c.1 ≠ 0 := fun h => n (by rw [show c = 0 from Subtype.ext h, map_zero])
  have e' : b.1 / c.1 = x := (div_eq_iff c0).2 (congrArg Subtype.val e).symm
  refine ⟨e' ▸ x.2, ?_⟩
  rw [show (⟨_, e' ▸ x.2⟩ : L) = x from Subtype.ext e', eq_div_iff n]
  simpa only [map_mul, IsLocalization.lift_eq] using
    congrArg (IsLocalization.lift (M := (RingHom.ker z).primeCompl) (g := z) fun y => Ne.isUnit y.2) e
theorem w155892 {O : Type} (K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra K ℂ] [Algebra O A]
    [Algebra.FiniteType O A] (m : Ideal A) [m.IsMaximal] (h : ∀ o, algebraMap O A o ∈ m → o = 0) : ∃ x : A →+* ℂ, ∀ a ∈ m, x a = 0 := by
  let := Ideal.Quotient.field m
  have i : Function.Injective (algebraMap O (A ⧸ m)) := (injective_iff_map_eq_zero _).2 fun o e => h o (Ideal.Quotient.eq_zero_iff_mem.1 e)
  let := (IsFractionRing.lift (K := K) i).toAlgebra
  have : IsScalarTower O K (A ⧸ m) := .of_algebraMap_eq fun o => (IsFractionRing.lift_algebraMap i o).symm
  have := Algebra.FiniteType.of_restrictScalars_finiteType O K (A ⧸ m)
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[K] ℂ).toRingHom.comp (Ideal.Quotient.mk m), fun a e => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 e, map_zero]⟩

variable [hp : Fact p.Prime] [IsDomain R] [CharZero R] [IsDomain (R ⧸ span {(p : R)})] (c : IsAdicComplete (span {(p : R)}) R) {n : ℕ}
  {f : MvPolynomial (Fin n) (ZMod p) →+* R ⧸ span {(p : R)}} (w785716 : f.FiniteType)
include c w785716
theorem w434950 : ∃ e : ℕ+, ∀ r : R, IsAlgebraic ℤ r → ∃ τ, τ ^ p ^ e.1 = τ ∧ (p : R) ∣ τ - r := by
  let := (f.comp MvPolynomial.C).toAlgebra
  have : Algebra.FiniteType (ZMod p) (R ⧸ span {(p : R)}) := w785716.comp (RingHom.finiteType_algebraMap.2 inferInstance)
  obtain ⟨m, _⟩ := Ideal.exists_maximal (R ⧸ span {(p : R)})
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (_ ⧸ m)
  have := Module.finite_of_finite (ZMod p) (M := _ ⧸ m)
  have := Fintype.ofFinite (_ ⧸ m)
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (_ ⧸ m)).injective p
  obtain ⟨e, -, h⟩ := FiniteField.card (_ ⧸ m) p
  refine ⟨e, fun r ⟨P, k, z⟩ => ?_⟩
  have i : IsIntegral (ZMod p) (Ideal.Quotient.mk (span {(p : R)}) r) := IsAlgebraic.isIntegral ⟨P.primPart.map (Int.castRingHom _),
    fun w => (Nat.prime_iff_prime_int.1 hp.1).not_isUnit (P.isPrimitive_primPart p ((C_dvd_iff_dvd_coeff _ _).2 fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((coeff_map _ i).symm.trans (congrArg (coeff · i) w)))), by
    rw [aeval_def, eval₂_map, RingHom.ext_int (RingHom.comp _ _) ((Ideal.Quotient.mk _).comp (algebraMap ℤ R)), ← hom_eval₂,
      ← aeval_def, aeval_primPart_eq_zero k z, map_zero]⟩
  have l : 1 < p ^ e.1 := Nat.one_lt_pow e.2.ne' hp.1.one_lt
  obtain ⟨τ, t, w⟩ := HenselianRing.is_henselian (I := span {(p : R)}) (X ^ p ^ e.1 - X)
    ((monic_X_pow _).sub_of_left (by rw [degree_X_pow, degree_X]; exact_mod_cast l)) r
    (Ideal.Quotient.eq_zero_iff_mem.1 (by_contra fun w => by
      simp only [eval_sub, eval_pow, eval_X, map_sub, map_pow] at w
      refine ((((i.pow _).sub i).isUnit w).map (Ideal.Quotient.mk m)).ne_zero ?_
      rw [map_sub, map_pow, ← PNat.val, ← h, FiniteField.pow_card, sub_self])) (by
      have : (p : R ⧸ span {(p : R)}) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      simp [derivative_X_pow, this, e.2.ne'])
  exact ⟨τ, sub_eq_zero.1 (by simpa using t), mem_span_singleton.1 w⟩
theorem w524655 : ∃ q : ℕ, q.Coprime p ∧ ∀ (𝒪 : Set (R →+* A)) (x₀ x : R →+* A), (∀ a : A, (∀ k : ℕ, (p : A) ^ k ∣ a) → a = 0) →
    IsRegular (p : A) → (∀ τ, τ ^ q = 1 → (∀ y ∈ 𝒪, y τ = x₀ τ) → x τ = x₀ τ) → ∀ r, IsAlgebraic ℤ r → (∀ y ∈ 𝒪, y r = x₀ r) →
      x r = x₀ r := by
  obtain ⟨e, t⟩ := w434950 c w785716
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero e.1 hp.1.ne_zero)
  have l : 1 < p ^ e.1 := Nat.one_lt_pow e.2.ne' hp.1.one_lt
  refine ⟨q, Nat.Coprime.coprime_dvd_right (dvd_pow_self p e.2.ne') (by rw [hq]; simp), fun 𝒪 x₀ x H g h r a o =>
    sub_eq_zero.1 (H _ fun k => ?_)⟩
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨τ, u, s, v⟩ := t r a
    have w : ∀ y : R →+* A, y τ = y r + p * y s := fun y => by rw [← map_natCast y, ← map_mul, ← v, map_sub, add_sub_cancel]
    have u' : ∀ i, τ ^ p ^ (e.1 * i) = τ := fun i => i.rec (by simp) fun i ih => by rw [Nat.mul_succ, pow_add, pow_mul, ih, u]
    have o' : ∀ y ∈ 𝒪, y τ = x₀ τ := fun y m => sub_eq_zero.1 (H _ fun i => by
      have := dvd_sub_pow_of_dvd_sub (p := p) (a := y τ) (b := x₀ τ) ⟨y s - x₀ s, by rw [w, w x₀, o y m]; ring⟩ (e.1 * i)
      rw [← map_pow, ← map_pow, u'] at this
      exact (pow_dvd_pow _ (by have := e.2; nlinarith)).trans this)
    have z : τ = 0 ∨ τ ^ q = 1 := or_iff_not_imp_left.2 fun n => mul_right_cancel₀ n (by rw [← pow_succ, ← hq, u, one_mul])
    have b : IsAlgebraic ℤ τ := z.elim (· ▸ isAlgebraic_zero) fun z => (IsIntegral.of_pow (n := q) (by omega) (z ▸ isIntegral_one)).isAlgebraic
    have := ih s (IsAlgebraic.of_smul (y := (p : ℤ)) (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hp.1.ne_zero)) (by
      rw [zsmul_eq_mul, Int.cast_natCast, ← v]; exact b.sub a)) fun y m => g.1 (add_left_cancel (a := x₀ r) (by
        beta_reduce; rw [← w, ← o' y m, w, o y m]))
    have x0 : x τ = x₀ τ := z.elim (fun z => by rw [z, map_zero, map_zero]) fun z => h τ z o'
    rw [w, w x₀] at x0
    rw [show x r - x₀ r = -(p * (x s - x₀ s)) by linear_combination x0, dvd_neg, pow_succ']
    exact mul_dvd_mul_left _ this

end w581521.w167885.w358809
