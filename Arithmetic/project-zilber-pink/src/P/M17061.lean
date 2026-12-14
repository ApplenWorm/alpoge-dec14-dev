import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix
open Ideal (span)
open Ideal.Quotient (mk)
variable {n p : ℕ} {A B T : Type} [CommRing A] [CommRing B] [CommRing T]

def w124499 (hp : p.Prime) (e : (p : A) = 0) : A →+* A where
  toFun x := x ^ p
  map_one' := one_pow _
  map_mul' x y := mul_pow x y p
  map_zero' := zero_pow hp.ne_zero
  map_add' x y := by rw [add_pow_prime_eq hp, e]; simp
theorem w800181 (e : (p : A) = 0) (f : A →+* B) : (p : B) = 0 := by rw [← map_natCast f, e, map_zero]
theorem w681699 : (p : A ⧸ span {(p : A)}) = 0 :=
  (map_natCast (mk _) p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
theorem w477742 {κ : Type} [Fintype κ] [Algebra A B] (h2 : 2 ≤ p) (f : MvPolynomial κ A →ₐ[A] B) (s : Function.Surjective f)
    (h : ∀ i, f (.X i) ^ p ∈ Submodule.span A (insert 1 (Set.range fun i => f (.X i)))) : Module.Finite A B := by
  classical
  let N := Submodule.span A (Set.range fun a : κ → Fin p => ∏ i, f (.X i) ^ (a i : ℕ))
  have m : ∀ d (a : κ → ℕ), ∑ i, a i = d → ∏ i, f (.X i) ^ a i ∈ N := fun d => Nat.strong_induction_on d fun d ih a e => by
    by_cases z : ∀ i, a i < p
    · exact Submodule.subset_span ⟨fun i => ⟨a i, z i⟩, rfl⟩
    obtain ⟨i, z⟩ := not_forall.1 z
    obtain ⟨b, rfl⟩ : ∃ b, a = b + Pi.single i p := ⟨a - Pi.single i p, funext fun j => by
      by_cases g : j = i <;> simp [g]; omega⟩
    have t : ∀ j r, ∏ i, f (.X i) ^ (b + Pi.single j r : κ → ℕ) i = (∏ i, f (.X i) ^ b i) * f (.X j) ^ r := fun j r => by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simp [Pi.single_apply]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at e
    rw [t]
    refine Submodule.span_le.2 (?_ : _ ⊆ (N.comap (LinearMap.mulLeft A (∏ i, f (.X i) ^ b i)) : Set B)) (h i)
    rintro _ (rfl | ⟨j, rfl⟩)
    · simpa using ih _ (by omega) b rfl
    · have := ih _ (by simp [Finset.sum_add_distrib]; omega) (b + Pi.single j 1) rfl
      rw [t, pow_one] at this; exact this
  refine ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, eq_top_iff.2 fun y _ => (?_ : y ∈ N)⟩⟩
  obtain ⟨y, rfl⟩ := s y
  rw [y.as_sum, map_sum]
  refine N.sum_mem fun a _ => ?_
  rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul, map_smul, Finsupp.prod_pow, map_prod]
  exact N.smul_mem _ (by simpa using m _ a rfl)
theorem w059297 (i : A →+* B) (a : IsAdicComplete (span {(p : A)}) A) (b : IsAdicComplete (span {(p : B)}) B)
    (h : ((mk (span {(p : B)})).comp i).Finite) : i.Finite := by
  let := i.toAlgebra
  have e : (span {(p : A)}).map (algebraMap A B) = span {(p : B)} := by simp [Ideal.map_span]
  have : Module.Finite A (B ⧸ span {(p : B)}) := h
  have : IsHausdorff (span {(p : A)}) B := IsHausdorff.of_map (e ▸ le_rfl : _ ≤ span {(p : B)})
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := B ⧸ span {(p : B)})
  choose t ht using fun j => Ideal.Quotient.mk_surjective (s j)
  have : IsPrecomplete (span {(p : A)}) (Fin r → A) := ⟨fun f hf => by
    choose L hL using fun j => a.prec' (fun k => f k j) fun g =>
      ((hf g).map (LinearMap.proj j)).mono (by rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top)
    refine ⟨L, fun k => SModEq.sub_mem.2 (pi_eq_sum_univ' (f k - L) ▸ Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem_smul ?_ trivial)⟩
    simpa using SModEq.sub_mem.1 (hL j k)⟩
  refine Module.Finite.of_surjective (Fintype.linearCombination A t) (surjective_of_mkQ_comp_surjective (I := span {(p : A)}) fun y => ?_)
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (hs ▸ Submodule.mem_top (x := mk _ y))
  refine ⟨c, (Submodule.Quotient.eq _).2 ?_⟩
  rw [Ideal.smul_top_eq_map, e]
  refine Ideal.Quotient.eq.1 (.trans ?_ hc)
  rw [Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => ht j ▸ rfl
theorem w120045 (hp : p.Prime) (r : IsRegular (p : A)) {ψ : A →+* A} (l : ∀ x, ψ x - x ^ p ∈ span {(p : A)}) (w : A →+* B)
    (q : (span {(p : B)}).IsPrime) (k : ℕ) : ∀ x, (p : A) ^ k ∣ ψ x - x → ∃ a : ℤ, (p : B) ^ k ∣ w x - a := by
  induction k with
  | zero => exact fun x _ => ⟨0, by simp⟩
  | succ k ih =>
    intro x h
    have h1 : (p : A) ∣ x ^ p - x := by
      simpa using ((dvd_pow_self _ k.succ_ne_zero).trans h).sub (Ideal.mem_span_singleton.1 (l x))
    have h2 : ∀ j, (p : A) ∣ x - x ^ p ^ j := Nat.rec (by simp) fun j g => by
      simpa [pow_succ', pow_mul] using g.sub (h1.trans (sub_dvd_pow_sub_pow _ _ (p ^ j)))
    obtain ⟨y, hy⟩ := h2 k
    obtain ⟨b, hb⟩ := ih y (by
      obtain ⟨s, hs⟩ := h.sub (h.trans (sub_dvd_pow_sub_pow _ _ (p ^ k)))
      have := congrArg ψ hy
      rw [map_sub, map_pow, map_mul, map_natCast] at this
      exact ⟨s, r.left (by simp only; linear_combination hs + hy - this)⟩)
    have := Fact.mk hp
    have : CharP (B ⧸ span {(p : B)}) p := (CharP.charP_iff_prime_eq_zero hp).2 w681699
    obtain ⟨a, ha⟩ : ∃ a : ℤ, (a : B ⧸ span {(p : B)}) = mk _ (w x) := by
      let F := FractionRing (B ⧸ span {(p : B)})
      have : algebraMap _ F (mk (span {(p : B)}) (w x)) ^ p = algebraMap _ F (mk (span {(p : B)}) (w x)) := by
        rw [← map_pow, ← map_pow, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by simpa using map_dvd w h1))]
      obtain ⟨a, ha⟩ := (mem_bot_iff_intCast p F).1 ((Subfield.mem_bot_iff_pow_eq_self F p).2 this)
      exact ⟨a, IsFractionRing.injective _ F ((map_intCast _ a).trans ha)⟩
    have := (dvd_sub_pow_of_dvd_sub (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (ha.symm.trans (map_intCast _ a).symm))) k).add
      (pow_succ' (p : B) k ▸ mul_dvd_mul_left (p : B) hb)
    have e := congrArg w hy
    rw [map_sub, map_pow, map_mul, map_natCast] at e
    exact ⟨a ^ p ^ k + p * b, by convert this using 1; push_cast; linear_combination e⟩
theorem w704094 {F : Type} [Field F] [IsAlgClosed F] (hp : p.Prime) (y : F) : ∃ t, t ^ p + y = t ∧ (y = 0 → t = 0) := by
  by_cases z : y = 0
  · exact ⟨0, by simp [z, hp.ne_zero], fun _ => rfl⟩
  obtain ⟨t, h⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - (.X - .C y)) (by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp [hp.ne_zero, hp.one_lt])
  exact ⟨t, by simp at h; linear_combination h, fun e => (z e).elim⟩
theorem w220492 (F : Type) [Field F] : IsAdicComplete (IsLocalRing.maximalIdeal F) F := by
  rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
theorem w450627 (F : Type) [Field F] [IsAlgClosed F] : IsAlgClosed (IsLocalRing.ResidueField F) :=
  .of_ringEquiv F _ (.ofBijective (IsLocalRing.residue F) ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩)
theorem w393896 (r : IsRegular (p : A)) {k : ℕ} {x : A} : (p : A) ^ k * x ∈ span {(p : A) ^ (k + 1)} ↔ x ∈ span {(p : A)} := by
  simp only [Ideal.mem_span_singleton]
  exact ⟨fun ⟨t, e⟩ => ⟨t, (r.pow k).left (by simp only; rw [e]; ring)⟩, fun h => pow_succ (p : A) k ▸ mul_dvd_mul_left _ h⟩
theorem w352397 {u w : Matrix (Fin n) (Fin n) A} {y : A →+* B} {v} (h : v.map (· ^ p) * u.map y + w.map y = v) (f : B →+* T) :
    (v.map f).map (· ^ p) * u.map (f.comp y) + w.map (f.comp y) = v.map f := Matrix.ext fun a b => by
  simpa [mul_apply] using congrArg f (congrFun₂ h a b)
theorem w809121 (P : Ideal A) (h : P.IsPrime) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (f : A →+* F), RingHom.ker f = P :=
  ⟨AlgebraicClosure P.ResidueField, _, inferInstance, (algebraMap P.ResidueField _).comp (algebraMap A _), by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1 (algebraMap P.ResidueField _).injective]; exact P.ker_algebraMap_residueField⟩
theorem w057660 {x y : A} {k : ℕ} : x ≡ y [SMOD (span {(p : A)} ^ k • ⊤ : Submodule A A)] ↔ (p : A) ^ k ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
theorem w962185 (σ : A →+* A) (r : IsRegular (p : A)) (c : IsAdicComplete (span {(p : A)}) A) :
    (IsRegular (p : σ.eqLocus (.id A)) ∧ IsAdicComplete (span {(p : σ.eqLocus (.id A))}) (σ.eqLocus (.id A))) ∧
      ∀ k (x : σ.eqLocus (.id A)), (p : A) ^ k ∣ x → (p : σ.eqLocus (.id A)) ^ k ∣ x := by
  have s : ∀ k (x : σ.eqLocus (.id A)), (p : A) ^ k ∣ x → (p : σ.eqLocus (.id A)) ^ k ∣ x := fun k x ⟨y, e⟩ =>
    ⟨⟨y, (r.pow k).left (by simpa [e] using (x.2 : σ x = x))⟩, Subtype.ext e⟩
  have d : ∀ {f : A →+* A} {k x}, (p : A) ^ k ∣ x → (p : A) ^ k ∣ f x := fun {f k x} h => by simpa using map_dvd f h
  refine ⟨⟨⟨fun a b e => Subtype.ext (r.left (congrArg Subtype.val e)), fun a b e => Subtype.ext (r.right (congrArg Subtype.val e))⟩,
    { haus' := fun x h => Subtype.ext (c.haus' _ fun k => w057660.2 (map_dvd (Subring.subtype _) (w057660.1 (h k))))
      prec' := fun f h => ?_ }⟩, s⟩
  obtain ⟨L, hL⟩ := c.prec' (fun k => (f k).1) fun g => w057660.2 (map_dvd (Subring.subtype _) (w057660.1 (h g)))
  refine ⟨⟨L, sub_eq_zero.1 (c.haus' _ fun k => w057660.2 ?_)⟩, fun k => w057660.2 (s _ _ (w057660.1 (hL k)))⟩
  have := (w057660.1 (hL k)).sub (d (f := σ) (w057660.1 (hL k)))
  rw [map_sub, show σ (f k) = f k from (f k).2] at this
  simpa using this
theorem w022269 {f : A →+* B} (m : (span {(p : A)}).IsMaximal) (q : span {(p : B)} ≠ ⊤) (r : IsRegular (p : B)) (k : ℕ) :
    ∀ a, (p : B) ^ k ∣ f a → (p : A) ^ k ∣ a := by
  have s := m.eq_of_le (Ideal.comap_ne_top f q) ((Ideal.span_singleton_le_iff_mem _).2 (by simp))
  induction k with
  | zero => simp
  | succ k ih =>
    intro a h
    obtain ⟨b, rfl⟩ := ih a ((pow_dvd_pow _ k.le_succ).trans h)
    rw [map_mul, map_pow, map_natCast, ← Ideal.mem_span_singleton, w393896 r, ← Ideal.mem_comap, ← s] at h
    exact pow_succ (p : A) k ▸ mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 h)
theorem w683508 (d : Derivation ℤ A A) (g g' : Matrix (Fin n) (Fin n) A) : (g * g').map d = g.map d * g' + g * g'.map d :=
  Matrix.ext fun i j => by
    simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem w394610 {d : Derivation ℤ A A} {g P Q : Matrix (Fin n) (Fin n) A} (h : g.map d + g * P = Q * g) (g' : Matrix (Fin n) (Fin n) A) :
    (g' * g).map d + g' * g * P = (g'.map d + g' * Q) * g := by
  rw [w683508, add_assoc, mul_assoc, ← mul_add, h, add_mul, mul_assoc]
theorem w177493 {d d' : Derivation ℤ A A} {g P Q P' Q' : Matrix (Fin n) (Fin n) A} (c : ∀ x, d (d' x) = d' (d x))
    (h : g.map d + g * P = Q * g) (h' : g.map d' + g * P' = Q' * g) (e : P'.map d - P.map d' = P * P' - P' * P) :
    (Q'.map d - Q.map d') * g = (Q * Q' - Q' * Q) * g := by
  have a := congrArg (·.map d') h
  have b := congrArg (·.map d) h'
  have c : (g.map d').map d = (g.map d).map d' := Matrix.ext fun _ _ => c _
  simp only [Matrix.map_add _ (map_add d), Matrix.map_add _ (map_add d'), w683508, c] at a b
  generalize (g.map d).map d' = X at a b
  rw [eq_sub_of_add_eq h, eq_add_of_sub_eq e] at b
  rw [eq_sub_of_add_eq h'] at a
  rw [sub_mul, eq_sub_of_add_eq a.symm, eq_sub_of_add_eq b.symm]; noncomm_ring

theorem w495300 (hp : p.Prime) (p0 : (p : A) = 0) {ι : Type} [Finite ι]
    (e : ∀ (T : Type) [CommRing T], Matrix (Fin n) (Fin n) T → ι → Matrix (Fin n) (Fin n) T)
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T →+* T') v s, e T' (v.map f) s = (e T v s).map f)
    {u u' w : Matrix (Fin n) (Fin n) A} (w916375 : u * u' = 1)
    (st : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (∀ s, e T v s = 0) → ∀ s, e T (v * u.map y + w.map y) s = 0) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (h : Matrix (Fin n) (Fin n) B), i.Etale ∧ i.Finite ∧ (∀ s, e B h s = 0) ∧
      h.map (· ^ p) * u.map i + w.map i = h ∧ ∀ (T : Type) [CommRing T] (y : A →+* T) v, (∀ s, e T v s = 0) →
        v.map (· ^ p) * u.map y + w.map y = v → ∃! z : B →+* T, z.comp i = y ∧ h.map z = v := by
  let P := MvPolynomial (Fin n × Fin n) A
  let x : Matrix (Fin n) (Fin n) P := of fun a b => .X (a, b)
  have mp : ∀ {T T' : Type} [CommRing T] [CommRing T'] (y : A →+* T) (f : T →+* T') (v : Matrix (Fin n) (Fin n) T),
      (v * u.map y + w.map y).map f = v.map f * u.map (f.comp y) + w.map (f.comp y) := fun y f v => by
    rw [Matrix.map_add _ (map_add f), Matrix.map_mul]; rfl
  have w857491 : ∀ {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (v : Matrix (Fin n) (Fin n) T),
      (v.map (· ^ p)).map f = (v.map f).map (· ^ p) := fun f v => Matrix.ext fun _ _ => map_pow f _ _
  let r : Option ι × Fin n × Fin n → P := fun s =>
    s.1.elim (x.map (· ^ p) * u.map (algebraMap A P) + w.map (algebraMap A P) - x) (e P x) s.2.1 s.2.2
  have key : ∀ (T : Type) [CommRing T] (f : P →+* T), span (Set.range r) ≤ RingHom.ker f ↔ (∀ s, e T (x.map f) s = 0) ∧
      (x.map f).map (· ^ p) * u.map (f.comp (algebraMap A P)) + w.map (f.comp (algebraMap A P)) = x.map f := fun T _ f => by
    rw [Ideal.span_le, Set.range_subset_iff, ← w857491, ← mp, ← sub_eq_zero, ← Matrix.map_sub _ (map_sub f), and_comm]
    simp only [Prod.forall, Option.forall, nat, ← Matrix.ext_iff]; rfl
  obtain ⟨w456038, w475049⟩ := (key _ (mk (span (Set.range r)))).1 Ideal.mk_ker.ge
  have un : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (∀ s, e T v s = 0) → v.map (· ^ p) * u.map y + w.map y = v →
      ∃! z : P ⧸ span (Set.range r) →+* T, z.comp (algebraMap A _) = y ∧ (x.map (mk _)).map z = v := fun T _ y v a b => by
    let f : P →+* T := MvPolynomial.eval₂Hom y fun s => v s.1 s.2
    have f1 : f.comp (algebraMap A P) = y := RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _
    have f2 : x.map f = v := Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_X' _ _ _
    exact ⟨Ideal.Quotient.lift _ f ((key T f).2 (by rw [f1, f2]; exact ⟨a, b⟩)), ⟨f1, f2⟩, fun z ⟨c, d⟩ =>
      Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (c.trans f1.symm) fun s => congrFun₂ (d.trans f2.symm) s.1 s.2)⟩
  have : Algebra.FinitePresentation A (P ⧸ span (Set.range r)) := .quotient (Submodule.fg_span (Set.finite_range r))
  have w379032 : Module.Finite A (P ⧸ span (Set.range r)) := w477742 hp.two_le (Ideal.Quotient.mkₐ A _) Ideal.Quotient.mk_surjective fun s => by
    have := congrArg (· * u'.map (algebraMap A _)) (eq_sub_of_add_eq w475049)
    simp only [mul_assoc] at this
    erw [← Matrix.map_mul, w916375, Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
    refine Set.mem_of_eq_of_mem ((congrFun₂ this s.1 s.2).trans mul_apply) (Submodule.sum_mem _ fun j _ => ?_)
    rw [mul_comm, map_apply, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    rw [Matrix.sub_apply]
    refine Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(s.1, j), rfl⟩)) ?_
    exact Set.mem_of_eq_of_mem (Algebra.algebraMap_eq_smul_one (A := P ⧸ span (Set.range r)) (w s.1 j))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  generalize x.map (mk (span (Set.range r))) = h at w456038 w475049 un
  change _ * u.map (algebraMap A _) + w.map (algebraMap A _) = _ at w475049
  refine ⟨_, inferInstance, algebraMap A _, h, RingHom.etale_algebraMap.2 ⟨Algebra.FormallyEtale.iff_comp_bijective.2
    fun T _ _ K k => ?_, inferInstance⟩, RingHom.finite_algebraMap.2 w379032, w456038, w475049, un⟩
  let F : T ⧸ K →+* T := Ideal.Quotient.lift K (w124499 hp (w800181 p0 (algebraMap A T))) fun a g =>
    pow_eq_zero_of_le hp.two_le (Ideal.mem_bot.1 (k ▸ Ideal.pow_mem_pow g 2))
  have t : ∀ {S : Type} [CommRing S] [Algebra A S] (z : (P ⧸ span (Set.range r)) →ₐ[A] S), (∀ s, e S (h.map z.toRingHom) s = 0) ∧
      (h.map z.toRingHom).map (· ^ p) * u.map (algebraMap A S) + w.map (algebraMap A S) = h.map z.toRingHom := fun z =>
    ⟨fun s => by rw [nat, w456038, Matrix.map_zero _ (map_zero _)], by rw [← w857491, ← z.comp_algebraMap]; erw [← mp, w475049]⟩
  refine ⟨fun z z' g => AlgHom.coe_ringHom_injective ((un T _ _ (t z).1 (t z).2).unique ⟨z.comp_algebraMap, rfl⟩
    ⟨z'.comp_algebraMap, ?_⟩), fun z => ?_⟩
  · refine (t z').2.symm.trans (.trans ?_ (t z).2)
    congr 2; exact Matrix.ext fun a b => congrArg F (DFunLike.congr_fun g (h a b)).symm
  · have v1 : ((h.map z.toRingHom).map F * u.map (algebraMap A T) + w.map (algebraMap A T)).map (mk K) = h.map z.toRingHom := by
      rw [mp]; refine .trans ?_ (t z).2
      congr 2; refine Matrix.ext fun a b => ?_
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (z (h a b))
      exact (congrArg (fun c => mk K (F c)) hc).symm.trans ((map_pow (mk K) c p).trans (congrArg (· ^ p) hc))
    obtain ⟨y, ⟨w223984, y2⟩, -⟩ := un T _ _ (st T (algebraMap A T) ((h.map z.toRingHom).map F) fun s => by
      rw [nat, (t z).1, Matrix.map_zero _ (map_zero _)]) (by conv_rhs => rw [← v1]
                                                             rfl)
    exact ⟨⟨y, DFunLike.congr_fun w223984⟩, AlgHom.coe_ringHom_injective ((un _ _ _ (t z).1 (t z).2).unique
      ⟨AlgHom.comp_algebraMap _, (congrArg (·.map (mk K)) y2).trans v1⟩ ⟨z.comp_algebraMap, rfl⟩)⟩

end w581521.w556393.w570399
