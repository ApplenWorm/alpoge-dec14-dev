import P.M62870
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w795855
open Finset
open Module (finrank)

variable {A B E : ℝ} {x y : ℂ} {κ κ' : Type}
theorem w539048.mul (h : w539048 A x) (k : w539048 B y) : w539048 (A * B) (x * y) := by
  obtain ⟨d, d0, d1, d2⟩ := h
  obtain ⟨e, e0, e1, e2⟩ := k
  exact ⟨d * e, mul_ne_zero d0 e0, d1.mul e1, mul_mul_mul_comm d x e y ▸ d2.mul e2⟩
theorem w539048.add (h : w539048 A x) (k : w539048 B y) : w539048 (A * B * 2) (x + y) := by
  obtain ⟨d, d0, d1, d2⟩ := h
  obtain ⟨e, e0, e1, e2⟩ := k
  refine ⟨d * e, mul_ne_zero d0 e0, (d1.mul e1).mono (by linarith [(d1.mul e1).o153732]), ?_⟩
  convert (d2.mul e1).add (d1.mul e2) using 1 <;> ring
theorem w539048.v308409 (h : w539048 A x) : w539048 A x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | x0
  · rwa [inv_zero]
  obtain ⟨d, d0, d1, d2⟩ := h
  exact ⟨d * x, mul_ne_zero d0 x0, d2, by rwa [mul_inv_cancel_right₀ x0]⟩
theorem w539048.v784864 (h : w539048 A x) : IsIntegral ℚ x := by
  obtain ⟨d, d0, d1, d2⟩ := h
  exact inv_mul_cancel_left₀ d0 x ▸ (d1.1.tower_top (A := ℚ)).inv.mul d2.1.tower_top
theorem v339440 (h : 2 ≤ E) (c : ℕ) : (c : ℝ) ≤ E ^ c :=
  (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ _).trans (by gcongr)
theorem Z.int (h : 2 ≤ E) (z : ℤ) {c : ℕ} (l : z.natAbs ≤ c) : Z (E ^ c) z := ⟨isIntegral_algebraMap (x := z), fun σ => by
  rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]; exact (Nat.cast_le.2 l).trans (v339440 h c)⟩
theorem w539048.up (h : 2 ≤ E) {a b : ℕ} (l : a ≤ b) (k : w539048 (E ^ a) x) : w539048 (E ^ b) x := k.mono (pow_le_pow_right₀ (by linarith) l)

theorem w455305 (g : MvPolynomial κ ℚ) : ∃ c : ℕ, ∀ (E : ℝ) (x : κ → ℂ), 2 ≤ E → (∀ i, w539048 E (x i)) → w539048 (E ^ c) (MvPolynomial.aeval x g) := by
  induction g using MvPolynomial.induction_on with
  | C q => exact ⟨q.den + q.num.natAbs, fun E x h _ => ⟨(q.den : ℤ), by simp, .int h _ (Nat.le_add_right _ _), by
      convert Z.int h q.num (Nat.le_add_left _ _)
      rw [MvPolynomial.aeval_C, eq_ratCast]; exact_mod_cast q.den_mul_eq_num⟩⟩
  | add _ _ a b =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    exact ⟨a + b + 1, fun E x h k => by
      rw [map_add, pow_succ, pow_add]; exact ((ha E x h k).add (hb E x h k)).mono (by gcongr)⟩
  | mul_X _ i a => exact a.elim fun a ha => ⟨a + 1, fun E x h k => by
      rw [map_mul, MvPolynomial.aeval_X, pow_succ]; exact (ha E x h k).mul (k i)⟩

def w813283 : Prop := ∀ (B : ℝ) (F : Polynomial ℂ) (a : ℂ), F ≠ 0 → F.eval a = 0 → (∀ j, Z B (F.coeff j)) → w539048 (2 * B) a

theorem w022064 (lead : w813283) {P : Polynomial (MvPolynomial κ ℚ)} (m : P.Monic) : ∃ c : ℕ, ∀ (E : ℝ) (x : κ → ℂ) (w : ℂ), 2 ≤ E →
    (∀ i, w539048 E (x i)) → P.eval₂ (MvPolynomial.aeval x).toRingHom w = 0 → w539048 (E ^ c) w := by
  choose c hc using fun j => w455305 (P.coeff j)
  refine ⟨P.support.sup c * P.support.card + 1, fun E x w h k e => ?_⟩
  obtain ⟨D, w109557, D1, D2⟩ := den P.support fun j a => (hc j E x h k).up h (le_sup (f := c) a)
  refine (lead _ (.C D * P.map (MvPolynomial.aeval x).toRingHom) w (mul_ne_zero (Polynomial.C_ne_zero.2 w109557) (m.map _).ne_zero)
    (by rw [Polynomial.eval_mul, Polynomial.eval_map, e, mul_zero]) fun j => ?_).mono (by rw [pow_succ', pow_mul]; gcongr)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases a : j ∈ P.support
  · exact D2 j a
  · rw [Polynomial.notMem_support_iff.1 a, map_zero, mul_zero]; exact Z.v665726.mono D1.o153732

open IntermediateField in
theorem w397363 (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (s : Finset κ') (w : κ' → ℂ) (N : κ' → ℕ)
    (h : ∀ i, ∃ P : Polynomial k, P.Monic ∧ P.natDegree ≤ N i ∧ Polynomial.aeval (w i) P = 0) : ∃ k' : IntermediateField ℚ ℂ, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ (∏ i ∈ s, N i) * finrank ℚ k ∧ ∀ i ∈ s, w i ∈ k' := by
  have : ∃ L : IntermediateField k ℂ, FiniteDimensional k L ∧ finrank k L ≤ ∏ i ∈ s, N i ∧ ∀ i ∈ s, w i ∈ L := by
    induction s using cons_induction with
    | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
    | cons a s _ ih =>
      obtain ⟨L, _, l1, w079641⟩ := ih
      obtain ⟨P, p1, p2, w042049⟩ := h a
      have i : IsIntegral k (w a) := ⟨P, p1, w042049⟩
      have := adjoin.finiteDimensional i
      refine ⟨k⟮w a⟯ ⊔ L, inferInstance, (finrank_sup_le _ _).trans ?_, fun j m => (mem_cons.1 m).elim
        (fun e => e ▸ le_sup_left (α := IntermediateField k ℂ) (mem_adjoin_simple_self k _)) fun m => le_sup_right (α := IntermediateField k ℂ) (w079641 j m)⟩
      rw [prod_cons, adjoin.finrank i]
      exact Nat.mul_le_mul ((Polynomial.natDegree_le_natDegree (minpoly.min k _ p1 w042049)).trans p2) l1
  obtain ⟨L, _, l1, w079641⟩ := this
  have f : FiniteDimensional ℚ L := Module.Finite.trans k L
  exact ⟨L.restrictScalars ℚ, fun a m => L.algebraMap_mem ⟨a, m⟩, f,
    (Module.finrank_mul_finrank ℚ k L).symm.trans_le (by rw [mul_comm]; exact Nat.mul_le_mul_right _ l1), w079641⟩

theorem w974392 {A S : Type} [CommRing A] [CommRing S] [IsDomain S] [Algebra A S] [Algebra.IsIntegral A S] (x : A →+* ℂ)
    (h : RingHom.ker (algebraMap A S) ≤ RingHom.ker x) : ∃ χ : S →+* ℂ, ∀ a, χ (algebraMap A S a) = x a := by
  have := RingHom.ker_isPrime x
  obtain ⟨Q, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ h
  have : Q.LiesOver (RingHom.ker x) := ⟨e.symm⟩
  let := x.kerLift.toAlgebra
  have : FaithfulSMul (A ⧸ RingHom.ker x) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 x.kerLift_injective
  have : Module.IsTorsionFree (A ⧸ RingHom.ker x) (S ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  have : Module.IsTorsionFree (A ⧸ RingHom.ker x) ℂ := FaithfulSMul.to_isTorsionFree _ _
  let χ : S ⧸ Q →ₐ[A ⧸ RingHom.ker x] ℂ := IsAlgClosed.lift
  exact ⟨χ.toRingHom.comp (Ideal.Quotient.mk Q), fun a => χ.commutes (Ideal.Quotient.mk _ a)⟩

open MvPolynomial in
theorem gen {A : Type} [CommRing A] [Fintype κ'] (𝓡 : Set (MvPolynomial κ' A)) (𝔭 : Ideal A) [𝔭.IsPrime] : ∃ a ∉ 𝔭,
    ∃ P : κ' → Polynomial A, (∀ i, (P i).Monic) ∧ ∀ x : A →+* ℂ, 𝔭 ≤ RingHom.ker x → x a ≠ 0 → (∃ z, ∀ f ∈ 𝓡, eval₂Hom x z f = 0) →
      ∃ w : κ' → ℂ, (∀ i, (P i).eval₂ x (w i) = 0) ∧ ∀ f ∈ 𝓡, eval₂Hom x (fun i => w i * (x a)⁻¹) f = 0 := by
  classical
  by_cases h : (Ideal.span 𝓡 ⊔ 𝔭.map C).comap C ≤ 𝔭
  swap
  · obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 h
    refine ⟨a, a2, 1, fun _ => Polynomial.monic_one, fun x l x0 ⟨z, hz⟩ => (x0 ((eval₂Hom_C x z a).symm.trans ?_)).elim⟩
    exact sup_le (c := RingHom.ker (eval₂Hom x z)) (Ideal.span_le.2 hz)
      (Ideal.map_le_iff_le_comap.2 fun b m => (eval₂Hom_C x z b).trans (l m)) a1
  obtain ⟨Q, w087246, _, w105579⟩ := Ideal.exists_ideal_comap_le_prime 𝔭 _ h
  let g := algebraMap (MvPolynomial κ' A) Q.ResidueField
  let g₁ := Ideal.ResidueField.map 𝔭 Q C (le_antisymm (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans w087246)) w105579)
  let F := AlgebraicClosure 𝔭.ResidueField
  obtain ⟨ζ, hζ⟩ : (zeroLocus F (RingHom.ker (eval₂Hom g₁ fun i => g (X i)))).Nonempty := Set.nonempty_iff_ne_empty.2 fun e =>
    RingHom.ker_ne_top _ (Ideal.radical_eq_top.1 ((vanishingIdeal_zeroLocus_eq_radical (K := F) _).symm.trans (by
      rw [e, vanishingIdeal_empty])))
  have z : ∀ f ∈ 𝓡, aeval ζ f = 0 := fun f m => (aeval_map_algebraMap 𝔭.ResidueField ζ f).symm.trans (hζ _ ((DFunLike.congr_fun
    (ringHom_ext (f := (eval₂Hom g₁ fun i => g (X i)).comp (map (algebraMap A _))) (g := g) (fun a => by
      simp [g₁, g]) fun i => by simp) f).trans (Ideal.algebraMap_residueField_eq_zero.2 (w087246 (Ideal.mem_sup_left (Ideal.subset_span m))))))
  have : Algebra.IsAlgebraic (A ⧸ 𝔭) F := (IsFractionRing.comap_isAlgebraic_iff (K := 𝔭.ResidueField)).2 inferInstance
  obtain ⟨a, a0, ha⟩ := Algebra.IsAlgebraic.exists_integral_multiples (A ⧸ 𝔭) (univ.image ζ)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  let s := fun i => (⟨algebraMap A F a * ζ i, isIntegral_trans (A := A ⧸ 𝔭) _ (by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ 𝔭) F, ← Algebra.smul_def]; exact ha _ (mem_image_of_mem _ (mem_univ i)))⟩ : integralClosure A F)
  choose P p1 p2 using fun i => integralClosure.isIntegral (s i)
  refine ⟨a, mt Ideal.Quotient.eq_zero_iff_mem.2 a0, P, p1, fun x l x0 _ => ?_⟩
  obtain ⟨χ, hχ⟩ := w974392 (S := integralClosure A F) x fun b m => l (Ideal.algebraMap_residueField_eq_zero.1
    ((algebraMap 𝔭.ResidueField F).injective ((congrArg Subtype.val m).trans (map_zero _).symm)))
  refine ⟨fun i => χ (s i), fun i => ?_, fun f m => ?_⟩
  · rw [← show χ.comp _ = x from RingHom.ext hχ, ← Polynomial.hom_eval₂, p2, map_zero]
  have : ∀ f : MvPolynomial κ' A, ∃ (n : ℕ) (u : integralClosure A F), u.1 = algebraMap A F a ^ n * aeval ζ f ∧
      χ u = x a ^ n * eval₂Hom x (fun i => χ (s i) * (x a)⁻¹) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C b => exact ⟨0, algebraMap A _ b, by simp, by simp [hχ]⟩
    | add _ _ i j =>
      obtain ⟨n, u, u1, w780697⟩ := i
      obtain ⟨n', v, v1, v2⟩ := j
      refine ⟨n + n', algebraMap A _ a ^ n' * u + algebraMap A _ a ^ n * v, ?_, by simp only [map_add, map_mul, map_pow, hχ, w780697, v2]; ring⟩
      show algebraMap A F a ^ n' * u.1 + algebraMap A F a ^ n * v.1 = _
      rw [u1, v1, map_add]; ring
    | mul_X _ j i =>
      obtain ⟨n, u, u1, w780697⟩ := i
      refine ⟨n + 1, u * s j, ?_, by rw [map_mul, map_mul, w780697, eval₂Hom_X']; field_simp; ring⟩
      show u.1 * (algebraMap A F a * ζ j) = _
      rw [u1, map_mul, aeval_X]; ring
  obtain ⟨n, u, u1, w780697⟩ := this f
  rw [z f m, mul_zero] at u1
  rw [show u = 0 from Subtype.ext u1, map_zero] at w780697
  exact (mul_eq_zero.1 w780697.symm).resolve_left (pow_ne_zero n x0)

open MvPolynomial in
theorem w624156 (lead : w813283) (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)) : ∃ c : ℕ, ∀ (x : κ → ℂ)
    (k : IntermediateField ℚ ℂ) (E : ℝ), FiniteDimensional ℚ k → 2 ≤ E → (∀ i, x i ∈ k ∧ w539048 E (x i)) →
    (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0) → ∃ (z : κ' → ℂ) (k' : IntermediateField ℚ ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
      finrank ℚ k' ≤ c * finrank ℚ k ∧ (∀ i, z i ∈ k' ∧ w539048 (E ^ c) (z i)) ∧ ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0 := by
  let S := fun (T : (κ → ℂ) → Prop) => ∃ c : ℕ, ∀ (x : κ → ℂ) (k : IntermediateField ℚ ℂ) (E : ℝ), T x → FiniteDimensional ℚ k → 2 ≤ E →
    (∀ i, x i ∈ k ∧ w539048 E (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0) → ∃ (z : κ' → ℂ) (k' : IntermediateField ℚ ℂ),
      k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ (∀ i, z i ∈ k' ∧ w539048 (E ^ c) (z i)) ∧
        ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0
  have un : ∀ T T₁ T₂, S T₁ → S T₂ → (∀ x, T x → T₁ x ∨ T₂ x) → S T := fun T T₁ T₂ ⟨a, ha⟩ ⟨b, hb⟩ h =>
    ⟨max a b, fun x k E t f e i s => by
      rcases h x t with t | t
      · obtain ⟨z, k', r1, r2, w080042, w773159, w126696⟩ := ha x k E t f e i s
        exact ⟨z, k', r1, r2, w080042.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), fun i => ⟨(w773159 i).1, (w773159 i).2.up e (le_max_left _ _)⟩, w126696⟩
      · obtain ⟨z, k', r1, r2, w080042, w773159, w126696⟩ := hb x k E t f e i s
        exact ⟨z, k', r1, r2, w080042.trans (Nat.mul_le_mul_right _ (le_max_right _ _)), fun i => ⟨(w773159 i).1, (w773159 i).2.up e (le_max_right _ _)⟩, w126696⟩⟩
  let w321856 : MvPolynomial (κ ⊕ κ') ℚ →ₐ[ℚ] MvPolynomial κ' (MvPolynomial κ ℚ) := aeval (Sum.elim (fun i => C (X i)) X)
  have ce : ∀ (x : κ → ℂ) z, (∀ f ∈ w321856 '' 𝓡, eval₂Hom (aeval x).toRingHom z f = 0) ↔ ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0 := fun x z =>
    Set.forall_mem_image.trans (forall₂_congr fun f _ => by
      rw [show eval₂Hom (aeval x).toRingHom z (w321856 f) = aeval (Sum.elim x z) f from DFunLike.congr_fun (ringHom_ext'
        (f := (eval₂Hom (aeval x).toRingHom z).comp w321856.toRingHom) (g := (aeval (Sum.elim x z)).toRingHom) (Subsingleton.elim _ _) (by
          rintro (i | i) <;> simp [w321856])) f])
  have : ∀ I : Ideal (MvPolynomial κ ℚ), S fun x => I ≤ RingHom.ker (aeval x).toRingHom := IsNoetherian.induction fun I ih => by
    have ad : ∀ a ∉ I, S fun x => I ⊔ .span _ {a} ≤ RingHom.ker (aeval x).toRingHom := fun a m =>
      ih _ (Submodule.lt_sup_iff_notMem.2 m)
    have le : ∀ (a) (J : Ideal (MvPolynomial κ ℚ)), I ≤ J → a ∈ J → I ⊔ .span _ {a} ≤ J := fun a J l m =>
      sup_le l ((Ideal.span_singleton_le_iff_mem _).2 m)
    by_cases p : Ideal.IsPrime I
    swap
    · rcases Ideal.not_isPrime_iff.1 p with rfl | ⟨a, a1, b, w747348, m⟩
      · exact ⟨0, fun x _ _ t => (RingHom.ker_ne_top _ (top_le_iff.1 t)).elim⟩
      exact un _ _ _ (ad a a1) (ad b w747348) fun x t => ((RingHom.ker_isPrime _).mem_or_mem (t m)).imp (le a _ t) (le b _ t)
    obtain ⟨a, a1, P, p1, p2⟩ := gen (w321856 '' 𝓡) I
    refine un _ _ (fun x => I ≤ RingHom.ker (aeval x).toRingHom ∧ aeval x a ≠ 0) (ad a a1) ?_ fun x t =>
      (em (aeval x a = 0)).imp (le a _ t) (And.intro t)
    choose c hc using fun i => w022064 lead (p1 i)
    obtain ⟨b, hb⟩ := w455305 a
    refine ⟨univ.sup c + b + ∏ i, (P i).natDegree, fun x k E t _ e i s => ?_⟩
    obtain ⟨w, w247127, w187560⟩ := p2 _ t.1 t.2 (s.imp fun z => (ce x z).2)
    let x' : MvPolynomial κ ℚ →ₐ[ℚ] k := aeval fun j => ⟨x j, (i j).1⟩
    have w379932 : (algebraMap k ℂ).comp x'.toRingHom = (aeval x).toRingHom := ringHom_ext' (Subsingleton.elim _ _) fun j => by simp [x']
    obtain ⟨k', w456038, w475049, w303567, w824431⟩ := w397363 k univ w _ fun j => ⟨_, (p1 j).map x'.toRingHom, Polynomial.natDegree_map_le, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, w379932, w247127]⟩
    refine ⟨_, k', w456038, w475049, w303567.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun j => ⟨mul_mem (w824431 j (mem_univ j))
      (inv_mem (w456038 (w379932 ▸ (x' a).2))), w539048.up e (Nat.le_add_right _ _) ?_⟩, (ce x _).1 w187560⟩
    rw [pow_add]
    exact ((hc j E x _ e (fun l => (i l).2) (w247127 j)).up e (le_sup (mem_univ j))).mul (hb E x e fun l => (i l).2).v308409
  exact (this ⊥).imp fun c h x k E => h x k E bot_le

theorem v847862 {X : ℝ} (h : 2 ≤ X) : 2 ≤ X.exp := by linarith [Real.add_one_le_exp X]
theorem w569601 {X : ℝ} (h : 2 ≤ X) (D c : ℕ) : X.exp ^ c ≤ ((D + X) ^ (c + 1)).exp := by
  have := D.cast_nonneg (α := ℝ)
  rw [← Real.exp_nat_mul, pow_succ]
  gcongr
  exacts [v339440 (by linarith) c, by linarith]

theorem w897455 {n : Type} [Fintype n] (V : Submodule ℂ (n → ℂ)) :
    ∃ I : Set n, (∀ v ∈ V, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ w : n → ℂ, ∃ v ∈ V, ∀ i ∈ I, v i = w i := by
  obtain ⟨ι, a, a1, a2, a3⟩ := exists_linearIndependent' ℂ (fun k => (LinearMap.proj k).comp V.subtype : n → Module.Dual ℂ V)
  have := Fintype.ofInjective a a1
  have i : Function.Injective ((LinearMap.funLeft ℂ ℂ a).comp V.subtype) := (injective_iff_map_eq_zero _).2 fun z e =>
    Subtype.ext (funext fun k => (Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ z))).2
      (Set.range_subset_iff.2 fun j => congrFun e j) (a2.ge (Submodule.subset_span ⟨k, rfl⟩)))
  refine ⟨Set.range a, fun v m h => congrArg Subtype.val ((injective_iff_map_eq_zero _).1 i ⟨v, m⟩ (funext fun j => h _ ⟨j, rfl⟩)), fun w => ?_⟩
  obtain ⟨v, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (LinearMap.finrank_le_finrank_of_injective i)
    (by simpa using a3.fintype_card_le_finrank))).1 i (w ∘ a)
  exact ⟨v, v.2, by rintro _ ⟨j, rfl⟩; exact congrFun e j⟩

open IntermediateField in
theorem w046201 (aut : ∀ (L : Type) [Field L] [NumberField L] (j τ : L →+* ℂ), ∃ s : ℂ ≃+* ℂ, ∀ y, s (j y) = τ y)
    (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (i : IsIntegral ℚ x) (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ x = x) : x ∈ k := by
  have i' : IsIntegral k x := i.tower_top
  have := adjoin.finiteDimensional i'
  have : NumberField k⟮x⟯ := { to_finiteDimensional := Module.Finite.trans k _ }
  have c : Fintype.card (k⟮x⟯ →ₐ[k] ℂ) = 1 := Fintype.card_eq_one_iff.2 ⟨val _, fun τ => by
    obtain ⟨σ, e⟩ := aut _ (algebraMap k⟮x⟯ ℂ) τ
    refine adjoin_algHom_ext k ?_
    rintro _ rfl
    exact (e _).symm.trans (h σ fun a m => (e (algebraMap k _ ⟨a, m⟩)).trans (τ.commutes _))⟩
  rw [AlgHom.card, finrank_adjoin_simple_eq_one_iff, mem_bot] at c
  obtain ⟨a, rfl⟩ := c
  exact a.2

open MvPolynomial Matrix in
theorem proj (lead : w813283) (aut : ∀ (L : Type) [Field L] [NumberField L] (j τ : L →+* ℂ), ∃ s : ℂ ≃+* ℂ, ∀ y, s (j y) = τ y)
    (ι n : Type) [Fintype ι] [Fintype n] : ∃ c : ℕ, ∀ (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ), FiniteDimensional ℚ k →
      2 ≤ E → (∀ l i j, w539048 E (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
      ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ w539048 (E ^ (c + 1)) (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  choose c hc using fun (I : Set n) (j : n) => w624156 lead (ι × n × n) n
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I)
  refine ⟨univ.sup c.uncurry, fun k E L _ e h g => ?_⟩
  obtain ⟨I, w774279, w932084⟩ := w897455 (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at w774279 w932084
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (w774279 _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, w539048 (E ^ c I j) (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, w617143, w020316⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).v784864)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((w932084 _).imp fun v => (q v).2)
    exact ⟨z, fun i => (w617143 i).2, (q z).1 w020316⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨w046201 aut k (v1 j i).v784864 fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    (v1 j i).up e ((le_sup (f := c.uncurry) (mem_univ (I, j))).trans (Nat.le_succ _))⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

open Matrix in
theorem w661075 {n : Type} [Fintype n] [DecidableEq n] {q q' : Matrix n n ℂ} (u : IsUnit q) (u' : IsUnit q') (W : Submodule ℂ (n → ℂ))
    (h : ∀ v, q *ᵥ v ∈ W → q' *ᵥ v ∈ W) (v : n → ℂ) (m : q' *ᵥ v ∈ W) : q *ᵥ v ∈ W := by
  have e : ∀ w, q *ᵥ q⁻¹ *ᵥ w = w := fun w => by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det q).1 u), one_mulVec]
  have i := mulVec_injective_iff_isUnit.2 u'
  obtain ⟨w, k⟩ := LinearMap.surjective_of_injective (f := (q'.mulVecLin.comp q⁻¹.mulVecLin).restrict (p := W) (q := W)
    fun w a => h _ ((e w).symm ▸ a)) (fun a b k => Subtype.ext ((e _).symm.trans ((congrArg _ (i (congrArg Subtype.val k))).trans (e _)))) ⟨_, m⟩
  exact i (congrArg Subtype.val k) ▸ (e w).symm ▸ w.2

theorem v498322 {α β : Type} [Zero β] {c : ℕ} (s : List (α × β)) (h : s.length ≤ c) :
    ∃ (w : List (α × Fin c)) (z : Fin c → β), s = w.map fun p => (p.1, z p.2) :=
  ⟨List.ofFn fun j : Fin s.length => (s[j].1, j.castLE h), fun j => if k : j.1 < s.length then s[j.1].2 else 0,
    List.ext_getElem (by simp) fun i k _ => by simp [k]⟩
end w581521.w438664.w795855
