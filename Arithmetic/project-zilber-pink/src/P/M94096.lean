import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.v974137.T
open Polynomial TensorProduct
open scoped Pointwise
variable {G B : Type} [Group G] [Finite G] [CommRing B] [MulSemiringAction G B]

section
variable {S k : Type} [CommRing S] [CommRing k] [IsDomain k] (j : S →+* B) (φ : B →+* k)
  (ψ : S →+* k) (inj : ∀ s, j s = 0 → ψ s = 0) (h : ∀ b, (∀ g : G, g • b = b) → ∃ s, j s = b ∧ ψ s = φ b)
include inj h
theorem w879544 (s : S) : ∃ g : G, ψ s = φ (g • j s) := by
  haveI := Fintype.ofFinite G
  choose c c1 c2 using fun n => h _ fun g => MulSemiringAction.smul_coeff_charpoly (j s) n g
  have e := MulSemiringAction.eval_charpoly G (j s)
  rw [eval_eq_sum_range] at e
  simp only [← c1, ← map_pow, ← map_mul, ← map_sum] at e
  have e' := inj _ e
  simp only [map_sum, map_mul, map_pow, c2] at e'
  rw [← eval₂_eq_sum_range, MulSemiringAction.charpoly_eq, eval₂_finset_prod, Finset.prod_eq_zero_iff] at e'
  obtain ⟨g, -, e'⟩ := e'
  exact ⟨g, by simpa [sub_eq_zero] using e'⟩
theorem conj : ∃ g : G, ∀ s, ψ s = φ (g • j s) := by
  classical
  haveI := Fintype.ofFinite G
  by_contra! hc
  choose s hs using hc
  obtain ⟨e, he⟩ := Countable.exists_injective_nat G
  obtain ⟨g, a⟩ := w879544 (G := G) (mapRingHom j) (mapRingHom φ) (mapRingHom ψ) (fun s z => Polynomial.ext fun n =>
    (coeff_map ψ n).trans (inj _ ((coeff_map j n).symm.trans (congrArg (coeff · n) z)))) (fun b hb => by
    choose c c1 c2 using fun n => h (b.coeff n) fun g => by rw [← coeff_smul, hb]
    refine ⟨∑ n ∈ b.support, monomial n (c n), ?_, ?_⟩ <;> conv_rhs => rw [b.as_sum_support]
    all_goals simp only [map_sum, coe_mapRingHom, map_monomial, c1, c2]) (∑ g, monomial (e g) (s g))
  refine hs g ?_
  simpa [coeff_monomial, he.eq_iff] using congrArg (coeff · (e g)) a
end

theorem w050328 (q : Ideal B) [IsDomain B] [hq : q.IsPrime] (i : ∀ (g : G) b, g • b - b ∈ q) (n : (Nat.card G : B) ∉ q)
    (h : ∀ b, b ≠ 0 → ∃ c s u, (∀ g : G, g • c = c) ∧ s ∉ q ∧ u ∉ q ∧ s * b = c * u) (g : G) (x : B) : g • x = x := by
  classical
  haveI := Fintype.ofFinite G
  by_contra ne
  obtain ⟨c, s, u, a, hs, hu, e⟩ := h _ (sub_ne_zero.2 ne)
  have m : ∀ (g : G) b, Ideal.Quotient.mk q (g • b) = Ideal.Quotient.mk q b := fun g b => Ideal.Quotient.eq.2 (i g b)
  have c0 : c ≠ 0 := fun z => mul_ne_zero (fun z : s = 0 => hs (z ▸ q.zero_mem)) (sub_ne_zero.2 ne) (by rw [e, z, zero_mul])
  have e1 : (∏ t : G, t • s) * (g • x - x) = c * (u * ∏ t ∈ Finset.univ.erase (1 : G), t • s) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 1), one_smul, mul_assoc, e]; ring
  have e2 := congrArg (fun b => ∑ t : G, t • b) e1
  simp only [smul_mul' _ c, smul_mul' _ (∏ t : G, t • s), Finset.smul_prod_perm, a, ← Finset.mul_sum, smul_sub, Finset.sum_sub_distrib,
    smul_smul] at e2
  rw [Fintype.sum_equiv (Equiv.mulRight g) (fun t => (t * g) • x) (fun t => t • x) fun _ => rfl, sub_self, mul_zero, eq_comm,
    mul_eq_zero, or_iff_right c0] at e2
  have w694113 := congrArg (Ideal.Quotient.mk q) e2
  simp only [map_sum, m, map_mul, map_prod, Finset.sum_const, Finset.prod_const, map_zero, nsmul_eq_mul, mul_eq_zero] at w694113
  rcases w694113 with z | z | z
  · exact n (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast, Nat.card_eq_fintype_card]; exact z))
  · exact hu (Ideal.Quotient.eq_zero_iff_mem.1 z)
  · exact hs (Ideal.Quotient.eq_zero_iff_mem.1 (pow_eq_zero_iff'.1 z).1)

variable {A : Type} [CommRing A] [Algebra A B]
omit [Finite G] in
theorem v537254 (tr : B →ₗ[A] A) {ι : Type} [Fintype ι] (x y : ι → B) (h1 : ∀ b, ∑ i, tr (b * y i) • x i = b)
    (h2 : ∀ b, ∑ i, tr (x i * b) • y i = b) (h3 : ∑ i, x i * y i = 1) : Algebra.Etale A B ∧ Module.Finite A B := by
  have sp : Fintype.linearCombination A x ∘ₗ LinearMap.pi (fun i => tr ∘ₗ LinearMap.mulRight A (y i)) = .id := LinearMap.ext h1
  haveI := Module.Finite.of_surjective (Fintype.linearCombination A x) fun b => ⟨_, LinearMap.congr_fun sp b⟩
  haveI := Module.Projective.of_split _ _ sp
  haveI := Module.finitePresentation_of_projective A B
  haveI : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.iff_exists_tensorProduct.2 ⟨∑ i, x i ⊗ₜ y i, fun b => by
    rw [sub_mul, sub_eq_zero]
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [Finset.sum_congr rfl fun i _ => congrArg (x i ⊗ₜ[A] ·) (h2 (b * y i)).symm,
      Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[A] y i) (h1 (b * x i)).symm]
    simp only [tmul_sum, sum_tmul, tmul_smul, ← smul_tmul']
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm], by simpa using h3⟩
  exact ⟨.of_formallyUnramified_of_flat, inferInstance⟩
omit [Finite G] [Algebra A B] in
theorem w536884 (f : A →+* B) (s a : A) : Localization.awayMap f s (algebraMap A _ a) = algebraMap B _ (f a) :=
  IsLocalization.map_eq _ a
omit [Finite G] [Algebra A B] in
theorem w183867 {f : A →+* B} {s : A} (h : (Localization.awayMap f s).Etale) :
    ((algebraMap B (Localization.Away (f s))).comp f).Etale := by
  rw [show (algebraMap B _).comp f = (Localization.awayMap f s).comp (algebraMap A _) from (IsLocalization.map_comp _).symm]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 (.of_isLocalizationAway s)) h
omit [Finite G] [Algebra A B] in
theorem w330748 {f : A →+* B} (h : f.Etale) {V : Type} [CommRing V] [IsDomain V] (I : Ideal V) (hI : I ≠ ⊤) (φ ψ : B →+* V)
    (e : φ.comp f = ψ.comp f) (c : ∀ b, φ b - ψ b ∈ I) : φ = ψ := by
  letI := f.toAlgebra
  letI := (φ.comp f).toAlgebra
  haveI : Algebra.Etale A B := RingHom.etale_algebraMap.1 h
  obtain ⟨t, a, b⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 (inferInstance : Algebra.FormallyUnramified A B)
  let χ := Algebra.TensorProduct.productMap (⟨φ, fun _ => rfl⟩ : B →ₐ[A] V) ⟨ψ, fun a => (RingHom.congr_fun e a).symm⟩
  have k : ∀ u, φ (Algebra.TensorProduct.lmul' A u) - χ u ∈ I := fun u => by
    induction u with
    | tmul x y => simpa [χ, ← mul_sub] using I.mul_mem_left (φ x) (c y)
    | add x y p q => simpa only [map_add, add_sub_add_comm] using I.add_mem p q
  refine RingHom.ext fun s => ?_
  have := congrArg χ (a s)
  rw [map_mul, map_zero, mul_eq_zero, or_iff_left fun z => hI ((Ideal.eq_top_iff_one I).2 (by simpa [b, z] using k t))] at this
  exact (by simpa [χ, sub_eq_zero] using this : ψ s = φ s).symm

variable [Algebra.IsInvariant A B G] [SMulCommClass G A B]
theorem v105279 (q y : Ideal B) [q.IsPrime] [y.IsPrime] (h : q.under A ≤ y.under A) : ∃ g : G, ∀ b ∈ q, g • b ∈ y := by
  haveI := Algebra.IsInvariant.isIntegral A B G
  obtain ⟨Q, l, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (y.under A) q h
  obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G Q y e
  exact ⟨g, fun b m => Ideal.smul_mem_pointwise_smul g b Q (l m)⟩
theorem star (q c y : Ideal B) [q.IsPrime] [c.IsPrime] [y.IsPrime] (l : q.under A ≤ c.under A) (l' : q.under A ≤ y.under A)
    (Φ : B →+* B) (w067924 : ∀ (g : G) b, Φ (g • b) = g • Φ b) (base : ∀ a, Φ (algebraMap A B a) - algebraMap A B a ∈ q)
    (fr : ∀ g : G, (∀ b, g • b - b ∈ c) → g = 1) (pt : ∀ b, Φ b - b ∈ c) (b : B) : Φ b - b ∈ y := by
  obtain ⟨g, a⟩ := conj (G := G) (.id B) (Ideal.Quotient.mk q) ((Ideal.Quotient.mk q).comp Φ) (by rintro _ rfl; simp) fun b h => by
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) b h
    exact ⟨_, rfl, Ideal.Quotient.eq.2 (base a)⟩
  have k : ∀ (z : Ideal B) (t : G), (∀ b ∈ q, t • b ∈ z) → ∀ b, Φ b - (t * g * t⁻¹) • b ∈ z := fun z t h b => by
    simpa [smul_sub, ← w067924, mul_smul] using h _ (Ideal.Quotient.eq.1 (a (t⁻¹ • b)))
  obtain ⟨t, h⟩ := v105279 (G := G) q c l
  obtain ⟨t', h'⟩ := v105279 (G := G) q y l'
  have := fr _ fun b => by simpa using c.sub_mem (pt b) (k c t h b)
  simpa [show g = 1 by simpa using this] using k y t' h' b
theorem w739387 (q : Ideal B) [hq : q.IsPrime] {z : B} (w277309 : z ∈ q) (h : ∀ g : G, (∀ b, g • b - b ∈ q) → g • z = z) :
    ∃ s ∉ q, s * z ∈ (q.under A).map (algebraMap A B) := by
  classical
  let H := q.inertia G
  haveI := Fintype.ofFinite (G ⧸ H)
  haveI := Fintype.ofFinite G
  haveI := Algebra.IsInvariant.isIntegral A B G
  have out : ∀ (g : G) (b : B), (∀ t ∈ H, t • b = b) → (g : G ⧸ H).out • b = g • b := fun g b a => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [e, mul_smul, a _ t.2]
  have sep : ∀ g : G, ∃ b : B, (∀ t ∈ H, t • b = b) ∧ (g ∉ H → g • b - b ∉ q) := fun g => by
    by_contra! c
    obtain ⟨t, e⟩ := conj (G := H) (.id B) (Ideal.Quotient.mk q) ((Ideal.Quotient.mk q).comp
      (MulSemiringAction.toRingHom G B g)) (by rintro _ rfl; simp) fun b a => ⟨b, rfl, Ideal.Quotient.eq.2 (c b fun t m => a ⟨t, m⟩).2⟩
    exact (c 0 fun t _ => smul_zero t).1 fun b => by simpa [Subgroup.smul_def] using q.add_mem (Ideal.Quotient.eq.1 (e b)) (t.2 b)
  choose b w747348 w583709 using sep
  have w000418 : ∀ g : G, ∃ s ∉ q, g • (s * z) ∈ q := fun g => by
    by_cases c : g⁻¹ • q ≤ q
    · have e : g⁻¹ • q = q := by
        by_contra ne
        exact (Ideal.IsIntegral.comap_lt_comap (R := A) (lt_of_le_of_ne c ne)).ne (Ideal.under_smul A q g⁻¹)
      exact ⟨1, (Ideal.ne_top_iff_one q).1 hq.ne_top, by rw [one_mul, ← Ideal.mem_inv_pointwise_smul_iff, e]; exact w277309⟩
    · obtain ⟨s, a, a'⟩ := SetLike.not_le_iff_exists.1 c
      exact ⟨s, a', by rw [smul_mul']; exact q.mul_mem_right _ (Ideal.mem_inv_pointwise_smul_iff.1 a)⟩
  choose s s1 s2 using w000418
  have key : ∀ (T : Finset (G ⧸ H)) (w : B), (∀ t ∈ H, t • w = w) → (∀ g : G, g • w ∈ q) →
      ∑ c : G ⧸ H, (∏ d ∈ T, (d.out • b d.out - c.out • b d.out)) * c.out • w ∈ (q.under A).map (algebraMap A B) := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      intro w a a'
      obtain ⟨u, e⟩ := Algebra.IsInvariant.isInvariant (A := A) (∑ c : G ⧸ H, c.out • w) fun g : G => by
        rw [Finset.smul_sum]
        refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun c => ?_
        rw [← mul_smul, ← out _ w a, ← smul_eq_mul, MulAction.Quotient.coe_smul_out]; rfl
      simp only [Finset.prod_empty, one_mul, ← e]
      exact Ideal.mem_map_of_mem _ (show algebraMap A B u ∈ q from e ▸ sum_mem fun c _ => a' _)
    | insert d T n ih =>
      intro w a a'
      have := sub_mem (Ideal.mul_mem_left _ (d.out • b d.out) (ih w a a')) (ih (b d.out * w)
        (fun t m => by rw [smul_mul', a t m, w747348 _ t m]) fun g => by rw [smul_mul']; exact q.mul_mem_left _ (a' g))
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at this
      convert this using 2 with c
      rw [Finset.prod_insert n, smul_mul']; ring
  have fx : ∀ t ∈ H, t • ((∏ r : H, r • ∏ g, s g) * z) = (∏ r : H, r • ∏ g, s g) * z := fun t m => by
    rw [smul_mul', h t m]; exact congrArg (· * z) (Finset.smul_prod_perm _ (⟨t, m⟩ : H))
  have := key (Finset.univ.erase ((1 : G) : G ⧸ H)) _ fx fun g => by
    obtain ⟨r, e⟩ := (Finset.dvd_prod_of_mem s (Finset.mem_univ g)).trans ((one_smul H (∏ g, s g)).symm.dvd.trans
      (Finset.dvd_prod_of_mem (fun r : H => r • ∏ g, s g) (Finset.mem_univ 1)))
    rw [e, mul_right_comm, smul_mul']; exact q.mul_mem_right _ (s2 g)
  rw [Finset.sum_eq_single ((1 : G) : G ⧸ H) (fun c _ n => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n, Finset.mem_univ c⟩) (sub_self _), zero_mul]) (by simp), out 1 _ fx, one_smul,
    ← mul_assoc] at this
  refine ⟨_, fun m => ?_, this⟩
  rcases hq.mem_or_mem m with m | m <;> obtain ⟨d, a, m⟩ := hq.prod_mem_iff.1 m
  · rw [out 1 _ (w747348 _), one_smul] at m
    exact w583709 _ (fun k => (Finset.mem_erase.1 a).1 (d.out_eq'.symm.trans (QuotientGroup.eq.2 (by simpa using k)))) m
  · obtain ⟨g, -, m⟩ := hq.prod_mem_iff.1 (show ∏ g, s g ∈ q by simpa [Subgroup.smul_def] using q.sub_mem m (d.2 (∏ g, s g)))
    exact s1 g m

variable [FaithfulSMul A B]
theorem w760299 (s : A) (h : ∀ g : G, g ≠ 1 → ∀ q : Ideal B, q.IsPrime → (∀ b, g • b - b ∈ q) → algebraMap A B s ∈ q)
    (A' B' : Type) [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra B B'] [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B']
    [IsScalarTower A B B'] [IsLocalization.Away s A'] [IsLocalization.Away (algebraMap A B s) B'] :
    Algebra.Etale A' B' ∧ Module.Finite A' B' := by
  classical
  haveI := Fintype.ofFinite G
  let ev (g : G) : B ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.productMap (.id A B) (MulSemiringAction.toAlgHom A B g)
  have : ∀ g : G, ∃ (t : B ⊗[A] B) (n : ℕ), ev 1 t = algebraMap A B s ^ n ∧ (g ≠ 1 → ev g t = 0) := fun g => by
    by_cases c : g = 1
    · exact ⟨1, 0, by simp, fun n => absurd c n⟩
    obtain ⟨n, m⟩ : algebraMap A B s ∈ ((RingHom.ker (ev g)).map (ev 1)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun {q} ⟨l, p⟩ => h g c q p fun b => l ?_
      simpa [ev] using Ideal.mem_map_of_mem (ev 1) (show (g • b) ⊗ₜ 1 - 1 ⊗ₜ b ∈ RingHom.ker (ev g) by simp [ev, RingHom.mem_ker])
    obtain ⟨t, a, e⟩ := (Ideal.mem_map_iff_of_surjective (ev 1) fun b => ⟨b ⊗ₜ 1, by simp [ev]⟩).1 m
    exact ⟨t, n, e, fun _ => a⟩
  choose t n t1 t2 using this
  obtain ⟨S, e⟩ := TensorProduct.exists_finset (∏ g, t g)
  have k : ∀ g : G, ∑ i : S, i.1.1 * g • i.1.2 = if g = 1 then algebraMap A B (s ^ ∑ g, n g) else 0 := fun g => by
    have := congrArg (ev g) e
    rw [map_prod, map_sum, ← Finset.sum_coe_sort] at this
    refine this.symm.trans ?_
    split_ifs with c
    · simp only [c, t1, Finset.prod_pow_eq_pow_sum, map_pow]
    · exact Finset.prod_eq_zero (Finset.mem_univ g) (t2 g c)
  choose tr w592256 using fun b : B => Algebra.IsInvariant.isInvariant (A := A) (∑ g : G, g • b) fun g : G => by
    rw [Finset.smul_sum]; exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => (mul_smul _ _ _).symm
  have inj := FaithfulSMul.algebraMap_injective A B
  let T : B →ₗ[A] A := ⟨⟨tr, fun a b => inj (by simp [w592256, Finset.sum_add_distrib])⟩, fun a b => inj (by
    simp only [w592256, smul_eq_mul, map_mul, RingHom.id_apply, ← Algebra.smul_def, Finset.smul_sum, smul_comm])⟩
  have h1 : ∀ b, ∑ i : S, tr (b * i.1.2) • i.1.1 = s ^ (∑ g, n g) • b := fun b => by
    simp only [Algebra.smul_def, w592256, Finset.sum_mul, smul_mul']
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm (_ • _) (Prod.fst _), ← Finset.mul_sum, k]
    simp [mul_comm]
  have h2 : ∀ b, ∑ i : S, tr (i.1.1 * b) • i.1.2 = s ^ (∑ g, n g) • b := fun b => by
    have k' := fun g : G => congrArg (g • ·) (k g⁻¹)
    simp only [Finset.smul_sum, smul_mul', smul_inv_smul] at k'
    simp only [Algebra.smul_def, w592256, Finset.sum_mul, smul_mul']
    rw [Finset.sum_comm]
    simp only [mul_right_comm _ (_ • b), ← Finset.sum_mul, k']
    rw [Finset.sum_eq_single 1 (fun g _ c => by simp [c]) (by simp)]
    simp
  obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := A') s).pow (∑ g, n g)
  let f := (IsScalarTower.toAlgHom A B B').toLinearMap
  let T' := IsLocalizedModule.mapExtendScalars (.powers s) f (Algebra.linearMap A A') A' T
  have e' : ∀ b, T' (algebraMap B B' b) = algebraMap A A' (tr b) := IsLocalizedModule.map_apply (.powers s) f _ T
  have ext : ∀ (x y : S → B), (∀ b, ∑ i, tr (b * y i) • x i = s ^ (∑ g, n g) • b) →
      ∀ b, ∑ i, T' (b * algebraMap B B' (y i)) • algebraMap B B' (x i) = u.1 • b := fun x y a b => by
    induction b using (IsLocalizedModule.isBaseChange (.powers s) A' f).inductionOn with
    | tmul b => simpa only [f, map_sum, map_smul, hu, ← map_pow, algebraMap_smul, AlgHom.toLinearMap_apply,
        IsScalarTower.toAlgHom_apply, ← map_mul, e'] using congrArg f (a b)
    | smul c b a => rw [smul_comm, ← a, Finset.smul_sum]; simp only [smul_mul_assoc, map_smul, smul_assoc]
    | add b b' a a' => simp only [add_mul, map_add, add_smul, Finset.sum_add_distrib, a, a', smul_add]
  refine v537254 T' (fun i : S => u⁻¹.1 • algebraMap B B' i.1.1) (fun i => algebraMap B B' i.1.2) (fun b => ?_) (fun b => ?_) ?_
  · simp only [smul_comm _ u⁻¹.1, ← Finset.smul_sum]
    rw [ext _ _ h1, smul_smul, u.inv_mul, one_smul]
  · simp only [mul_smul_comm, map_smul, smul_assoc, ← Finset.smul_sum, mul_comm _ b]
    rw [ext (·.1.2) (·.1.1) fun b => by simpa only [mul_comm b] using h2 b, smul_smul, u.inv_mul, one_smul]
  · have := k 1
    simp only [one_smul, if_true] at this
    simp only [smul_mul_assoc, ← Finset.smul_sum, ← map_mul, ← map_sum, this, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A A' B', map_pow, ← hu, Algebra.smul_def, ← map_mul, u.inv_mul, map_one]
theorem w449936 (s : A) (h : ∀ g : G, g ≠ 1 → ∀ q : Ideal B, q.IsPrime → (∀ b, g • b - b ∈ q) → algebraMap A B s ∈ q) :
    (Localization.awayMap (algebraMap A B) s).Etale ∧ (Localization.awayMap (algebraMap A B) s).Finite := by
  letI := (Localization.awayMap (algebraMap A B) s).toAlgebra
  haveI : IsScalarTower A (Localization.Away s) (Localization.Away (algebraMap A B s)) :=
    .of_algebraMap_eq fun a => (IsScalarTower.algebraMap_apply A B _ a).trans (w536884 _ s a).symm
  exact (w760299 s h _ _).imp RingHom.etale_algebraMap.2 id

end w581521.v974137.T
