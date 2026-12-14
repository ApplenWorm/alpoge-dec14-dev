import P.M53813

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Polynomial IntermediateField Finset Matrix
open w692049 (w793557 w277309 Eqv)
open Top (w559729)

variable {n M : ℕ} {δ α β : w427199 n ℚ} {P Q : ℚ[X]} {b : ℂ} {g h : w427199 n (ZMod M)}
theorem w937951 (δ : w427199 n ℚ) : (w022064 δ).Finite := rootSet_finite _ _
theorem w454419 (A : w427199 n ℤ) : IsIntegral ℤ (w277309 A) := map_isIntegral_int (Int.castRingHom ℚ).mapMatrix (Algebra.IsIntegral.isIntegral A)
theorem w729108 (m : b ∈ w022064 δ) (h : IsIntegral ℤ (aeval δ P)) : IsIntegral ℤ (aeval b P) := by
  obtain ⟨f, w097175, e⟩ := h
  exact ⟨f, w097175, (aeval_algHom_apply ((aeval b).restrictScalars ℤ) P f).trans (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ
    ((aeval_algHom_apply ((aeval δ).restrictScalars ℤ) P f).symm.trans e)) (mem_rootSet.1 m).2)⟩
theorem spec (s : (minpoly ℚ δ).Separable) : ∃ π : ℂ → w427199 n ℂ, (∀ b i j, IsAlgebraic ℚ (π b i j)) ∧
    ∀ (P : ℚ[X]) i j, (aeval δ P i j : ℂ) = ∑ b ∈ (w937951 δ).toFinset, aeval b P * π b i j := by
  classical
  let F := algebraicClosure ℚ ℂ
  let S := (minpoly ℚ δ).aroots F
  have sp := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed.splits ((minpoly ℚ δ).map (algebraMap ℚ F))
  have w097175 := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) δ)).map (algebraMap ℚ F)
  let A := (Algebra.ofId ℚ F).mapMatrix δ
  have ev : ∀ P : ℚ[X], aeval A (P.map (algebraMap ℚ F)) = (Algebra.ofId ℚ F).mapMatrix (aeval δ P) := fun P =>
    (aeval_map_algebraMap F A P).trans (aeval_algHom_apply _ δ P)
  refine ⟨fun b i j => ∑ c ∈ S.toFinset with c.1 = b, aeval A (Lagrange.basis S.toFinset id c) i j, fun b i j =>
    mem_algebraicClosure_iff.1 (sum_mem fun c _ => Subtype.property _), fun P i j => ?_⟩
  have : aeval A (P.map (algebraMap ℚ F) - Lagrange.interpolate S.toFinset id fun c => aeval c P) = 0 := by
    refine aeval_eq_zero_of_dvd_aeval_eq_zero (p := (minpoly ℚ δ).map _) ?_ (by rw [ev, minpoly.aeval, map_zero])
    by_cases z : P.map (algebraMap ℚ F) - Lagrange.interpolate S.toFinset id (fun c => aeval c P) = 0
    · rw [z]; exact dvd_zero _
    refine sp.dvd_of_roots_le_roots w097175.ne_zero ((Multiset.le_iff_subset (nodup_roots s.map)).2 fun c hc => (mem_roots z).2 ?_)
    rw [IsRoot, eval_sub, eval_map_algebraMap, sub_eq_zero]
    exact (Lagrange.eval_interpolate_at_node (fun c => aeval c P) (Set.injOn_id _) (Multiset.mem_toFinset.2 hc)).symm
  rw [map_sub, sub_eq_zero, ev, Lagrange.interpolate_apply, map_sum] at this
  refine (congrArg F.val (congrFun (congrFun this i) j)).trans ?_
  simp only [mul_sum]
  rw [Matrix.sum_apply, map_sum, ← sum_fiberwise_of_maps_to (s := S.toFinset) (g := fun c : F => c.1) fun c hc => (Set.Finite.mem_toFinset (w937951 δ)).2
    (mem_rootSet.2 ⟨(mem_aroots.1 (Multiset.mem_toFinset.1 hc)).1, (aeval_algHom_apply F.val c _).trans
      (congrArg F.val (mem_aroots.1 (Multiset.mem_toFinset.1 hc)).2)⟩)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c hc => ?_
  rw [← (mem_filter.1 hc).2, ← smul_eq_C_mul, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, ← aeval_algHom_apply]
  rfl
theorem w779837 (s : (minpoly ℚ δ).Separable) (e : ∀ b ∈ w022064 δ, aeval b P = aeval b Q) : aeval δ P = aeval δ Q := by
  obtain ⟨π, -, h⟩ := spec s
  exact Matrix.ext fun i j => Rat.cast_injective (α := ℂ) (by
    rw [h, h]; exact sum_congr rfl fun b m => by rw [e b ((Set.Finite.mem_toFinset _).1 m)])
theorem den (s : (minpoly ℚ δ).Separable) : ∃ d : ℕ, 0 < d ∧ ∀ P : ℚ[X], (∀ b ∈ w022064 δ, IsIntegral ℤ (aeval b P)) →
    ∃ A, (d : ℚ) • aeval δ P = w277309 A := by
  obtain ⟨π, a, h⟩ := spec s
  choose d d0 hd using fun x : (w937951 δ).toFinset × Fin n × Fin n => w338832 (a x.1 x.2.1 x.2.2)
  refine ⟨∏ x, d x, prod_pos fun x _ => d0 x, fun P i => ?_⟩
  choose A hA using fun j k => w015453 (x := (∏ x, d x : ℕ) * aeval δ P j k) (by
    rw [Rat.cast_mul, Rat.cast_natCast, h, mul_sum]
    refine IsIntegral.sum _ fun b m => ?_
    obtain ⟨c, hc⟩ := dvd_prod_of_mem d (mem_univ (⟨b, m⟩, j, k))
    rw [hc, Nat.cast_mul, mul_comm (aeval b P), mul_mul_mul_comm]
    exact (hd (⟨b, m⟩, j, k)).mul ((w465862 c).mul (i b ((Set.Finite.mem_toFinset _).1 m))))
  exact ⟨of A, Matrix.ext fun j k => (hA j k).symm⟩
theorem w110703 {y : ℂ} (a : IsAlgebraic ℚ y) (h : ∀ q, q.Prime → ∃ w : w793557 q, ∀ σ : w509195, w.ν (σ y) ≤ 1) : IsIntegral ℤ y := by
  have w097175 := minpoly.monic a.isIntegral
  have := adjoin.finiteDimensional a.isIntegral
  have : NumberField ℚ⟮y⟯ := {}
  obtain ⟨f, e, -, m⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap ℤ ℚ) _).2 fun i =>
    ⟨_, (Rat.den_eq_one_iff _).1 (by_contra fun ne => by
      obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd ne
      obtain ⟨w, hw⟩ := h q hq
      let V : Subring ℂ := ⟨⟨⟨⟨{x | w.ν x ≤ 1}, fun a b => (map_mul _ _ _).trans_le (mul_le_one₀ a (w.ν.nonneg _) b)⟩,
        w.ν.map_one.le⟩, fun a b => (w.w173738 _ _).trans (max_le a b), by simp⟩, fun a => (w.ν.map_neg _).trans_le a⟩
      obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 ((IsAlgClosed.splits _).mem_lift_of_roots_mem_range (w097175.map (algebraMap ℚ ℂ))
        V.subtype fun r hr => by
          obtain ⟨σ, e⟩ := ext (algebraMap ℚ⟮y⟯ ℂ) ((algHomAdjoinIntegralEquiv ℚ a.isIntegral).symm ⟨r, hr⟩).toRingHom
          exact ⟨⟨_, hw σ⟩, (e (AdjoinSimple.gen ℚ y)).trans (algHomAdjoinIntegralEquiv_symm_apply_gen ℚ _ _)⟩) i
      have := mul_lt_one_of_nonneg_of_lt_one_right (show w.ν (V.subtype x) ≤ 1 from x.2) (w.ν.nonneg _) ((w336481 w).2 d)
      rw [hx, coeff_map, ← map_mul, ← map_natCast (algebraMap ℚ ℂ), ← map_mul, Rat.mul_den_eq_num, map_intCast] at this
      exact this.ne (Top.w959494.v791575 w.w173738 hq (v176317 w) fun c => hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (Rat.reduced _)
        (Int.natCast_dvd.1 c) d)))⟩) w097175
  exact ⟨f, m, (aeval_map_algebraMap ℚ y f).symm.trans (e ▸ minpoly.aeval ℚ y)⟩

def w293067 (M : ℕ) : w427199 n ℤ →+* w427199 n (ZMod M) := (Int.castRingHom _).mapMatrix
theorem w191849 {A B : w427199 n ℤ} : w293067 M A = w293067 M B ↔ w217210 M A B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ => ZMod.intCast_zmod_eq_zero_iff_dvd _ _
def w583508 (α : w427199 n ℚ) (g : w427199 n (ZMod M)) : Prop := ∃ (d : ℕ) (A : w427199 n ℤ), d.Coprime M ∧ d • α = w277309 A ∧ w293067 M A = d • g
theorem w647062 (A : w427199 n ℤ) : w277309 A = (Int.castRingHom ℚ).mapMatrix A := rfl
theorem w583508.int (A : w427199 n ℤ) : w583508 (w277309 A) (w293067 M A) := ⟨1, A, M.coprime_one_left, one_smul _ _, (one_smul _ _).symm⟩
theorem w583508.mul : w583508 α g → w583508 β h → w583508 (α * β) (g * h) := fun ⟨d, A, c, e, f⟩ ⟨d', B, c', e', f'⟩ => ⟨d * d', A * B, c.mul_left c',
  by rw [← smul_mul_smul_comm, e, e']; exact (map_mul (Int.castRingHom ℚ).mapMatrix A B).symm, by rw [map_mul, f, f', smul_mul_smul_comm]⟩
theorem w583508.v122109 : w583508 (1 : w427199 n ℚ) (1 : w427199 n (ZMod M)) := by simpa only [w647062, map_one] using w583508.int (M := M) (1 : w427199 n ℤ)
theorem w583508.pow (r : w583508 α g) (j : ℕ) : w583508 (α ^ j) (g ^ j) := by
  induction j with
  | zero => exact .v122109
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul r
theorem w583508.v584265 : w583508 α g → w583508 α h → g = h := fun ⟨d, A, c, e, f⟩ ⟨d', B, c', e', f'⟩ => by
  have : d' • A = d • B := Matrix.map_injective (Int.cast_injective (α := ℚ)) (show w277309 _ = w277309 _ by
    rw [w647062, w647062, map_nsmul, map_nsmul, ← w647062, ← w647062, ← e, ← e', smul_comm])
  replace this := congrArg (w293067 M) this
  rwa [map_nsmul, map_nsmul, f, f', smul_comm d, ← mul_smul, ← mul_smul, ← Nat.cast_smul_eq_nsmul (ZMod M),
    ← Nat.cast_smul_eq_nsmul (ZMod M), ((ZMod.isUnit_iff_coprime _ _).2 (c'.mul_left c)).smul_left_cancel] at this
theorem w583508.v376620 {d : ℕ} {A U : w427199 n ℤ} (c : d.Coprime M) (e : (d : ℚ) • (α - w277309 U) = (M : ℚ) • w277309 A) : w583508 α (w293067 M U) :=
  ⟨d, d • U + M • A, c, by
    simp only [Nat.cast_smul_eq_nsmul, w647062, map_add, map_nsmul] at e ⊢; rw [← e, smul_sub, add_sub_cancel], by
    rw [map_add, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod M) M, ZMod.natCast_self, zero_smul, add_zero]⟩
theorem w554892 {p M' : ℕ} {U U' : w427199 n ℤ} (d : M' ∣ M) (c : w217210 M' U' U) : Eqv p M α (w277309 U) → Eqv p M' α (w277309 U') := by
  rintro ⟨j, A, e⟩
  obtain ⟨s, rfl⟩ := d
  choose B hB using c
  refine ⟨j, s • A - p ^ j • of B, Matrix.ext fun i k => ?_⟩
  have := congrArg (Int.cast : ℤ → ℚ) (hB i k)
  have e := congrFun (congrFun e i) k
  simp only [w277309, Matrix.smul_apply, Matrix.sub_apply, map_apply, of_apply, smul_eq_mul] at this e ⊢
  simp only [nsmul_eq_mul]
  push_cast at this e ⊢
  linear_combination e - p ^ j * this
theorem w261230 (m : b ∈ w022064 δ) (h : ‖b‖ = 1) : b⁻¹ ∈ w022064 δ ∧ star (aeval b P) = aeval b⁻¹ P :=
  Complex.inv_eq_conj h ▸ ⟨v482624 starRingAut m, w468006 starRingAut b P⟩
theorem v558972 (w530770 : w250404) {K : w559729} [FiniteDimensional ℚ K] (k : ∀ b ∈ w022064 δ, b ∈ K) (wt : ℂ → ℤ) : ∃ ω : (K →ₐ[ℚ] ℂ) → w509195,
    (∀ φ c, ω φ (φ c) = c) ∧ ∀ a : K, ∃ P : ℚ[X], ∀ b ∈ w022064 δ, aeval b P = ∏ φ : K →ₐ[ℚ] ℂ, φ a ^ wt (ω φ b) := by
  have : NumberField K := {}
  choose ω h using fun φ : K →ₐ[ℚ] ℂ => ext φ.toRingHom K.val.toRingHom
  refine ⟨ω, h, fun a => w530770 _ _ fun σ b m => ?_⟩
  rw [map_prod]
  refine Fintype.prod_bijective (w626589 σ).comp (Finite.injective_iff_bijective.1 fun φ ψ e => AlgHom.ext fun x =>
    σ.injective (DFunLike.congr_fun e x)) _ _ fun φ => ?_
  have e : φ ⟨_, k _ (v482624 (ω φ) m)⟩ = b := (ω φ).injective (h φ _)
  rw [map_zpow₀, ← congrArg σ e]
  exact congrArg (fun x => σ (φ a) ^ wt x) (h ((w626589 σ).comp φ) ⟨_, k _ (v482624 (ω φ) m)⟩).symm

theorem w551913 : w066563 := fun w530770 w704094 n N δ wt k u w314287 sp _ hr hu H p e v τ w331580 fr => by
  classical
  have : NumberField k := {}
  obtain ⟨d, d0, hd⟩ := den sp
  have hp := v.hp.1
  suffices st : ∀ M, 0 < M → M.Coprime p → ∃ P : ℚ[X], (∀ b ∈ w022064 δ, ‖aeval b P‖ = 1 ∧ IsIntegral ℤ (p ^ e * aeval b P)) ∧
      Eqv p M (aeval δ P) (w277309 (u τ M)) by
    by_contra! z
    have : ∀ f : w022064 δ → ℂ, ∃ M, (0 < M ∧ M.Coprime p) ∧ ∀ P : ℚ[X], (∀ b ∈ w022064 δ, ‖aeval b P‖ = 1 ∧
        IsIntegral ℤ (p ^ e * aeval b P)) → (fun b => aeval b.1 P) = f → ¬ Eqv p M (aeval δ P) (w277309 (u τ M)) := fun f => by
      by_contra! y
      obtain ⟨P, c, rfl, -⟩ := y 1 ⟨one_pos, p.coprime_one_left⟩
      obtain ⟨M, a, b, x⟩ := z P c
      obtain ⟨Q, -, f, x'⟩ := y M ⟨a, b⟩
      exact x (w779837 sp (fun b m => congrFun f ⟨b, m⟩) ▸ x')
    choose M h1 h2 using this
    have := (w937951 δ).to_subtype
    have w379032 := Set.Finite.pi' fun _ : w022064 δ => (NumberField.Embeddings.finite_of_norm_le k ℂ (p ^ e)).image fun x => x.1 / (p : ℂ) ^ e
    have M0 := prod_pos fun f (_ : f ∈ w379032.toFinset) => (h1 f).1
    obtain ⟨P, c, x⟩ := st _ M0 (Nat.Coprime.prod_left fun f _ => (h1 f).2)
    have w986238 : ∀ b : k, k.val.toRingHom (p ^ e * aeval b P) = p ^ e * aeval b.1 P := fun b => by
      rw [map_mul, map_pow, map_natCast]; exact congrArg _ (aeval_algHom_apply k.val b P).symm
    have w269440 := dvd_prod_of_mem M (w379032.mem_toFinset.2 fun b : w022064 δ => show aeval b.1 P ∈ _ from ⟨p ^ e * aeval ⟨b, (hr b b.2).1⟩ P,
      ⟨(isIntegral_algHom_iff k.val.toRingHom.toIntAlgHom Subtype.val_injective).1
        ((congrArg (IsIntegral ℤ) (w986238 _)).mpr (c b b.2).2), fun φ => by
        obtain ⟨σ, s⟩ := ext k.val.toRingHom φ
        rw [← s, w986238, map_mul, w468006, norm_mul, (c _ (v482624 σ b.2)).1]
        simp⟩, div_eq_of_eq_mul (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) ((w986238 _).trans (mul_comm _ _))⟩)
    exact h2 _ P c rfl (w554892 w269440 ((hu _ M0).2.1 τ _ w331580 w269440) x)
  intro M M0 w335936
  obtain ⟨i₀, d', nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0.ne' p hp.one_lt.ne'
  obtain ⟨i₁, N', nN, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd w314287.ne' p hp.one_lt.ne'
  have d1 := Nat.pos_of_mul_pos_left d0
  have cd := (hp.coprime_iff_not_dvd.2 nd).symm
  have w064955 := mul_pos M0 d1
  have m0 := mul_pos (mul_pos w064955 d1) (Nat.pos_of_mul_pos_left w314287)
  obtain ⟨mu, co, E, _, hE⟩ := hu _ w064955
  obtain ⟨K, _, a, s, j, i, kK, ia, ht, cl, pl⟩ := w704094 k (k ⊔ E) p e _ v τ inferInstance le_sup_left w331580 fr m0
    (((w335936.mul_left cd).mul_left cd).mul_left (hp.coprime_iff_not_dvd.2 nN).symm)
  choose w o hw un using fun q : s => (pl q q.2).2
  have w770535 := fun q : s => (pl q q.2).1
  choose ψ h1 h2 using fun q : s => H q (w q) (fun x => w770535 q (((w q).hp.1.dvd_mul.1 x).elim
    (fun x => ((w q).hp.1.dvd_of_dvd_pow x).mul_left _) fun x => (x.mul_left _).mul_right _)) (o q)
  have w729349 : ∀ q : s, (M * d').Coprime q := fun q => ((w q).hp.1.coprime_iff_not_dvd.2 fun x =>
    w770535 q (((x.mul_right _).mul_right _).mul_right _)).symm
  rw [← prod_coe_sort s] at ht
  rw [← sum_coe_sort s] at cl
  obtain ⟨t, w368920⟩ : ∃ t, t = p ^ e * ∏ q : s, q.1 ^ j q := ⟨_, rfl⟩
  have t0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (w368920 ▸ mul_pos (pow_pos hp.pos _) (prod_pos fun q _ => pow_pos (w q).hp.1.pos _)).ne'
  rw [← w368920] at ht
  have a0 := fun φ => prod_ne_zero_iff.1 (ht.trans_ne t0) φ (mem_univ _)
  obtain ⟨ω, hω, hA⟩ := v558972 w530770 (fun b m => kK (hr b m).1) wt
  obtain ⟨A, hA⟩ := hA a
  obtain ⟨R, hR⟩ := w530770 (minpoly ℚ δ) (fun b => aeval b A / aeval b (∏ q, ψ q ^ j q)) fun σ b _ => by rw [map_div₀, w468006, w468006]
  have x1 : ∀ b ∈ w022064 δ, ‖aeval b (∏ q, ψ q ^ j q)‖ = 1 := fun b m => by simp [map_prod, fun q => (h1 q b m).1]
  have w871141 : ((M * d' * d' * N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  have pr : ∀ f : (K →ₐ[ℚ] ℂ) → ℕ, IsIntegral ℤ ((∏ φ : K →ₐ[ℚ] ℂ, φ a ^ f φ - 1) / (M * d' * d' * N' : ℕ)) := fun f =>
    prod_induction _ (fun x => IsIntegral ℤ ((x - 1) / _)) (fun _ _ => w199489 (w465862 _) w871141) (by simpa using isIntegral_zero)
      fun φ _ => by
        induction f φ with
        | zero => simpa using isIntegral_zero
        | succ c ih => exact pow_succ (φ a) c ▸ w199489 (w465862 _) w871141 ih (by
            simpa only [map_div₀, map_sub, map_one, map_natCast] using map_isIntegral_int φ ia)
  have iA : ∀ b ∈ w022064 δ, IsIntegral ℤ ((t * aeval b A - 1) / (M * d' * d' * N' : ℕ)) := fun b m => by
    rw [hA b m, ← ht, ← prod_mul_distrib, prod_congr rfl fun φ _ => show _ = φ a ^ (1 + wt (ω φ b)).toNat by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by have := abs_le.1 (hr _ (v482624 (ω φ) m)).2.2.1; omega), zpow_one_add₀ (a0 φ)]]
    exact pr _
  have w725338 : ∀ (q : s) r (y : w793557 r), r ≠ q → y.ν q = 1 ∧ ∀ b ∈ w022064 δ, y.ν (aeval b (ψ q)) = 1 := fun q r y ne => by
    have w223984 : y.ν q = 1 := (Top.w959494.w494963 y.w173738 _).eq_of_not_lt fun l =>
      ne ((Nat.prime_dvd_prime_iff_eq y.hp.1 (w q).hp.1).1 ((w336481 y).1 l))
    obtain ⟨c, B, x⟩ := h2 q 1 one_pos (Nat.coprime_one_left _)
    have l : ∀ b ∈ w022064 δ, y.ν (aeval b (ψ q)) ≤ 1 := fun b m => by
      simpa [w223984, Rat.smul_def] using w213143 y (w729108 (P := (q : ℚ) ^ c • ψ q) m (by
        rw [map_smul, eq_add_of_sub_eq ((smul_sub _ _ _).symm.trans x), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
          w647062, w647062, ← map_nsmul, ← map_nsmul, ← map_add]
        exact w454419 _))
    refine ⟨w223984, fun b m => (l b m).antisymm ((inv_le_one₀ (y.ν.pos (norm_ne_zero_iff.1 ((h1 q b m).1.trans_ne one_ne_zero)))).1 ?_)⟩
    rw [← map_inv₀, Complex.inv_eq_conj (h1 q b m).1]
    exact (congrArg y.ν (w261230 m (hr b m).2.1).2).trans_le (l _ (w261230 (P := 0) m (hr b m).2.1).1)
  have iR : ∀ b ∈ w022064 δ, IsIntegral ℤ (p ^ e * aeval b R) := fun b m => by
    refine w110703 ((isAlgebraic_nat p).pow e |>.mul (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2
      (mem_algebraicClosure_iff.2 ⟨_, mem_rootSet.1 m⟩) (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton ℚ b))))) fun q hq => ?_
    suffices ∃ y : w793557 q, ∀ b ∈ w022064 δ, y.ν (p ^ e * aeval b A) ≤ y.ν (aeval b (∏ q, ψ q ^ j q)) from this.imp fun y h σ => by
      rw [map_mul σ, map_pow σ, map_natCast, w468006, hR _ (v482624 σ m), ← mul_div_assoc, map_div₀]
      exact div_le_one_of_le₀ (h _ (v482624 σ m)) (y.ν.nonneg _)
    by_cases hs : q ∈ s
    · obtain ⟨q, rfl⟩ : ∃ r : s, r.1 = q := ⟨⟨q, hs⟩, rfl⟩
      refine ⟨w q, fun b m => le_of_eq ?_⟩
      have p1 : (w q).ν p = 1 := (Top.w959494.w494963 (w q).w173738 _).eq_of_not_lt fun l => w770535 q (((w336481 _).1 l).mul_left _)
      have := congrArg (w q).ν ht
      simp only [w368920, hA b m, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, map_mul, map_prod, map_pow, map_zpow₀, p1, one_pow,
        one_mul] at this ⊢
      replace this := (Fintype.prod_eq_single K.val (un q)).symm.trans (this.trans (Fintype.prod_eq_single q fun r ne => by
        rw [(w725338 r _ _ (Subtype.coe_ne_coe.2 ne.symm)).1, one_pow]))
      refine (Fintype.prod_eq_single K.val fun φ ne => (congrArg (· ^ _) (un q φ ne)).trans (one_zpow _)).trans
        ((congrArg (· ^ _) this).trans ?_)
      rw [Fintype.prod_eq_single q fun r ne => by rw [(w725338 r _ _ (Subtype.coe_ne_coe.2 ne.symm)).2 b m, one_pow], (h1 q b m).2,
        show ω K.val b = b from hω K.val ⟨b, kK (hr b m).1⟩, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
        ← _root_.zpow_mul, mul_comm]
    · obtain ⟨y, -⟩ := w578716 hq
      have c := fun r : s => w725338 r q y fun x => hs (x ▸ r.2)
      refine ⟨y, fun b m => ?_⟩
      have := w213143 y (((iA b m).mul (w465862 (M * d' * d' * N'))).add isIntegral_one)
      rw [div_mul_cancel₀ _ w871141, sub_add_cancel, w368920] at this
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, map_mul, map_prod, map_pow, fun r => (c r).1, fun r => (c r).2 b m,
        one_pow, prod_const_one, mul_one] using this
  refine ⟨R, fun b m => ⟨?_, iR b m⟩, w554892 dvd_rfl (co τ M w331580 (dvd_mul_right _ _)) ?_⟩
  · obtain ⟨m', c⟩ := w261230 (P := A) m (hr b m).2.1
    have : aeval b A * aeval b⁻¹ A = 1 := by
      rw [hA b m, hA _ m', ← prod_mul_distrib]
      exact prod_eq_one fun φ _ => by rw [map_inv₀, (hr _ (v482624 (ω φ) m)).2.2.2, ← zpow_add₀ (a0 φ), add_neg_cancel, zpow_zero]
    replace this := congrArg norm this
    rw [← c, norm_mul, norm_star, norm_one, mul_self_eq_one_iff] at this
    rw [hR b m, norm_div, x1 b m, div_one, this.resolve_right (neg_one_lt_zero.trans_le (norm_nonneg _)).ne']
  let χ : v817048 k →* w427199 n (ZMod (M * d')) := ⟨⟨fun σ => w293067 _ (u σ (M * d')), (w191849.2 (hE 1 fun _ _ => rfl)).trans (map_one _)⟩,
    fun σ σ' => (w191849.2 (mu _ _ σ.2 σ'.2)).trans (map_mul _ _ _)⟩
  have w739915 : ∀ σ : v817048 k, v050344 (k ⊔ E) σ → χ σ = 1 := fun σ h => (w191849.2 (hE _ fun b m => h b (le_sup_right (a := k) m))).trans (map_one _)
  let T : v817048 k := ⟨τ, w331580⟩
  have r1 : ∀ S : Finset s, w583508 (aeval δ (∏ q ∈ S, ψ q ^ j q)) (χ T ^ ∑ q ∈ S, i q * j q) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using w583508.v122109
    | insert q S h ih =>
      obtain ⟨c, B, x⟩ := h2 q _ w064955 (w729349 q)
      rw [prod_insert h, sum_insert h, pow_add, pow_mul, map_mul, map_pow, ← map_pow χ, ← mul_one (χ _),
        ← w739915 ((T ^ i q)⁻¹ * ⟨_, (o q).v062926⟩) fun b m => (τ ^ i q).symm_apply_eq.2 (hw q b m), ← map_mul χ, mul_inv_cancel_left]
      exact ((w583508.v376620 ((w729349 q).symm.pow_left c) (Nat.cast_pow (α := ℚ) q c ▸ x)).pow _).mul ih
  obtain ⟨B', hB'⟩ := hd ((t / (M * d' * d' * N' : ℕ) : ℚ) • (A - 1)) fun b m => by
    have := (iA b m).sub (pr fun _ => 1)
    simp only [pow_one, ht] at this
    rwa [map_smul, map_sub, map_one, Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div, mul_sub,
      mul_one, ← sub_sub_sub_cancel_right _ _ 1, sub_div]
  have r2 : w583508 (aeval δ A) (w293067 (M * d') 1) := w583508.v376620 (d := p ^ i₀ * t) (A := N' • B') (((w335936.mul_left cd).symm.pow_left _).mul_left
    (w368920 ▸ ((w335936.mul_left cd).symm.pow_left _).mul_left (Nat.Coprime.prod_left fun q _ => (w729349 q).symm.pow_left _))) (by
      have : ((M * d' * d' * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
      rw [w647062, w647062, map_nsmul, ← w647062 B', ← hB', map_one, map_smul, map_sub, map_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        smul_smul, smul_smul, mul_div_assoc']
      exact congrArg (· • _) (eq_div_of_mul_eq this (by push_cast; ring)))
  obtain ⟨B, hB⟩ := hd ((p : ℚ) ^ e • R) fun b m => by simpa [Rat.smul_def] using iR b m
  have w080042 := (w583508.int (M := M * d') B).mul (r1 univ)
  have w773159 := (w583508.int (M := M * d') ((p ^ i₀ * d' * p ^ e) • 1)).mul r2
  rw [← hB, map_smul, smul_smul, smul_mul_assoc, ← map_mul, w779837 (Q := A) sp fun b m => by
    rw [map_mul, hR b m, div_mul_cancel₀ _ (norm_ne_zero_iff.1 ((x1 b m).trans_ne one_ne_zero))], ← Nat.cast_pow, ← Nat.cast_mul,
    Nat.cast_smul_eq_nsmul] at w080042
  rw [w647062, map_nsmul, map_one, smul_mul_assoc, one_mul] at w773159
  have := congrArg (· * χ T) (w080042.v584265 w773159)
  simp only [mul_assoc (w293067 _ B), ← pow_succ] at this
  rw [add_comm, ← map_pow, w739915 _ cl, mul_one] at this
  choose C hC using w191849.1 (this.trans (by rw [← map_mul]; exact (map_mul _ _ _).symm))
  refine ⟨i₀ + e, of C, Matrix.ext fun x y => mul_left_cancel₀ (Nat.cast_ne_zero.2 d1.ne' : (d' : ℚ) ≠ 0) ?_⟩
  have := congrArg (Int.cast : ℤ → ℚ) (hC x y)
  have e := congrFun (congrFun hB x) y
  simp only [w277309, map_smul, mul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.sub_apply, map_apply, of_apply, smul_eq_mul, T] at this e ⊢
  simp only [nsmul_eq_mul] at this
  push_cast at this e ⊢
  linear_combination this + e

end w581521.w851932
