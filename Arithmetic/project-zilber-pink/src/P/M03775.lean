import P.M65509
import P.M99855
import P.M52267
import P.M39966
import P.M46262
import P.M74127

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix Finset Polynomial w581521.L Module NumberField H IntermediateField
variable {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ}
theorem w375114 (k : ℕ) : ∃ K : ℕ, ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c := by
  classical
  choose! V hV using fun (s : Set (Fin k × Fin k × Fin k)) (h : ∃ v : Fin k → ℤ, ∀ t, t ∈ s ↔ v t.1 + v t.2.1 = v t.2.2) => h
  obtain ⟨K, hK⟩ := (Set.finite_range fun a : _ × Fin k => (V a.1 a.2).natAbs).bddAbove
  refine ⟨K, fun S c => ?_⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_coe S).trans_le (c.trans_eq (Fintype.card_fin k).symm))
  obtain ⟨y, hy⟩ : ∃ y : Fin k → ℂ, ∀ a, y (e a) = a := ⟨_, e.injective.extend_apply Subtype.val 0⟩
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun t : {t : Fin k × Fin k × Fin k // y t.1 + y t.2.1 - y t.2.2 ≠ 0} => y t.1.1 + y t.1.2.1 - y t.1.2.2) fun t => t.2
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun a => φ (y a)
  choose w hw using hd
  have := hV {t | y t.1 + y t.2.1 = y t.2.2} ⟨w, fun t => ⟨fun m => (algebraMap ℤ ℚ).injective_int (by
    rw [map_add, hw, hw, hw, ← smul_add, ← map_add, m]), fun q => by_contra fun z => hφ ⟨t, sub_ne_zero.2 z⟩ (by
      have := congrArg (algebraMap ℤ ℚ) q
      rw [map_add, hw, hw, hw, ← smul_add, ← sub_eq_zero, ← smul_sub, ← map_add, ← map_sub] at this
      exact (smul_eq_zero.1 this).resolve_left (nonZeroDivisors.coe_ne_zero d))⟩⟩
  refine ⟨fun b => if h : b ∈ S then V {t | y t.1 + y t.2.1 = y t.2.2} (e ⟨b, h⟩) else 0, fun b => ?_, fun a w845128 b w841755 c w871141 => ?_⟩
  · beta_reduce
    split_ifs with h
    · exact mem_Icc.2 (abs_le.1 ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.2 (hK ⟨(_, _), rfl⟩))))
    · exact w730209
  · simpa only [dif_pos w845128, dif_pos w841755, dif_pos w871141, Set.mem_setOf_eq, hy] using this (e ⟨a, w845128⟩, e ⟨b, w841755⟩, e ⟨c, w871141⟩)
variable (𝔱) in
def w071842 (π : w427199 D.n ℚ) : Prop := (∀ z, π *ᵥ z ∈ 𝔱) ∧ (∀ z ∈ 𝔱, π *ᵥ z = z) ∧ ∀ t ∈ 𝔱, π * ad D.L ℚ t = ad D.L ℚ t * π
theorem w700024 (wr : w074782) (D : w063846) : ∃ c, ∀ 𝔱 x π, w871026 D 𝔱 x → w071842 𝔱 π → ∃ h E, w351293 D.L c h E ∧ E 0 = w770129 ℂ π := by
  classical
  refine (w375114 (D.n + 1)).imp fun c hc 𝔱 x π mt ⟨p1, p2, w042049⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have w085426 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := w048642 (connectedComponentIn_subset _ _ mt.1.1) (w618419 mt.1.2.2 fun a u => w085426 a u _ m)
  have pc := congrArg (w770129 ℂ) (w042049 _ m)
  have w075445 := w092314 (L := D.L) ℂ (w684624 t)
  have hU := w085426 _ m
  generalize ad D.L ℚ (w684624 t) = A at s l pc w075445 hU
  have h := (w084669 s).mono (insert_erase_subset 0 _)
  have w575353 : ∀ b ∈ (w025910 A).erase 0, ∃ v ≠ 0, w770129 ℂ A *ᵥ v = b • v := fun b u => w583687 (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := w025910 A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (w973350 (A := A))
  have n0 := notMem_erase 0 (w025910 A)
  rw [← w534568 s] at l
  generalize (w025910 A).erase 0 = T at h w575353 c1 c0 n0
  obtain ⟨w, w682809, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have w579066 : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [w579066, add_zero, e])
  have le : ∀ b, w770129 ℂ A * v780494 (insert 0 T) A b = b • v780494 _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.w648953, smul_mulVec])
  have R : w452652 (w770129 ℂ A) (insert 0 T) id (v780494 (insert 0 T) A) := ⟨fun _ _ => id, h.v122109, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (w770129 ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (w770129 ℂ g)) (b • LinearMap.id)
  have w575652 : ∀ g b v, v ∈ V g b ↔ w770129 ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.v122109
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.w648953 b, fun v => w229541 m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := w575353 b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := w768924 fun a m => ⟨(w575652 _ _ _).2 (by
    rw [w644251, hU a m, zero_smul]; exact funext fun _ => map_zero _), (w575652 _ _ _).2 (by rw [w644251, p2 a m, one_smul])⟩
  have w780697 := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : v780494 (insert 0 T) A 0 = w770129 ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.v473848 pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (w575652 _ _ _).1 (this.ge (h.w648953 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, w229541 z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
        rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * v780494 (insert 0 T) A b = (w b : ℂ) • v780494 (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • v780494 _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.w132357 z, smul_zero], smul_mul_assoc, R.v252668]⟩
  have d2 := R.v473848 (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, w770129 ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← w229541 u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := w492796 D.mem (δ := δ) (h.ext (f := w447472 D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ w447472 D.L ℂ) fun a w845128 u w012213 => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b w841755 v ev => by
        have e : w770129 ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [w075445] at w012213 ev ⊢
          rw [v511422, w012213, ev, w758509, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a w845128 u w012213, d3 b w841755 v ev, w758509, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.v509008 e z) _ e, ← (hw a w845128 b w841755 _ (h.v509008 e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, v780494 (insert 0 T) A a = v780494 _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have w085608 := (fb 0 z0).trans e0
  rw [w579066] at w085608
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, v780494 (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => w682809 b) _).trans h.v122109, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, w085608⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ w579066)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.w648953 b (Pi.single a 1)⟩
    have : ∀ a a', v780494 (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [w085608, show (w770129 ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← w092314, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, w085426 _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
theorem w783725 {z : ℂ} {B : ℝ} (m : ℕ) : ∀ P : ℂ[X], P.Monic → P.natDegree = m → (∀ b, P.eval b = 0 → ‖z - b‖ ≤ B) →
    ‖P.eval z‖ ≤ B ^ m := by
  induction m with
  | zero => exact fun P u d _ => by simp [u.natDegree_eq_zero.1 d]
  | succ m ih =>
    intro P u d h
    obtain ⟨b, r⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    have l := h b r
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 r
    have v := (monic_X_sub_C b).of_mul_monic_left u
    rw [(monic_X_sub_C b).natDegree_mul v, natDegree_X_sub_C] at d
    rw [eval_mul, norm_mul, pow_succ', eval_sub, eval_X, eval_C]
    exact mul_le_mul l (ih Q v (by omega) fun a e => h a (by rw [eval_mul, e, mul_zero])) (norm_nonneg _) ((norm_nonneg _).trans l)
theorem proj (w109143 : w851932.w851079) (mt : w871026 D 𝔱 x) {δ : w427199 D.n ℚ} (i : w036862 D 𝔱 δ) (f : ∀ z, δ *ᵥ z = z → z ∈ 𝔱) {N : ℕ} (w314287 : 0 < N)
    (g : IsIntegral ℤ ((N : ℚ) • δ)) : ∃ (π : w427199 D.n ℚ) (R : ℤ) (ν : ℤ[X]), w071842 𝔱 π ∧ R ≠ 0 ∧ R.natAbs ≤ (2 * N) ^ D.n ∧
      aeval ((N : ℚ) • δ) ν = (R : ℚ) • π := by
  obtain ⟨-, s, w022064, -⟩ := w109143 D x mt.1.1 δ i.1.1 i.2.1 (w578470 mt.1.2.2 i.2.2)
  obtain ⟨g, w656176, hg⟩ := g
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  obtain ⟨ν, d1, n1, d2⟩ : ∃ ν, ν ∣ minpoly ℚ δ ∧ ν.eval 1 ≠ 0 ∧ minpoly ℚ δ ∣ (X - C 1) * ν := by
    by_cases r : (minpoly ℚ δ).eval 1 = 0
    · obtain ⟨ν, e⟩ := dvd_iff_isRoot.2 r
      exact ⟨ν, Dvd.intro_left _ e.symm, fun z => not_isUnit_X_sub_C _ (s.squarefree _
        (e ▸ mul_dvd_mul_left _ (dvd_iff_isRoot.2 z))), e.dvd⟩
    · exact ⟨_, dvd_rfl, r, dvd_mul_left _ _⟩
  have d3 := map_dvd (compRingHom (C (N : ℚ)⁻¹ * X)) (d1.trans (minpoly.dvd ℚ δ (p := (g.map (algebraMap ℤ ℚ)).comp (C (N : ℚ) * X)) (by
    rw [aeval_comp, aeval_map_algebraMap, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]; exact hg)))
  rw [coe_compRingHom_apply, coe_compRingHom_apply, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ n, C_1,
    one_mul, comp_X] at d3
  obtain ⟨μ, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ w656176 d3
  have w702372 := leadingCoeff_ne_zero.2 (ne_zero_of_dvd_ne_zero (w656176.map _).ne_zero d3)
  have mm : (μ.map (algebraMap ℤ ℚ)).Monic := mul_right_cancel₀ w702372 (by
    rw [one_mul, ← leadingCoeff_C (leadingCoeff (comp _ _)), ← leadingCoeff_mul, e, leadingCoeff_C])
  have dg : (μ.map (algebraMap ℤ ℚ)).natDegree ≤ D.n := by
    rw [← natDegree_mul_C w702372, e, natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero n), mul_one]
    exact (natDegree_le_of_dvd (d1.trans (minpoly_dvd_charpoly δ)) (charpoly_monic δ).ne_zero).trans_eq (by simp)
  generalize (ν.comp (C (N : ℚ)⁻¹ * X)).leadingCoeff = l at e w702372
  have k : ∀ {B : Type} [Ring B] [Algebra ℚ B] (b : B), aeval b ν = l • aeval ((N : ℚ) • b) μ := fun b => by
    have := congrArg (aeval ((N : ℚ) • b)) e
    rw [mul_comm, map_mul, aeval_map_algebraMap, aeval_comp, map_mul, aeval_C, aeval_C, aeval_X, ← Algebra.smul_def, ← Algebra.smul_def,
      inv_smul_smul₀ n] at this
    exact this.symm
  have R : ∀ (B : Type) [Ring B], aeval (N : B) μ = (μ.eval (N : ℤ) : ℤ) := fun B _ => by
    simpa using aeval_algebraMap_apply_eq_algebraMap_eval (A := B) (N : ℤ) μ
  have w456038 := k (1 : ℚ)
  rw [smul_eq_mul, smul_eq_mul, mul_one, R, coe_aeval_eq_eval] at w456038
  have w669257 : ((μ.eval (N : ℤ) : ℤ) : ℚ) ≠ 0 := right_ne_zero_of_mul (w456038 ▸ n1)
  refine ⟨(ν.eval 1)⁻¹ • aeval δ ν, _, μ, ⟨fun z => f _ ?_, fun z m => ?_, fun t m => ?_⟩, Int.cast_ne_zero.1 w669257, ?_, ?_⟩
  · have := minpoly.dvd_iff.1 d2
    rw [map_mul, map_sub, aeval_X, C_1, map_one, sub_mul, one_mul, sub_eq_zero] at this
    rw [mulVec_mulVec, mul_smul_comm, this]
  · rw [smul_mulVec, w047870 ((i.2.2 z m).trans (one_smul ℚ z).symm), coe_aeval_eq_eval, inv_smul_smul₀ n1]
  · have : Commute (ad D.L ℚ t) δ := by rw [Commute, SemiconjBy, i.1.1, i.2.2 t m]
    exact ((Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ δ) this).smul_right _).eq.symm
  · have := w783725 (z := N) (B := 2 * N) _ _ (mm.map (algebraMap ℚ ℂ)) rfl fun b r => by
      have := w022064 ((N : ℚ)⁻¹ • b) (mem_rootSet.2 ⟨w251442 δ, aeval_eq_zero_of_dvd_aeval_eq_zero d1 (by
        rw [k, smul_inv_smul₀ n, ← aeval_map_algebraMap ℚ, ← eval_map_algebraMap, r, smul_zero])⟩)
      rw [Rat.smul_def, norm_mul, Rat.cast_inv, norm_inv, inv_mul_eq_one₀ (by simpa using w314287.ne'), Rat.cast_natCast] at this
      exact (norm_sub_le _ _).trans_eq (by rw [← this, Complex.norm_natCast, two_mul])
    rw [eval_map_algebraMap, aeval_map_algebraMap, R, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact (by exact_mod_cast this : _ ≤ (2 * N) ^ _).trans (Nat.pow_le_pow_right (by omega) (natDegree_map_le.trans dg))
  · rw [k, w456038, smul_smul, smul_smul, mul_right_comm, mul_comm _ l, mul_inv_cancel₀ (mul_ne_zero w702372 w669257), one_smul]
    exact congrArg (eval₂ · _ μ) (RingHom.ext_int _ _)
open E.w628956 in
theorem v602423 {K : Type} [Field K] [NumberField K] {q : ℕ} [hq : Fact q.Prime] {Q : Ideal (𝓞 K)} (hd : ¬ (q : ℤ) ∣ discr K)
    (hQ : Q.IsMaximal) (hn : Ideal.absNorm Q = q) : Nonempty (K →+* ℚ_[q]) := by
  have h2 : Nat.card (𝓞 K ⧸ Q) = q := (Submodule.cardQuot_apply _).symm.trans hn
  obtain ⟨ι, hι⟩ := w513030 (Ω := PadicAlgCl q) hq.out (by simpa using (w268076 q q).2 dvd_rfl) hQ (hn ▸ Ideal.absNorm_mem Q)
  have h4 : ∀ (g : Gal(PadicAlgCl q/ℚ_[q])) a, g (ι a) = ι a := fun g =>
    DFunLike.congr_fun (w352259 (ι := (g.toRingEquiv.toRingHom.comp ι.toRingHom).toRatAlgHom) (ι' := ι) (fun a => by
        haveI := Ideal.Quotient.nontrivial_iff.2 hQ.ne_top
        obtain ⟨m, hm⟩ := mem_zmultiples_of_prime_card h2 (g' := Ideal.Quotient.mk _ a) one_ne_zero
        have := (hι _).2 (Ideal.Quotient.eq.1 (hm.symm.trans ((zsmul_one m).trans (map_intCast _ m).symm)))
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub, map_intCast, map_intCast] at this
        exact w881442 (c := m) (by rw [← map_intCast g m]; exact ((congrArg norm (map_sub g _ _).symm).trans
          (w440391 q g _)).trans_lt this) this) ((w268076 q _).not.2 hd))
  exact ⟨(algebraMap ℚ_[q] (PadicAlgCl q)).rangeRestrictFieldEquiv.symm.toRingHom.comp (ι.toRingHom.codRestrict _ fun a =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[q]) _).2 fun g => h4 g a)⟩

end w581521.w380013.A
