import Mathlib
import P.M39599
import P.M61512

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix Polynomial Filter Topology w581521.L Module
open scoped w581521.E.w590302

section
variable {n : ℕ}

theorem w067677 {K : Type} [Field K] (B : w427199 n K) :
    finrank K (LinearMap.ker (Matrix.toLin' B)) ≤ B.charpoly.natTrailingDegree := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  apply Submodule.finrank_mono
  intro x hx
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simpa using hx⟩

theorem w828135 {K : Type} [Field K] (B : w427199 n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    ∀ (k : ℕ) (x : w295602 n K), (Matrix.toLin' B ^ k) x = 0 → B *ᵥ x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ k ih =>
    intro x hx
    rw [pow_succ, Module.End.mul_apply] at hx
    exact h x (by have := ih _ hx; simpa using this)

theorem w273321 {K : Type} [Field K] (B : w427199 n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    B.charpoly.natTrailingDegree = finrank K (LinearMap.ker (Matrix.toLin' B)) := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  have e : Module.End.maxGenEigenspace (Matrix.toLin' B) 0 = LinearMap.ker (Matrix.toLin' B) := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [zero_smul, sub_zero] at hk
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      exact w828135 B h k x hk
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simpa using hx⟩
  rw [e]

theorem w723709 (f : ℤ[X]) (d : ℕ) (h0 : f.eval 0 = 0) (hd : 0 < d)
    (hs : (d : ℤ[X]) ∈ Ideal.span {f, derivative f}) :
    ∃ g : ℤ[X], f = X * g ∧ g.coeff 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := (Polynomial.X_dvd_iff (f := f)).2 (by rwa [coeff_zero_eq_eval_zero])
  refine ⟨g, hg, fun w586492 => ?_⟩
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hs
  have e := congrArg (eval 0) huv
  rw [hg] at e
  simp [derivative_mul, ← coeff_zero_eq_eval_zero, w586492] at e
  omega

theorem w410060 {K : Type} [Field K] [CharZero K] (A : w427199 n K) (f g : ℤ[X]) (hfg : f = X * g)
    (w586492 : g.coeff 0 ≠ 0) (hA : aeval A f = 0) :
    (∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) ∧ (∀ z, A *ᵥ (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = 0) ∧
      (∀ z, A *ᵥ z = 0 → (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = z) := by
  have e1 : A * aeval A g = 0 := by
    have := congrArg (aeval A) hfg
    simpa [hA] using this.symm
  have e2 : aeval A g * A = 0 := by
    have := congrArg (aeval A) (hfg.trans (mul_comm _ _))
    simpa [hA] using this.symm
  have c0 : ((g.coeff 0 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 w586492
  have w694113 : ∀ z, A *ᵥ z = 0 → aeval A g *ᵥ z = ((g.coeff 0 : ℤ) : K) • z := by
    intro z hz
    have key : aeval A g = aeval A g.divX * A + algebraMap ℤ (w427199 n K) (g.coeff 0) := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add g]
      simp
    rw [key]
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add]
    rw [Algebra.algebraMap_eq_smul_one, ← Int.cast_smul_eq_zsmul K, Matrix.smul_mulVec, one_mulVec]
  refine ⟨fun x hx => ?_, fun z => ?_, fun z hz => ?_⟩
  · have k := congrArg (· *ᵥ x) e2
    simp only [← mulVec_mulVec, zero_mulVec] at k
    rw [w694113 _ hx] at k
    exact (smul_eq_zero.1 k).resolve_left c0
  · rw [mulVec_mulVec, Matrix.mul_smul, e1, smul_zero, zero_mulVec]
  · rw [Matrix.smul_mulVec, w694113 z hz, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem w774259 {K : Type} [Field K] (A : w427199 n K) (p : K[X]) (b : w295602 n K) (hb : A *ᵥ b = 0) :
    aeval A p *ᵥ b = p.eval 0 • b := by
  have key : aeval A p = aeval A p.divX * A + algebraMap K (w427199 n K) (p.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    simp
  rw [key, coeff_zero_eq_eval_zero]
  simp only [add_mulVec, ← mulVec_mulVec, hb, mulVec_zero, zero_add]
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec]

theorem w839113 {L : w148367 n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : w295602 n R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem w585918 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (B : w427199 n R) (p : R[X]) :
    aeval (B.map (algebraMap R S)) p = (aeval B p).map (algebraMap R S) := by
  have := Polynomial.aeval_algHom_apply ((Algebra.ofId R S).mapMatrix (m := Fin n)) B p
  exact this

open w581521.E.w590302 NormedSpace in
theorem w201657 {l : ℕ} [Fact l.Prime] {L : w148367 n} {a : w295602 n ℚ_[l]} (P : w427199 n ℚ_[l])
    (h : ∀ x, ad L ℚ_[l] a *ᵥ ad L ℚ_[l] a *ᵥ x = 0 → ad L ℚ_[l] a *ᵥ x = 0)
    (w047994 : ∀ z, ad L ℚ_[l] a *ᵥ P *ᵥ z = 0) (w260135 : ∀ z, ad L ℚ_[l] a *ᵥ z = 0 → P *ᵥ z = z) :
    ∀ᶠ t in 𝓝 a, ∃ (v v' : w427199 n ℚ_[l]) (w : w295602 n ℚ_[l]), w954675 L v ∧ v * v' = 1 ∧ t = v *ᵥ (a + P *ᵥ w) := by
  have inj : ∀ z, (P - ad L ℚ_[l] a) *ᵥ z = 0 → z = 0 := fun z hz => by
    rw [sub_mulVec, sub_eq_zero] at hz
    have k := h z (hz ▸ w047994 z)
    rw [← w260135 z k, hz, k]
  obtain ⟨c1, f, f1, f2⟩ := w071757 (w447472 L ℚ_[l]) P a
  have sj : f.toLinearMap.range = ⊤ := LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun z hz => inj z (by
      rw [sub_mulVec, sub_eq_add_neg, ← w605519]; exact (f1 z).symm.trans hz)))
  have m := f2.map_nhds_eq_of_surj sj
  simp only [map_zero, exp_zero, mulVec_zero, add_zero, one_mulVec] at m
  rw [← m, eventually_map]
  have w456038 := Metric.tendsto_nhds.1 c1 1 one_pos
  have w475049 := Metric.tendsto_nhds.1 ((w447472 L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (w575353 (l := l)) 2)
  filter_upwards [w456038, w475049] with v d1 d2
  simp only [map_zero, exp_zero, dist_eq_norm, sub_zero] at d1 d2
  obtain ⟨v', e, -, -⟩ := w244725 d1
  exact ⟨_, v', v, w232733 (y := v) d2.le, e, rfl⟩

theorem w834714 {l : ℕ} [Fact l.Prime] {L : w148367 n} (A : w427199 n ℚ_[l]) (a0 : w295602 n ℚ_[l]) (hA : A = ad L ℚ_[l] a0)
    (P : w427199 n ℚ_[l]) (w833695 : ∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) (w047994 : ∀ z, A *ᵥ P *ᵥ z = 0)
    (w260135 : ∀ z, A *ᵥ z = 0 → P *ᵥ z = z) (m : ℕ) (w563421 : m ≤ A.charpoly.natTrailingDegree)
    (w812692 : ∀ w b, A *ᵥ b = 0 → ad L ℚ_[l] (a0 + P *ᵥ w) *ᵥ b = 0) :
    ∀ᶠ t in 𝓝 a0, ∀ k < m, (ad L ℚ_[l] t).charpoly.coeff k = 0 := by
  subst hA
  filter_upwards [w201657 P w833695 w047994 w260135] with t ⟨v, v', w, w573381, e, ht⟩ k hk
  have w382967 : (ad L ℚ_[l] t).charpoly = (ad L ℚ_[l] (a0 + P *ᵥ w)).charpoly := by
    rw [ht, w573381.w819044 e]
    have := Matrix.charpoly_units_conj (⟨v, v', e, mul_eq_one_comm.1 e⟩ : (w427199 n ℚ_[l])ˣ) (ad L ℚ_[l] (a0 + P *ᵥ w))
    rw [Units.val_mk, Matrix.inv_eq_right_inv e] at this
    exact this
  rw [w382967]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  calc k < m := hk
    _ ≤ (ad L ℚ_[l] a0).charpoly.natTrailingDegree := w563421
    _ = finrank ℚ_[l] (LinearMap.ker (Matrix.toLin' (ad L ℚ_[l] a0))) := w273321 _ w833695
    _ ≤ _ := Submodule.finrank_mono fun b hb => by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hb ⊢; exact w812692 w b hb
    _ ≤ _ := w067677 _

theorem w007346 {D : w063846} {𝔱 : w508236 D.n} {B : ℕ} {a : w295602 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : w255866 D 𝔱 B a f d)
    (K : Type) [Field K] [CharZero K] : aeval (ad D.L K (fun i => (a i : K))) f = 0 := by
  have e : ad D.L K (fun i => (a i : K)) = (ad D.L ℤ a).map (algebraMap ℤ K) := by rw [w839113]; simp
  rw [e, w585918, T.w455305.2.2.2.1]
  simp

theorem w414377 {D : w063846} {𝔱 : w508236 D.n} {B : ℕ} {a : w295602 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : w255866 D 𝔱 B a f d) :
    finrank ℚ 𝔱 = (ad D.L ℚ (w684624 a)).charpoly.natTrailingDegree := by
  obtain ⟨g, hfg, w586492⟩ := w723709 f d T.w455305.2.2.1 T.w566004.1 T.w566004.2.2
  obtain ⟨w833695, -, -⟩ := w410060 (ad D.L ℚ (w684624 a)) f g hfg w586492 (w007346 T ℚ)
  rw [w273321 _ w833695]
  have e : 𝔱 = LinearMap.ker (Matrix.toLin' (ad D.L ℚ (w684624 a))) := by
    ext b
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (T.ker b).1
  exact congrArg (fun V : w508236 D.n => finrank ℚ V) e

theorem w808568 {D : w063846} {𝔱 : w508236 D.n} {B : ℕ} {a : w295602 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : w255866 D 𝔱 B a f d) :
    ∀ᶠ t in 𝓝 (fun i => (a i : ℚ_[2])), ∀ k < finrank ℚ 𝔱, (ad D.L ℚ_[2] t).charpoly.coeff k = 0 := by
  obtain ⟨g, hfg, w586492⟩ := w723709 f d T.w455305.2.2.1 T.w566004.1 T.w566004.2.2
  obtain ⟨A, hA⟩ : ∃ A, A = ad D.L ℚ_[2] (fun i => (a i : ℚ_[2])) := ⟨_, rfl⟩
  obtain ⟨w377109, w623250⟩ : ∃ w377109, w377109 = ad D.L ℚ (w684624 a) := ⟨_, rfl⟩
  obtain ⟨w833695, w047994, w260135⟩ := w410060 A f g hfg w586492 (hA ▸ w007346 T ℚ_[2])
  obtain ⟨-, w864401, -⟩ := w410060 w377109 f g hfg w586492 (w623250 ▸ w007346 T ℚ)
  have w769255 : A = w377109.map (algebraMap ℚ ℚ_[2]) := by rw [hA, w623250, w839113]; simp [w684624]
  have w563421 : finrank ℚ 𝔱 ≤ A.charpoly.natTrailingDegree := by
    rw [w414377 T, ← w623250, w769255, Matrix.charpoly_map]
    exact le_natTrailingDegree ((Matrix.charpoly_monic _).map _).ne_zero fun j hj => by
      rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]
  have w775088 : ∀ k : w295602 D.n ℚ, w377109 *ᵥ k = 0 → ∀ b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) *ᵥ b = 0 := by
    intro k hk b hb
    have hmem := (T.ker k).2 ((T.ker k).1.2 (w623250 ▸ hk))
    rw [← w623250] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, w595742⟩ := hmem
    have hp : aeval w377109 p = ad D.L ℚ k := w595742
    by_cases w450000 : k = 0
    · subst w450000; simp [ad]
    have h1 : p.eval 0 • k = 0 := by rw [← w774259 w377109 p k hk]; exact (congrArg (· *ᵥ k) hp).trans (w567354 k)
    have hp0 : p.eval 0 = 0 := (smul_eq_zero.1 h1).resolve_right w450000
    have h2 : ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) = aeval A (p.map (algebraMap ℚ ℚ_[2])) := by
      rw [← w839113, ← hp, aeval_map_algebraMap, w769255, w585918]
    rw [h2, w774259 A _ b hb, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, hp0, map_zero, zero_smul]
  obtain ⟨PQ, hPQ⟩ : ∃ PQ : w427199 D.n ℚ, PQ = (((g.coeff 0 : ℤ) : ℚ))⁻¹ • aeval w377109 g := ⟨_, rfl⟩
  have hP : ((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g = PQ.map (algebraMap ℚ ℚ_[2]) := by
    have hM : aeval A g = (aeval w377109 g).map (algebraMap ℚ ℚ_[2]) := by
      rw [← aeval_map_algebraMap ℚ, w769255, w585918, aeval_map_algebraMap]
    ext i j
    simp [hPQ, hM]
  have w812692 : ∀ w b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + (((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g) *ᵥ w) *ᵥ b = 0 := by
    intro w b hb
    rw [w945512, map_add, add_mulVec, ← w945512, ← hA, hb, zero_add, hP]
    let Ψ : w295602 D.n ℚ_[2] →ₗ[ℚ_[2]] w295602 D.n ℚ_[2] :=
      { toFun := fun v => w447472 D.L ℚ_[2] v *ᵥ b
        map_add' := fun x y => by simp [map_add, add_mulVec]
        map_smul' := fun r x => by simp [map_smul, smul_mulVec] }
    have hr : LinearMap.range (PQ.map (algebraMap ℚ ℚ_[2])).mulVecLin ≤ LinearMap.ker Ψ := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : w377109 *ᵥ (fun i => PQ i j) = 0 := by
        have := w864401 (Pi.single j 1)
        rw [← hPQ, mulVec_single_one] at this
        exact this
      have := w775088 _ hj b hb
      exact this
    exact hr ⟨w, rfl⟩
  exact w834714 A _ hA _ w833695 w047994 w260135 _ w563421 w812692

theorem w939281 {D : w063846} {𝔱 w123008 : w508236 D.n} {B B' : ℕ} {a a' : w295602 D.n ℤ} {f f' : ℤ[X]} {d d' : ℕ}
    (T : w255866 D 𝔱 B a f d) (T' : w255866 D w123008 B' a' f' d') : finrank ℚ 𝔱 ≤ finrank ℚ w123008 := by
  rw [w414377 T']
  obtain ⟨u, hu⟩ : ∃ u : w295602 D.n ℚ, u = w684624 a' - w684624 a := ⟨_, rfl⟩
  have hc : Tendsto (fun j : ℕ => (fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i)))
      atTop (𝓝 (fun i => (a i : ℚ_[2]))) := by
    have h0 := w581521.E.w590302.w978236 (l := 2)
    have hcont : Continuous fun s : ℚ_[2] => (fun i => (a i : ℚ_[2])) + s • (fun i => algebraMap ℚ ℚ_[2] (u i)) := by
      fun_prop
    have h1 := (hcont.tendsto 0).comp h0
    simpa [Function.comp_def] using h1
  obtain ⟨J, w513829⟩ := eventually_atTop.1 (hc.eventually (w808568 T))
  refine le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun k hk => ?_
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin D.n) (Fin D.n) ℚ[X],
      M = (ad D.L ℚ (w684624 a)).map C + (X : ℚ[X]) • (ad D.L ℚ u).map C := ⟨_, rfl⟩
  have hQ : ∀ s : ℚ, (M.charpoly.coeff k).eval s = (ad D.L ℚ (w684624 a + s • u)).charpoly.coeff k := by
    intro s
    have e1 : (M.charpoly.coeff k).eval s = (M.charpoly.map (evalRingHom s)).coeff k := by
      rw [coeff_map, coe_evalRingHom]
    have e2 : M.map (evalRingHom s) = ad D.L ℚ (w684624 a + s • u) := by
      rw [w945512, map_add, map_smul, ← w945512, ← w945512, hM]
      ext i j
      (simp; ring)
    rw [e1, ← Matrix.charpoly_map, e2]
  have w432456 : ∀ j ≥ J, (M.charpoly.coeff k).eval ((2 : ℚ) ^ j) = 0 := by
    intro j hj
    rw [hQ]
    have h := w513829 j hj k hk
    have w694113 : ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i))) =
        (ad D.L ℚ (w684624 a + (2 : ℚ) ^ j • u)).map (algebraMap ℚ ℚ_[2]) := by
      rw [w839113]
      congr 1
    rw [w694113, Matrix.charpoly_map, coeff_map] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ ℚ_[2]).injective).1 h
  have hinf : Set.Infinite {x | IsRoot (M.charpoly.coeff k) x} := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := fun j : ℕ => (2 : ℚ) ^ (j + J)) ?_)
    · rintro _ ⟨j, rfl⟩
      exact w432456 _ (Nat.le_add_left J j)
    · intro x y hxy
      have := pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) hxy
      omega
  have h1 := hQ 1
  rw [eq_zero_of_infinite_isRoot _ hinf, eval_zero, one_smul, hu, add_sub_cancel] at h1
  exact h1.symm

theorem w072630 : w705103 := fun _ _ _ _ _ _ _ _ _ _ _ T T' => le_antisymm (w939281 T T') (w939281 T' T)

end
end w581521.w248003
