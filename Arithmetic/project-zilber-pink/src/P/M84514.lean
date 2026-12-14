import P.M93073

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w245920.v413950
open Matrix MvPolynomial Function

theorem w006465 (V : ValuationSubring ℂ) {σ : ℂ ≃+* ℂ} (h : ∀ a ∈ V, V.valuation (σ a - a) < 1) (z : ℂ) : σ z ∈ V ↔ z ∈ V := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => by
    simpa using add_mem ((V.valuation_le_one_iff _).1 (h z m).le) m⟩
  have z0 : z ≠ 0 := fun e => n (e ▸ zero_mem V)
  have a : V.valuation z⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 z0), ← not_le, V.valuation_le_one_iff]; exact n
  have b := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (σ.map_ne_zero_iff.2 z0)), ← not_le,
    V.valuation_le_one_iff] at b
  exact b m
theorem w642268 (A : Subring ℂ) {σ : ℂ ≃+* ℂ} (h : ∀ a ∈ A, σ a = a) {z : ℂ} (m : IsIntegral A z) : IsIntegral A (σ z) :=
  m.map (⟨σ.toRingHom, fun a => h _ a.2⟩ : ℂ →ₐ[A] ℂ)
theorem w339292 {O V : Subring ℂ} (l : O ≤ V) (s : V →+* ℂ) (hV : ∀ a, a ∈ V ↔ ∃ b c : O, s (Subring.inclusion l c) ≠ 0 ∧ a * c = b)
    {σ σ' : ℂ ≃+* ℂ} (h : ∀ a ∈ O, σ a ∈ O) (h' : ∀ a ∈ O, σ.symm a ∈ O)
    (e : ∀ a a' : O, σ a = a' → σ' (s (Subring.inclusion l a)) = s (Subring.inclusion l a')) :
    (∀ z, σ z ∈ V ↔ z ∈ V) ∧ ∀ z z' : V, σ z = z' → σ' (s z) = s z' := by
  refine ⟨fun z => ⟨fun m => ?_, fun m => ?_⟩, fun z z' q => ?_⟩
  · obtain ⟨b, c, n, q⟩ := (hV _).1 m
    refine (hV _).2 ⟨⟨_, h' _ b.2⟩, ⟨_, h' _ c.2⟩, fun o => n ?_, σ.injective (by simpa using q)⟩
    rw [← e ⟨_, h' _ c.2⟩ c (by simp), o, map_zero]
  · obtain ⟨b, c, n, q⟩ := (hV _).1 m
    exact (hV _).2 ⟨⟨_, h _ b.2⟩, ⟨_, h _ c.2⟩, e c ⟨_, h _ c.2⟩ rfl ▸ σ'.map_ne_zero_iff.2 n, by simp [← q]⟩
  · obtain ⟨b, c, n, r⟩ := (hV _).1 z.2
    refine mul_right_cancel₀ (σ'.map_ne_zero_iff.2 n) ?_
    rw [← map_mul, ← map_mul, show z * Subring.inclusion l c = Subring.inclusion l b from Subtype.ext r, e b ⟨_, h _ b.2⟩ rfl,
      e c ⟨_, h _ c.2⟩ rfl, ← map_mul]
    exact congrArg s (Subtype.ext (by simp [← r, ← q]))
variable {p n : ℕ} [hp : Fact p.Prime]
abbrev w892880 (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
theorem v791575 {g : w892880 n ℤ_[p]} {γ : GL (Fin n) ℤ} (h : ∀ k k', (p : ℤ_[p]) ^ 1 ∣ g k k' - γ.1 k k') : IsUnit g := by
  have e : (IsLocalRing.residue ℤ_[p]).mapMatrix g = (Int.castRingHom _).mapMatrix γ.1 := Matrix.ext fun k k' => by
    have := (IsLocalRing.residue_eq_zero_iff _).2 ((PadicInt.maximalIdeal_eq_span_p (p := p)).symm ▸
      Ideal.mem_span_singleton.2 (pow_one (p : ℤ_[p]) ▸ h k k'))
    simpa [sub_eq_zero] using this
  rw [isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, e]
  exact ((isUnit_iff_isUnit_det _).1 (γ.isUnit.map _)).ne_zero
theorem small (A C : w892880 n ℤ_[p]) {B : w892880 n ℤ_[p]} {ε : ℝ} (e : 0 ≤ ε) (h : ∀ i j, ‖B i j‖ ≤ ε) (i j) : ‖(A * B * C) i j‖ ≤ ε := by
  simp only [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e fun k _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e fun l _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (h _ _)
def w646443 {K : Type} [Field K] [CharZero K] (c : Fin n → w892880 n ℤ) (Q : MvPolynomial (Fin n) ℚ) (G : w892880 n K) : Prop := ∀ x : Fin n → K,
  G * ∑ i, x i • (c i).map (Int.cast : ℤ → K) = (∑ i, (G *ᵥ x) i • (c i).map (Int.cast : ℤ → K)) * G ∧ aeval (G *ᵥ x) Q = aeval x Q
theorem w530983 {K : Type} [NormedField K] [CharZero K] (j : ℚ_[p] →+* K) (hj : ∀ a, ‖j a‖ = ‖a‖) (c Q) (g : w892880 n ℤ_[p])
    (h : ∀ k, ∃ γ : w892880 n ℤ, w646443 c Q (γ.map (Int.cast : ℤ → K)) ∧ ∀ i i', (p : ℤ_[p]) ^ k ∣ g i i' - γ i i') :
    w646443 c Q ((g.map (↑)).map j) := by
  choose γ a b using h
  have cl : IsClosed {G : w892880 n K | w646443 c Q G} := by
    simp only [w646443, Set.setOf_forall, Set.setOf_and, ← eval_map, aeval_def]
    exact isClosed_iInter fun x => (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq ((continuous_eval _).comp (by fun_prop)) continuous_const)
  refine cl.mem_of_tendsto (f := fun k => (γ k).map (Int.cast : ℤ → K)) (b := Filter.atTop)
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun i' => ?_) (.of_forall a)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg) (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))))
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.mem_span_singleton.2 (b k i i'))
  rw [PadicInt.norm_def, ← hj, _root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  rw [norm_sub_rev]
  simpa [Matrix.map, of_apply] using this
theorem w163803 (ν : AbsoluteValue ℂ ℝ) (j : ℚ_[p] →+* ℂ) (hj : ∀ a, ν (j a) = ‖a‖) (c Q) (g : w892880 n ℤ_[p])
    (h : ∀ k, ∃ γ : w892880 n ℤ, w646443 c Q (γ.map (Int.cast : ℤ → ℂ)) ∧ ∀ i i', (p : ℤ_[p]) ^ k ∣ g i i' - γ i i') :
    w646443 c Q ((g.map (↑)).map j) := @w530983 p n hp ℂ ν.toNormedField _ j hj c Q g h
theorem lam (c : Fin n → w892880 n ℤ) (w842588 : Injective fun x : Fin n → ℚ => ∑ i, x i • (c i).map (Int.cast : ℤ → ℚ))
    (Q : MvPolynomial (Fin n) ℚ) (q : ℚ_[p]) : ∃ P : MvPolynomial (Fin n × Fin n) ℚ_[p], ∀ (j : ℚ_[p] →+* ℂ) (G B : w892880 n ℂ) x,
      w646443 c Q G → IsUnit G → G * B = (∑ i, x i • (c i).map (Int.cast : ℤ → ℂ)) * G →
        eval₂ j (fun i => B i.1 i.2) P = aeval x Q - j q := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℚ fun i => (c i).map (Int.cast : ℤ → ℚ)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 w842588)
  have d : ∀ i k, ∑ a, ∑ b, g (single a b 1) i * c k a b = if i = k then 1 else 0 := fun i k => by
    have := congrFun (LinearMap.congr_fun hg (Pi.single k 1)) i
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, matrix_eq_sum_single ((c k).map _)] at this
    simp only [map_sum, Finset.sum_apply, LinearMap.id_apply, Pi.single_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_one ((c k).map _ a b), ← smul_eq_mul ((c k).map _ a b), ← smul_single, map_smul, mul_comm]; rfl
  refine ⟨aeval (fun i => ∑ a, ∑ b, C (g (single a b 1) i : ℚ_[p]) * X (a, b)) Q - C q, fun j G B x k u e => ?_⟩
  obtain ⟨G, rfl⟩ := u
  have k := k (G⁻¹.1 *ᵥ x)
  rw [mulVec_mulVec, G.mul_inv, one_mulVec, ← e, G.mul_right_inj] at k
  rw [← coe_eval₂Hom, map_sub, eval₂Hom_C, k.2, ← k.1]
  refine congrArg (· - _) ((comp_aeval_apply (f := _) (eval₂Hom j _).toRatAlgHom Q).trans (congrArg (aeval · Q) (funext fun i => ?_)))
  generalize G⁻¹.1 *ᵥ x = y
  have : y i = ∑ k, y k * ((∑ a, ∑ b, g (single a b 1) i * c k a b : ℚ) : ℂ) := by simp [d, apply_ite]
  rw [this]
  simp only [RingHom.toRatAlgHom_apply, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', map_ratCast, Matrix.sum_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin n) (f := fun k a => ∑ b, y k * (_ * ((c k a b : ℤ) : ℂ)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
omit hp in
theorem w805287 {d d₀ : ℕ} (d0 : 0 < d₀) {A B U U' I : w892880 n ℤ} {α β : w892880 n ℚ} (e : A.map (Int.cast : ℤ → ℚ) = (d₀ : ℚ) • α)
    (e' : B.map (Int.cast : ℤ → ℚ) = (d₀ : ℚ) • β) (l : ∀ i j, (d₀ : ℤ) ∣ (U' * A - B * U) i j) (hi : ∀ i j, (d₀ : ℤ) ∣ (I * U - 1) i j)
    (h : ∀ i j, (d * α i j).den = 1) (i j) : (d * β i j).den = 1 := by
  let r : w892880 n ℤ →+* w892880 n (ZMod d₀) := (Int.castRingHom _).mapMatrix
  have z : ∀ A, r A = 0 ↔ ∀ i j, (d₀ : ℤ) ∣ A i j := fun A => by
    simp [r, ← Matrix.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have n0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have s : r (d • A) = 0 := (z _).2 fun i j => ⟨(d * α i j).num, by
    have := congrFun₂ e i j
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Rat.coe_int_num_of_den_eq_one (h i j), Matrix.smul_apply, nsmul_eq_mul, Int.cast_mul, this]
    push_cast; ring⟩
  have t := (z _).2 hi
  have t' := (z _).2 l
  rw [map_sub, sub_eq_zero, map_mul] at t t'
  rw [_root_.map_one, mul_eq_one_comm] at t
  obtain ⟨c, hc⟩ := (z (d • B)).1 (by
    rw [map_nsmul, ← mul_one (r B), ← t, ← mul_assoc, ← _root_.map_mul, ← t', ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, s,
      mul_zero, zero_mul]) i j
  have := congrFun₂ e' i j
  rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
  have hc := congrArg (Int.cast : ℤ → ℚ) hc
  rw [Matrix.smul_apply, nsmul_eq_mul, Int.cast_mul, this, mul_left_comm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hc
  rw [mul_left_cancel₀ n0 hc, Rat.den_intCast]
theorem w135865 {d₀ : ℕ} (d0 : 0 < d₀) {A B : w892880 n ℤ} {U U' : ℕ → w892880 n ℤ} {α β : w892880 n ℚ} (e : A.map (Int.cast : ℤ → ℚ) = (d₀ : ℚ) • α)
    (e' : B.map (Int.cast : ℤ → ℚ) = (d₀ : ℚ) • β) (l : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (U' N * A - B * U N) i j) {a a' : w892880 n ℤ_[p]}
    (h : ∀ j i i', (p : ℤ_[p]) ^ j ∣ a i i' - U (p ^ j) i i') (h' : ∀ j i i', (p : ℤ_[p]) ^ j ∣ a' i i' - U' (p ^ j) i i') :
    a'.map (↑) * α.map (algebraMap ℚ ℚ_[p]) = β.map (algebraMap ℚ ℚ_[p]) * a.map (↑) := by
  have k : a' * A.map (↑) = B.map (↑) * a := Matrix.ext fun i i' => PadicInt.ext_of_toZModPow.1 fun j => by
    simp only [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_intCast] at h h'
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (l _ (pow_pos hp.out.pos j) i i')
    simpa [mul_apply, h, h', sub_eq_zero] using this
  have c : ∀ {A : w892880 n ℤ} {α : w892880 n ℚ}, A.map (Int.cast : ℤ → ℚ) = (d₀ : ℚ) • α → PadicInt.Coe.ringHom.mapMatrix (A.map (↑) : w892880 n ℤ_[p]) =
      (d₀ : ℚ_[p]) • α.map (algebraMap ℚ ℚ_[p]) := fun e => Matrix.ext fun i j => by
    simpa using congrArg (algebraMap ℚ ℚ_[p]) (congrFun₂ e i j)
  have := congrArg PadicInt.Coe.ringHom.mapMatrix k
  rw [_root_.map_mul, _root_.map_mul, c e, c e', mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') this
def w231743 {F : Type} [Field F] (Q : MvPolynomial (Fin n) ℚ) (g : w892880 n F) : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (f : F →+* A) (x : Fin n → A), aeval (g.map f *ᵥ x) Q = aeval x Q
omit hp in
theorem w231743.w783540 {F : Type} [Field F] [CharZero F] {Q} {α β : w892880 n ℚ} {a a' : w892880 n F} (u : IsUnit a) (h : w231743 Q a) (h' : w231743 Q a')
    (hα : w231743 Q α) (e : a' * α.map (algebraMap ℚ F) = β.map (algebraMap ℚ F) * a) : w231743 Q β := fun A _ _ f x => by
  obtain ⟨a, rfl⟩ := u
  let y : Fin n → MvPolynomial (Fin n) F := a⁻¹.1.map C *ᵥ X
  have t : a.1.map C *ᵥ y = X := by rw [mulVec_mulVec, ← Matrix.map_mul, a.mul_inv, Matrix.map_one _ C_0 C_1, one_mulVec]
  have k := (h' _ C (α.map (C.comp (algebraMap ℚ F)) *ᵥ y)).trans ((hα _ _ y).trans (h _ C y).symm)
  rw [mulVec_mulVec, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, e, Matrix.map_mul, ← mulVec_mulVec, t] at k
  have g : ∀ (B : Type) [CommRing B] [Algebra ℚ B] (z : Fin n → B),
      aeval z (aeval (β.map C *ᵥ X : Fin n → MvPolynomial (Fin n) ℚ) Q) = aeval (β.map (algebraMap ℚ B) *ᵥ z) Q := fun B _ _ z =>
    (comp_aeval_apply (f := _) (aeval z) Q).trans (congrArg (aeval · Q) (funext fun i => by simp [mulVec, dotProduct]))
  have i : Injective (aeval X : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) F) := by
    rw [show (aeval X : MvPolynomial (Fin n) ℚ →ₐ[ℚ] _) = mapAlgHom (Algebra.ofId ℚ F) from algHom_ext fun i => by simp]
    exact map_injective (algebraMap ℚ F) (algebraMap ℚ F).injective
  rw [Subsingleton.elim f (algebraMap ℚ A), ← g, i ((g _ X).trans k)]

end w581521.w245920.v413950
