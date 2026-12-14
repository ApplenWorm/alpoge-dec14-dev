import P.M93313
import P.M99357
import P.M95504

set_option autoImplicit false
noncomputable section
namespace w175273.w574571
open MvPolynomial w581521 w892357
open w810138 (w478944 w300491)
open w810138.F (v089376 w704162)
open w228282.w642562 (w870640 w022064 ht w909225 w337852 w521768 w703009 w902915 w175206 w606481)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}

def w978267 : Prop := ∀ g, w810138.w143928 fun M => ∀ r, ∃ c : ℕ, ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w703009 M T k y →
  ∃ (𝔥 : w810138.Lie (g + r)) (N : ℕ), w228282.w668408 𝔥 T ∧ 𝔥 ≤ w902915 ⊥ T ∧ w228282.w117227 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
theorem w582963 (l : w228282.w326116) (h : w228282.w642562.w110939) : w978267 := fun g => w228282.w143928.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (w228282.w642562.w519241 l w228282.w642562.w643279 p.1).1, le_rfl, u⟩
theorem w900136 (l : w228282.w326116) (h : w228282.w642562.w078665) : w978267 := fun g => w228282.w143928.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p => by
  obtain ⟨𝔥, N, a, b, c⟩ := h T k y p
  refine ⟨𝔥, N, a, le_inf (fun A m => ?_) fun A m => (w228282.w642562.w294847 l).2 (a.2.1 A m), c⟩
  rw [w228282.w240665, sup_eq_left.2 (show w228282.v482476 g ⊥ ≤ w228282.v804134 T from LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, (rfl : S = 0), rfl⟩; simp))]
  exact (LieSubalgebra.mem_normalizer_iff _ _).2 fun B n => b A m B (((l.w556812 g r).2.2 T p.1).2.1 𝔥 a.2.2 n)
theorem w439676 (l : w228282.w326116) {𝔲 : w228282.Sub r} (hu : w228282.w642562.w886607 𝔲) {p T : w300491 (g + r)} (pm : p ∈ w228282.w982834 g r) (w534253 : T ∈ w228282.v460018 (w228282.v482476 g 𝔲) p)
    {𝔥 : w810138.Lie (g + r)} (a1 : w228282.w668408 𝔥 T) (a2 : 𝔥 ≤ w902915 ⊥ T) :
    w228282.w668408 (w228282.v482476 g 𝔲 ⊔ 𝔥) T ∧ w228282.v460018 (w228282.v482476 g 𝔲 ⊔ 𝔥) T = w228282.v460018 (w228282.w240665 𝔲 p) p := by
  have le : w228282.v482476 g ⊥ ≤ w228282.v482476 g 𝔲 := LieSubalgebra.lieSpan_mono fun _ ⟨S, x, e⟩ => ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, w780697, -⟩ := w228282.w642562.w765613 l hu (a1.w831843 l) ((w228282.w208748 a2 T).trans ((w228282.w642562.w791279 l w228282.w642562.w643279 w534253.1).trans
    (w228282.w208748 (sup_le_sup_left le _) T)))
  rw [← w228282.w642562.w408916 l hu pm w534253]
  exact ⟨a1.up le_sup_right u1.2.1, w780697.antisymm (w228282.w208748 (sup_le ((((l.w556812 g r).2.2 T w534253.1).2.1 𝔥 a1.2.2).trans le_sup_right)
    le_sup_left) T)⟩

theorem w357994 {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : w478944 a a') (h' : w478944 b b') :
    w478944 (fun i : κ × κ' => a i.1 * b i.2) fun i => a' i.1 * b' i.2 := by
  obtain ⟨⟨s, s0, rfl⟩, t, t0, rfl⟩ := And.intro h h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem w544126 (σ : ℂ ≃+* ℂ) {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : w478944 (fun i => σ (a i)) a') (h' : w478944 (fun i => σ (b i)) b') :
    w478944 (fun i : κ × κ' => σ (a i.1 * b i.2)) fun i => a' i.1 * b' i.2 := by simpa only [map_mul] using w357994 h h'
theorem w661369 {a : κ → ℂ} {b : κ' → ℂ} (h : a ≠ 0) (h' : b ≠ 0) {P : ℂ → Prop}
    (u : ∀ i, P (w022064 (fun i : κ × κ' => a i.1 * b i.2) i)) : (∀ i, P (w022064 a i)) ∧ ∀ i, P (w022064 b i) := by
  obtain ⟨⟨s, s0⟩, t, t0⟩ := And.intro (Function.ne_iff.1 h) (Function.ne_iff.1 h')
  exact ⟨fun i => (mul_div_mul_right _ _ t0).subst (u ((i.1, t), (i.2, t))), fun i => (mul_div_mul_left _ _ s0).subst (u ((s, i.1), (s, i.2)))⟩
theorem w492338 {ξ w005195 : κ → ℂ} {O : ValuationSubring ℂ} (h : w337852 ξ w005195 O) (e : κ' → κ) : w337852 (ξ ∘ e) (w005195 ∘ e) O := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨σ, s, rfl⟩
theorem w032220 {ξ w005195 : κ → ℂ} {O : ValuationSubring ℂ} (h : w337852 ξ w005195 O) : w337852 w005195 ξ O := by
  obtain ⟨σ, s, rfl⟩ := h
  refine ⟨σ.symm, fun a al m => ?_, funext fun i => (σ.symm_apply_apply _).symm⟩
  have w741901 := w810138.w557246.w068119 (σ.symm : ℂ →+* ℂ) al
  obtain ⟨b, rfl⟩ := σ.surjective a
  rw [RingHom.coe_coe, σ.symm_apply_apply] at w741901
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine s b w741901 (by_contra fun n => ?_)
  have u := not_le.1 (mt (O.valuation_le_one_iff b).1 n)
  have v : O.valuation b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u
  have w := O.valuation.map_add_lt (s _ w741901.inv ((O.valuation_le_one_iff _).1 v.le)) v
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 fun e : b = 0 => n (e ▸ zero_mem O))))] at w
  exact w.not_ge ((O.valuation_le_one_iff _).2 m)
theorem w427369 (σ : ℂ ≃+* ℂ) {K k k₃ : w870640} [NumberField k] {ξ : κ → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ))
    (h1 : ∀ a ∈ K, σ a ∈ k₃) (h2 : ∀ i, σ (ξ i) ∈ k₃) : ∃ (k' : w870640) (_ : NumberField k') (_ : NumberField (k ⊔ k' : w870640)),
      w909225 k' = w909225 k ∧ (finrank ℚ (k ⊔ k' : w870640) : ℝ) ≤ finrank ℚ k ^ 2 ∧ (∀ a ∈ k, σ a ∈ k') ∧ k' ≤ k₃ := by
  have e := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  haveI := e.toLinearEquiv.finiteDimensional
  haveI : NumberField (k.map (σ : ℂ →+* ℂ).toRatAlgHom) := {}
  refine ⟨_, this, {}, by rw [w909225, w909225, NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq], ?_,
    fun a m => ⟨a, m, rfl⟩, IntermediateField.map_le_iff_le_comap.2 (hk.trans_le (sup_le h1
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h2))))⟩
  exact_mod_cast (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.toLinearEquiv.finrank_eq, sq])
theorem w978364 (k : w870640) [NumberField k] {x : κ → ℂ} (h : ∀ i, w022064 x i ∈ k) : w810138.F.w047238 ⊥ (finrank ℚ k) x := by
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun a => bot_le (a := k.toSubfield) a.2
  haveI : FiniteDimensional ℚ L := (inferInstance : FiniteDimensional ℚ k)
  exact ⟨L, Module.Finite.of_restrictScalars_finite ℚ _ _, Nat.le_of_dvd Module.finrank_pos
    (Dvd.intro_left _ (Module.finrank_mul_finrank ℚ (⊥ : Subfield ℂ) L)), fun i j => h (j, i)⟩

theorem w348061 [Fintype κ] [Fintype κ'] {μ : Type} {P : MvPolynomial (κ × κ') ℂ} {d : ℕ} (h : P.IsHomogeneous d) (ι : P.support → μ)
    (c : κ') : ∃ F : MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) d ∧
      ∀ (a : μ → ℂ) x y, (∀ m, a (ι m) = P.coeff m) →
        aeval (Sum.elim (Sum.elim a (w022064 y)) x) F = (y c)⁻¹ ^ d * eval (fun i => x i.1 * y i.2) P := by
  refine ⟨∑ m, X (.inl (.inl (ι m))) * ∏ e, (X (.inr e.1) * X (.inl (.inr (e.2, c)))) ^ m.1 e,
    IsWeightedHomogeneous.sum _ _ _ fun m _ => ?_, fun a x y e => ?_⟩
  · rw [← h (mem_support_iff.1 m.2), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
    exact (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun e _ =>
      ((isWeightedHomogeneous_X ℤ _ (Sum.inr e.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl (Sum.inr (e.2, c))))).pow (m.1 e))
  · rw [← w228282.w145791 h, eval_eq', ← Finset.sum_coe_sort P.support]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, e, w022064, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul, mul_left_comm (x _)]
theorem v892529 [Fintype κ] [Fintype κ'] {A A' : Type} {X : Set A} {X' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {K : w870640} {V}
    (h : w810138.F.v556251 (X ×ˢ X') (w704162 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) V) : ∃ (μ : Type) (_ : Fintype μ)
    (a : μ → K) (𝒢 : Finset (MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ)),
      (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) ∧ ∀ y ∈ X', θ' y ≠ 0 →
      {T | (T, y) ∈ V} = {T ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim (Sum.elim (fun i => (a i : ℂ)) (w022064 (θ' y))) (θ T)) F = 0} := by
  classical
  obtain ⟨𝒯, w228200, rfl⟩ := h
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (κ × κ') ℂ) {P : MvPolynomial (κ × κ') ℂ |
    (∃ k, P.IsHomogeneous k) ∧ (∀ m, P.coeff m ∈ K) ∧ (fun x : A × A' => eval (fun i => θ x.1 i.1 * θ' x.2 i.2) P) ∈ 𝒯}).1
      (IsNoetherian.noetherian _)
  choose d hd using fun P : s => (s1 P.2).1
  choose F f1 f2 using fun p : s × κ' => w348061 (μ := Σ P : s, P.1.support) (hd p.1) (fun m => ⟨p.1, m⟩) p.2
  refine ⟨Σ P : s, P.1.support, inferInstance, fun i => ⟨_, (s1 i.1.2).2.1 i.2⟩, Finset.univ.image F,
    Finset.forall_mem_image.2 fun p _ => ⟨_, f1 p⟩, fun y m n => Set.ext fun T => and_congr (and_iff_left m)
      ⟨fun u => Finset.forall_mem_image.2 fun p _ => (f2 p _ _ _ fun _ => rfl).trans (mul_eq_zero_of_right _ (u _ (s1 p.1.2).2.2)),
        fun u f hf => ?_⟩⟩
  obtain ⟨k, P, p1, p2, rfl⟩ := w228200 hf
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  have : Submodule.span _ ↑s ≤ RingHom.ker (eval fun i : κ × κ' => θ T i.1 * θ' y i.2) := Submodule.span_le.2 fun Q q =>
    (mul_eq_zero.1 ((f2 (⟨Q, q⟩, c) _ _ _ fun _ => rfl).symm.trans (u _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).resolve_left
      (pow_ne_zero _ (inv_ne_zero hc))
  exact this (s2.le (Submodule.subset_span ⟨⟨k, p1⟩, p2, hf⟩))

theorem w312980 {A : Type} {θ : A → κ → ℂ} {P J : A → Prop} {C X : ℝ} {c : ℕ} (w468464 : 2 ≤ X) (h : ∀ F : Finset A, (∀ p ∈ F, P p) →
    (∀ p ∈ F, ∀ q ∈ F, w478944 (θ p) (θ q) → p = q) → C * ((X ^ 2) ^ c) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < F.card → ∃ p ∈ F, J p)
    (S : Finset (κ × κ → ℂ)) (hS : ∀ a ∈ S, ∃ p, P p ∧ ¬ J p ∧ w022064 (θ p) = a) : (S.card : ℝ) ≤ |C| * X := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, a1⟩
  · simpa using mul_nonneg (abs_nonneg C) (zero_le_two.trans w468464)
  haveI : Nonempty A := ⟨(hS a₀ a1).choose⟩
  choose! f w085608 f1 f2 using hS
  have := mt (h (S.image f) (Finset.forall_mem_image.2 w085608) (Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2
    fun a' ha' e => by rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', w175206 e]])) fun ⟨_, h, jp⟩ =>
      (Finset.mem_image.1 h).elim fun a u => f1 a u.1 (u.2 ▸ jp)
  rw [Finset.card_image_of_injOn fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha'], not_lt] at this
  refine this.trans (mul_le_mul (le_abs_self C) ((Real.rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by nlinarith) (Nat.le_succ c)) (by positivity)).trans_eq ?_) (by positivity) (abs_nonneg C))
  rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]

theorem w232604 {h h' R β U P : ℝ} (h0 : 0 ≤ h') (w669257 : 0 ≤ R) (w564077 : 0 ≤ β) (w647341 : 0 ≤ U) (w047994 : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (w694113 : h ≤ P * (R + P * β + U + P * h')) : h ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u w047994
  have w222759 : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U w647341]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (w222759 (by linarith))
  have a3 := w694113.trans (w222759 (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [w222759 a2, w222759 s0, w222759 (w222759 s0)]))
  linarith [w222759 s0, w222759 (w222759 s0), w222759 (w222759 (w222759 s0))]
theorem v952775 {h h' hM R s σ δ n C w722121 w519884 w809109 w930378 w032096 w900349 lL W P Y Z : ℝ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h2 : 0 ≤ hM) (w669257 : 0 ≤ R) (n0 : 0 ≤ n)
    (w930011 : 1 ≤ δ) (w702372 : 0 ≤ w900349) (l1 : 0 ≤ lL) (a0 : 0 ≤ w032096) (w279962 : 0 ≤ Y) (w150579 : s ≤ δ) (w749787 : δ ^ 2 ≤ Z) (ZY : δ * Y ≤ W * Z)
    (hP : P = 1 + |w722121| + |w519884| + |w809109| + n ^ 3 * (1 + 4 * |C|) + n) (hσ : σ ≤ (1 + 4 * |C|) / (14 * P ^ 4))
    (e1 : R ≤ w930378 * δ ^ 2 + (s * w900349 + n ^ 3 * ((h + h' + R) * σ + s * (lL + Y))))
    (e2 : h' ≤ w519884 * (R + ((h + h' + R) / (14 * P ^ 4) + Y) + δ ^ 2)) (w033666 : hM ≤ w809109 * (h' + 1))
    (w694113 : h ≤ w722121 * (R + n * ((h + h' + R) / (14 * P ^ 4) + Y) + δ + (w032096 + hM))) :
    n * δ + h + 2 ≤ (n + 14 * P ^ 4 * (|w930378| + w900349 + n ^ 3 * (lL + W) + (n + 1) * W + 1 + w032096 + |w809109|) + 2) * Z := by
  have w747348 := abs_nonneg w722121
  have w583709 := abs_nonneg w519884
  have w462446 := abs_nonneg w809109
  have w810668 : 0 ≤ n ^ 3 * (1 + 4 * |C|) := by positivity
  have w047994 : 1 ≤ P := by linarith
  have w970999 : δ ≤ Z := by nlinarith
  have w564077 : 0 ≤ (h + h' + R) / (14 * P ^ 4) := by positivity
  have a1 := mul_le_mul (le_abs_self w930378) w749787 (by positivity) (abs_nonneg _)
  have a2 := mul_le_mul_of_nonneg_right (w150579.trans w970999) w702372
  have a3 := mul_le_mul_of_nonneg_left hσ (show 0 ≤ n ^ 3 * (h + h' + R) by positivity)
  have w560602 : n ^ 3 * (s * (lL + Y)) ≤ n ^ 3 * ((lL + W) * Z) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have w531508 : Y ≤ W * Z := (le_mul_of_one_le_left w279962 w930011).trans ZY
  have w142267 := mul_le_mul_of_nonneg_left w531508 n0
  have a7 := w033666.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have u : ∀ x, 0 ≤ x → x ≤ x * Z := fun x u => le_mul_of_one_le_right u (by linarith)
  have w955566 : 0 ≤ n ^ 3 * ((lL + W) * Z) := mul_nonneg (by positivity) (by nlinarith)
  rw [show n ^ 3 * (h + h' + R) * ((1 + 4 * |C|) / (14 * P ^ 4)) = n ^ 3 * (1 + 4 * |C|) * ((h + h' + R) / (14 * P ^ 4)) by ring] at a3
  have e := mul_div_cancel₀ (h + h' + R) (show 14 * P ^ 4 ≠ 0 by positivity)
  generalize (h + h' + R) / (14 * P ^ 4) = β at *
  have c1 := mul_le_mul_of_nonneg_right (show n ^ 3 * (1 + 4 * |C|) ≤ P by linarith) w564077
  have c2 := mul_le_mul_of_nonneg_right (show n ≤ P by linarith) w564077
  have w915672 := mul_le_mul_of_nonneg_right (show |w809109| ≤ P by linarith) h1
  have w905775 := mul_nonneg n0 w279962
  have w383179 := u _ (abs_nonneg w930378)
  have w550517 := abs_nonneg w930378
  have := w232604 (U := (|w930378| + w900349 + n ^ 3 * (lL + W) + (n + 1) * W + 1 + w032096 + |w809109|) * Z) h1 w669257 w564077
    (by linarith [u _ w702372, u _ a0, u _ w462446]) w047994 e (by linarith [u _ a0, u _ w462446])
    (e2.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ w702372, u _ a0, u _ w462446]) (by positivity) (by linarith)))
    (w694113.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ w702372, u _ a0, u _ w462446]) (by positivity) (by linarith)))
  linarith [mul_le_mul_of_nonneg_left w970999 n0]
end w175273.w574571
