import P.M28334
import P.M51503
import P.M52192
import P.M32496
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def w682678 (f : ℝ → ℝ) : Prop := ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace w682678
variable {f f' : ℝ → ℝ}
theorem const (a : ℕ) : w682678 fun _ => a := ⟨a, fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩⟩
theorem v122109 : w682678 fun _ => 1 := by simpa using const 1
theorem v224196 : w682678 fun _ => 2 := by simpa using const 2
theorem v011996 : w682678 fun A => A := ⟨1, fun A h => ⟨by linarith, by simp⟩⟩
theorem mul (h : w682678 f) (h' : w682678 f') : w682678 fun A => f A * f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun A hA => ⟨mul_nonneg (h A hA).1 (h' A hA).1, by
    rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩⟩
theorem add (h : w682678 f) (h' : w682678 f') : w682678 fun A => f A + f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun A hA => ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : w682678 f) (n : ℕ) : w682678 fun A => f A ^ n := by
  obtain ⟨c, h⟩ := h
  exact ⟨c * n, fun A hA => ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩⟩
end w682678

theorem w258983 {P Q : ℕ → Prop} (h : w143928 P) (h' : w143928 Q) : w143928 fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem w583910 {P Q : ℕ → Prop} (h : w143928 P) (h' : ∀ M, 0 < M → P M → Q M) : w143928 Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem w166279 (P : ℕ → ℕ → Prop) (n : ℕ) (h : ∀ a < n, w143928 (P a)) : w143928 fun M => ∀ a < n, P a M := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ _ a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ n ih =>
    exact w583910 (w258983 (ih fun a ha => h a (Nat.lt_succ_of_lt ha)) (h n n.lt_succ_self)) fun M _ x a ha =>
      (Nat.lt_succ_iff_lt_or_eq.1 ha).elim (x.1 a) fun e => e ▸ x.2
theorem w419407 (f : ℕ → ℕ) (n : ℕ) : ∃ c, ∀ a ≤ n, f a ≤ c := ⟨∑ a ∈ Finset.range (n + 1), f a, fun _ ha =>
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))⟩

theorem v414535 : w230523.w459039 := w230523.v414535 w230523.w468026
theorem w086941 (k : w870640) [FiniteDimensional ℚ k] : NumberField k := NumberField.of_module_finite ℚ k
theorem w733121 {k k' : w870640} (h : k ≤ k') [FiniteDimensional ℚ k'] : FiniteDimensional ℚ k :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
theorem v784864 (k : w870640) [FiniteDimensional ℚ k] {x : ℂ} (h : x ∈ k) : IsAlgebraic ℚ x :=
  IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨x, h⟩ : k))
theorem w437417 (σ : ℂ ≃+* ℂ) {s : Set ℂ} {k : w870640} (h : ∀ a ∈ s, σ a ∈ k) :
    ∀ a ∈ IntermediateField.adjoin ℚ s, σ a ∈ k := fun _ ha =>
  IntermediateField.adjoin_le_iff (T := k.comap (σ : ℂ →+* ℂ).toRatAlgHom).2 h ha
theorem w326600 (σ σ' : ℂ ≃+* ℂ) {s : Set ℂ} (h : ∀ a ∈ s, σ a = σ' a) : ∀ a ∈ IntermediateField.adjoin ℚ s, σ a = σ' a :=
  fun _ ha => IntermediateField.adjoin_le_iff (T := ((σ : ℂ →+* ℂ).eqLocusField (σ' : ℂ →+* ℂ)).toIntermediateField
    fun q => by simp [RingHom.mem_eqLocusField]).2 h ha

theorem w361913 {k k' : w870640} (h : k ≤ k') [FiniteDimensional ℚ k'] {κ : Type} (x : κ → k') {E : ℝ}
    (hE : (Module.finrank ℚ k' : ℝ) ≤ E * Module.finrank ℚ k) : ∃ S : Finset (κ → ℂ), (S.card : ℝ) ≤ E ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S := by
  classical
  have := w733121 h
  have a : FiniteDimensional ℚ (IntermediateField.extendScalars h) := ‹FiniteDimensional ℚ k'›
  have b : FiniteDimensional k (IntermediateField.extendScalars h) := Module.Finite.of_restrictScalars_finite ℚ _ _
  have c : Module.finrank ℚ k * Module.finrank k (IntermediateField.extendScalars h) = Module.finrank ℚ k' :=
    Module.finrank_mul_finrank ℚ k (IntermediateField.extendScalars h)
  refine ⟨Finset.univ.image fun (φ : IntermediateField.extendScalars h →ₐ[k] ℂ) i => φ ⟨x i, (x i).2⟩, ?_,
    fun σ hσ => Finset.mem_image.2 ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap _ ℂ), fun a => hσ a a.2⟩, Finset.mem_univ _, rfl⟩⟩
  refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans (AlgHom.card k _ ℂ).le)) ?_
  rw [← c, Nat.cast_mul, mul_comm] at hE
  exact le_of_mul_le_mul_right hE (Nat.cast_pos.2 Module.finrank_pos)

theorem w029812 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) : w521768 O σ.symm := by
  intro a ha hO
  obtain ⟨b, rfl⟩ := σ.surjective a
  have hb : IsAlgebraic ℚ b := by simpa using ha.algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine h b hb (by_contra fun n => ?_)
  have w277002 : b ≠ 0 := by rintro rfl; exact n (zero_mem O)
  have l : O.valuation b⁻¹ < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]; exact .inr n
  have := O.valuation.map_add_lt (h _ hb.inv ((O.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_inv₀, inv_inv] at this
  exact this.elim (inv_ne_zero ((map_ne_zero σ).2 w277002)) fun x => x hO

theorem w003918 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {M : ℕ} (M0 : 0 < M) (w376869 : 8 ∣ M)
    (v : O.valuation (M : ℂ) = 1) : σ (w642562.w882505 M) = w642562.w882505 M := by
  obtain ⟨a, ha⟩ := w376869
  refine w527224.w456837.w853338 (n := M ^ 3) h (by rw [Nat.cast_pow, map_pow, v, one_pow]) ?_
  rw [show M ^ 3 = 8 * M ^ 2 * a by rw [pow_succ]; nth_rewrite 2 [ha]; ring, pow_mul]
  exact (congrArg (· ^ a) (w527224.w456837.w064272 M0).1).trans (one_pow a)
theorem w292822 {σ : ℂ ≃+* ℂ} {M : ℕ} (M0 : 0 < M) (h : σ (w642562.w882505 M) = w642562.w882505 M) : σ (w810138.w882505 M) = w810138.w882505 M := by
  rw [← (w527224.w456837.w064272 M0).2, map_pow]; exact congrArg (· ^ 4) h

section
variable {κ : Type}
theorem w175206 {x y : κ → ℂ} (h : w478944 x y) : w022064 y = w022064 x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [w022064, mul_div_mul_left _ _ s0]
theorem w974397 (σ : ℂ ≃+* ℂ) (x : κ → ℂ) : w022064 (fun i => σ (x i)) = fun i => σ (w022064 x i) := by ext i; simp [w022064]
theorem w958780 {x y : κ → ℂ} (h : w022064 y = w022064 x) : w478944 x y := by
  have z : ∀ j, y j = 0 ↔ x j = 0 := fun j => by
    have : y j / y j = x j / x j := congrFun h (j, j)
    by_cases a : x j = 0 <;> by_cases b : y j = 0 <;> simp_all
  by_cases hx : ∀ j, x j = 0
  · exact ⟨1, one_ne_zero, funext fun j => by simp [hx j, (z j).2 (hx j)]⟩
  obtain ⟨j, hj⟩ := not_forall.1 hx
  have hy : y j ≠ 0 := fun e => hj ((z j).1 e)
  refine ⟨y j / x j, div_ne_zero hy hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at this ⊢
  linear_combination this
variable [Fintype κ]
theorem w552000 {k : w870640} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem w506856 (h0 : v019152) {v : κ → ℂ} (σ : ℂ ≃+* ℂ) {k k' : w870640} [NumberField k] [NumberField k'] {y : κ × κ → k}
    {y' : κ × κ → k'} (hy : ∀ i, (y i : ℂ) = w022064 v i) (hy' : ∀ i, (y' i : ℂ) = σ (w022064 v i)) {q : ℕ}
    (hq : Fintype.card κ ^ 2 ≤ q) : ht y' ≤ q * ht y := by
  rcases eq_or_ne v 0 with rfl | v0
  · have : y' = 0 := funext fun i => Subtype.ext (by simp [hy', w022064])
    rw [this]
    exact le_trans (by simp [ht]) (mul_nonneg (Nat.cast_nonneg q) (w552000 y))
  have a := ((h0.1 κ fun i => σ (v i)).2.2.2 k' y' (fun e => v0 (funext fun i => by simpa using congrFun e i))
    (by rw [w974397]; exact hy')).2
  rw [(h0.1 κ v).2.2.1] at a
  exact a.trans ((mul_le_mul_of_nonneg_left ((h0.1 κ v).2.2.2 k y v0 hy).1 (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (w552000 y)))
end

section
variable {k : w870640} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {t t' : ℝ}
theorem w322135 (h : w654877 k P t) (hQ : ∀ O, Q O → P O) (ht : t ≤ t') : w654877 k Q t' := fun S hS =>
  (h S fun v w573381 => (hS v w573381).imp fun O a => ⟨hQ O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem w842738 (ht : 0 ≤ t) (h : ∀ O, P O → w654877 k P t) : w654877 k P t := fun S hS => by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, w573381⟩
  · simpa using mul_nonneg ht (Nat.cast_nonneg _)
  · obtain ⟨O, a, -⟩ := hS v w573381
    exact h O a S hS
theorem w359202 (wt : w930260) (h : w654877 k P t) (h' : w654877 k P' t')
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → P O ∨ P' O) : w654877 k Q (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b t t') Q (by rintro (_ | _) - <;> assumption)
    fun O a b => (hQ O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  simpa using this
theorem w430143 (wt : w930260) {ι : Type} (s : Finset ι) (R : ι → ValuationSubring ℂ → Prop) (h : ∀ i ∈ s, w654877 k (R i) t)
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, R i O) : w654877 k Q (s.card * t) := by
  simpa using (wt k).1 ι s R (fun _ => t) Q h hQ
theorem w122535 (wt : w930260) {M : ℕ} (M0 : 0 < M) (h : w654877 k (fun O => Q O ∧ O.valuation (M : ℂ) = 1) t) : w654877 k Q (t + M) :=
  w322135 (w359202 wt h ((wt k).2.1 M M0) fun O _ b =>
    ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt.imp (fun x => ⟨b, x⟩) _root_.id) (fun _ => _root_.id)
    (by linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) M)])
end

theorem w799569 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : w591806 U N) (hN : N ≤ N') : w591806 U N' :=
  le_trans h (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 hN), c⟩)
theorem w622667 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : w117227 𝔩 N) (hN : N ≤ N') : w117227 𝔩 N' := h.imp fun _ x => ⟨x.1,
  le_trans x.2 (Submodule.span_mono fun _ y => ⟨y.1, y.2.imp fun _ z => ⟨fun i j => (z.1 i j).trans (Int.ofNat_le.2 hN), z.2⟩⟩)⟩
theorem w623061 {𝔲 : Sub r} {X X' : ℝ} {T T' : w300491 (g + r)} (h : w775760 𝔲 X T T') (hX : X ≤ X') : w775760 𝔲 X' T T' :=
  let ⟨q, N, a, b⟩ := h
  ⟨q, N, a.trans hX, b⟩
theorem w966549 {𝔲 : Sub r} {X : ℝ} {T T' : w300491 (g + r)} (h : w775760 𝔲 X T T') : 0 ≤ X :=
  let ⟨_, N, a, _⟩ := h
  (Nat.cast_nonneg N).trans a
theorem w996828 {𝔲 : Sub r} {B B' : ℕ} {T : w300491 (g + r)} (h : w903345 𝔲 B T) (hB : B ≤ B') : w903345 𝔲 B' T :=
  let ⟨n, a, b, c, d⟩ := h
  ⟨n, a, b, c, w622667 d hB⟩
theorem w017899 {X X' : ℝ} {T : w300491 (g + r)} (h : w908730 X T) (hX : X ≤ X') : w908730 X' T :=
  let ⟨γ, N, a, b, c⟩ := h
  ⟨γ, N, a, b.trans hX, c⟩
theorem w463892 {𝔲 𝔳 : Sub r} (h : w886607 𝔲) (h' : w886607 𝔳) : w886607 (𝔲 ⊔ 𝔳) := fun S hS => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
  exact (h a ha).add (h' b hb)
end w228282.w580425
