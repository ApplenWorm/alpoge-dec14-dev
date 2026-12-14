import P.M81494

noncomputable section

open NumberField Height Real Module w341306 w341306.w618655.w169200 IntermediateField

namespace w675311.D.w968977

section
variable {K : Type} [Field K] [NumberField K] {c m p q M M₀ : ℕ} {τ : Fin (q + 1) → K} {u : Fin c → Fin p → K}
  {J : Fin c → K} {f : K}

theorem v807956 (M0 : 0 < M) (w064955 : 0 < M₀) (w085608 : f ≠ 0) (t0 : ∀ a, τ a ≠ 0) (w847787 : ∀ j, J j ≠ 0) (w : FinitePlace K)
    (hf : ∃ j, ∀ a, w (M₀ * (f * τ a)) ≤ w (J j) ^ m)
    (hg : w (M : K) = 1 → w (M₀ : K) = 1 → ∃ (j : _) (ξ : K), (w ξ < 1 ∨ ξ = 1 ∧ ∀ i, w (u j i) = 1) ∧
      ∀ a, w (f * τ a) ≤ w (J j * ξ) ^ m) :
    ∃ j, ∃ t : ℝ, (t = v558972 w ∨ t = 0 ∧ ∀ i, w (u j i) = 1) ∧ ∀ a,
      log (w (f * τ a)) ≤ m * (log (w (J j)) - t) - (m + 1) * log (w ((M * M₀ : ℕ) : K)) := by
  have w277002 : (M₀ : K) ≠ 0 := Nat.cast_ne_zero.2 w064955.ne'
  have w314287 : ((M * M₀ : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos M0 w064955).ne'
  have mu : w ((M * M₀ : ℕ) : K) = w (M : K) * w (M₀ : K) := by rw [Nat.cast_mul, map_mul]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have l1 : w ((M * M₀ : ℕ) : K) ≤ w (M₀ : K) := mu ▸ mul_le_of_le_one_left (apply_nonneg w _) (w873529 w M)
  have w603763 : ∀ {y : K}, y ≠ 0 → 0 < w y := fun h => FinitePlace.pos_iff.2 h
  have w785716 : ∀ a, 0 < w (f * τ a) := fun a => w603763 (mul_ne_zero w085608 (t0 a))
  obtain l | e := (w873529 w (M * M₀)).lt_or_eq
  · obtain ⟨j, k⟩ := hf
    refine ⟨j, v558972 w, .inl rfl, fun a => ?_⟩
    have r := log_le_log (w603763 (mul_ne_zero w277002 (mul_ne_zero w085608 (t0 a)))) (k a)
    rw [map_mul, log_mul (w603763 w277002).ne' (w785716 a).ne', log_pow] at r
    nlinarith [w739387 w w314287 l, log_le_log (w603763 w314287) l1]
  · have e1 : w (M₀ : K) = 1 := le_antisymm (w873529 w _) (e ▸ l1)
    obtain ⟨j, ξ, k, r⟩ := hg (by rwa [mu, e1, mul_one] at e) e1
    rw [e, log_one, mul_zero]
    obtain l | ⟨rfl, k⟩ := k
    · refine ⟨j, v558972 w, .inl rfl, fun a => ?_⟩
      have x1 : w ξ ≤ exp (-v558972 w) := by
        by_cases x0 : ξ = 0
        · rw [x0, map_zero]
          exact (exp_pos _).le
        · exact (log_le_iff_le_exp (w603763 x0)).1 (w739387 w x0 l)
      have r1 : w (J j * ξ) ^ m ≤ (w (J j) * exp (-v558972 w)) ^ m := by
        rw [map_mul]
        exact pow_le_pow_left₀ (mul_nonneg (apply_nonneg w _) (apply_nonneg w _))
          (mul_le_mul_of_nonneg_left x1 (apply_nonneg w _)) m
      have r2 := log_le_log (w785716 a) ((r a).trans r1)
      rw [log_pow, log_mul (w603763 (w847787 j)).ne' (exp_pos _).ne', log_exp] at r2
      linarith
    · refine ⟨j, 0, .inr ⟨rfl, k⟩, fun a => ?_⟩
      have r2 := log_le_log (w785716 a) (r a)
      rw [log_pow, mul_one] at r2
      linarith

theorem v388482 (M0 : 0 < M) (w064955 : 0 < M₀) (w085608 : f ≠ 0) (t0 : ∀ a, τ a ≠ 0) (w847787 : ∀ j, J j ≠ 0) (u0 : ∀ j i, u j i ≠ 0)
    (hi : ∀ w : InfinitePlace K, ∃ j, ∀ a, w (f * τ a) ≤ M₀ * w (J j) ^ m)
    (hf : ∀ w : FinitePlace K, ∃ j, ∀ a, w (M₀ * (f * τ a)) ≤ w (J j) ^ m)
    (hg : ∀ w : FinitePlace K, w (M : K) = 1 → w (M₀ : K) = 1 → ∃ (j : _) (ξ : K),
      (w ξ < 1 ∨ ξ = 1 ∧ ∀ i, w (u j i) = 1) ∧ ∀ a, w (f * τ a) ≤ w (J j * ξ) ^ m) :
    ∃ (a : InfinitePlace K → Fin c) (b : FinitePlace K → Fin c) (t : FinitePlace K → ℝ) (s : Finset (FinitePlace K)),
      (∀ w, t w = v558972 w ∨ t w = 0 ∧ ∀ i, w (u (b w) i) = 1) ∧ (∀ w ∉ s, ∀ j, w (J j) = 1 ∧ ∀ i, w (u j i) = 1) ∧
      logHeight τ ≤ m * (∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s, (log (w (J (b w))) - t w)) +
        finrank ℚ K * (log M₀ + (m + 1) * (log M + log M₀)) := by
  classical
  choose a ha using hi
  choose b t ht hb using fun w => v807956 M0 w064955 w085608 t0 w847787 w (hf w) (hg w)
  have w314287 : 0 < M * M₀ := Nat.mul_pos M0 w064955
  have w047994 : (0 : ℝ) < M₀ := Nat.cast_pos.2 w064955
  obtain ⟨s₁, h₁⟩ := v241572 (fun i => f * τ i) fun i => mul_ne_zero w085608 (t0 i)
  obtain ⟨s₂, h₂⟩ := v241572 J w847787
  obtain ⟨s₃, h₃⟩ := v241572 (fun q : Fin c × Fin p => u q.1 q.2) fun q => u0 q.1 q.2
  obtain ⟨s₄, h₄⟩ := v241572 (fun _ : Unit => ((M * M₀ : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 w314287.ne'
  have k := v050269 (fun i => f * τ i) (fun i => mul_ne_zero w085608 (t0 i)) (fun w => m * log (w (J (a w))) + log M₀) _
    (s₁ ∪ s₂ ∪ s₃ ∪ s₄) (fun w q => h₁ w fun e => q (by simp [e])) (fun w i => by
      have r := log_le_log (InfinitePlace.pos_iff.2 (mul_ne_zero w085608 (t0 i))) (ha w i)
      rw [log_mul w047994.ne' (pow_pos (InfinitePlace.pos_iff.2 (w847787 _)) _).ne', log_pow] at r
      linarith) hb
  have e : logHeight (fun i => f * τ i) = logHeight τ := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight τ w085608]
    rfl
  have sl := w911182 w314287 (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  refine ⟨a, b, t, s₁ ∪ s₂ ∪ s₃ ∪ s₄, ht, fun w q j => ⟨h₂ w (fun e => q (by simp [e])) j,
    fun i => h₃ w (fun e => q (by simp [e])) (j, i)⟩, ?_⟩
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl, Nat.cast_mul M,
    log_mul (Nat.cast_pos.2 M0).ne' w047994.ne'] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  linarith

theorem v724479 (h : τ 0 = 1) (a : Fin (q + 1)) : logHeight₁ (τ a) ≤ logHeight τ := by
  have := logHeight_comp_le ![a, 0] τ
  rwa [show τ ∘ ![a, 0] = ![τ a, 1] from funext (Fin.forall_fin_two.2 ⟨rfl, h⟩), ← logHeight₁_eq_logHeight] at this

theorem v341924 (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end

theorem v952775 {h S C C' L l l₀ r r₀ m : ℝ} (a : h ≤ m * S + r * (l₀ + (m + 1) * (l + l₀)))
    (b : S ≤ 1 / (2 * (m + 1)) * h + C * (1 + L)) (c : |C| ≤ C') (h0 : 0 ≤ h) (rr : r ≤ r₀) (w575353 : 0 ≤ r) (m0 : 0 ≤ m)
    (w763331 : 0 ≤ L) (w702372 : 0 ≤ l) (l1 : 0 ≤ l₀) : h ≤ 2 * (m * C' + r₀ * (m + 2) * (1 + l₀)) * (1 + l + L) := by
  have C0 : 0 ≤ C' := (abs_nonneg C).trans c
  have C1 : C * (1 + L) ≤ C' * (1 + l + L) :=
    mul_le_mul ((le_abs_self C).trans c) (by linarith) (by linarith) C0
  have e : m * (1 / (2 * (m + 1)) * h) ≤ h / 2 := by
    rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  have d : r * (l₀ + (m + 1) * (l + l₀)) ≤ r₀ * ((m + 2) * ((1 + l₀) * (1 + l + L))) := by
    refine mul_le_mul rr ?_ (by positivity) (w575353.trans rr)
    have : l + l₀ ≤ (1 + l₀) * (1 + l + L) := by nlinarith [mul_nonneg l1 w702372, mul_nonneg l1 w763331]
    nlinarith [mul_le_mul_of_nonneg_left this m0]
  nlinarith [mul_le_mul_of_nonneg_left b m0, mul_le_mul_of_nonneg_left C1 m0]

variable {E K F : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F] {p : ℕ}

theorem v121055 (τ : Fin p → E) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (j : K →+* E) (t : Fin p → K), τ = j ∘ t ∧
    ∀ y, y ∈ adjoin ℚ (Set.range τ) ↔ ∃ z, j z = y :=
  ⟨(adjoin ℚ (Set.range τ)).toSubfield, inferInstance, inferInstance, (adjoin ℚ (Set.range τ)).toSubfield.subtype,
    fun a => ⟨τ a, subset_adjoin ℚ _ ⟨a, rfl⟩⟩, rfl, fun y => ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨z, h⟩ => h ▸ z.2⟩⟩

theorem v929462 (w015032 : w752521) (j : K →+* E) (t : Fin p → K) (ind : AlgebraicIndependent ℚ (j ∘ t))
    (h : ∀ y, j y ∈ adjoin ℚ (Set.range (j ∘ t))) : adjoin ℚ (Set.range (v122109 t)) = ⊤ ∧
      ∃ (d : Basis (Fin p) K (Derivation ℚ K K)) (δ : Fin p → Derivation ℚ E E),
        (∀ a b, δ a ((j ∘ t) b) = if a = b then 1 else 0) ∧ ∀ a y, δ a (j y) = j (d a y) := by
  have w504903 : ∀ y, y ∈ adjoin ℚ (Set.range t) := fun y => by
    have := h y
    rw [Set.range_comp, show (j : K → E) = j.toRatAlgHom from rfl, ← adjoin_map] at this
    obtain ⟨z, k, e⟩ := this
    exact j.injective e ▸ k
  refine ⟨eq_top_iff.2 fun y _ => adjoin.mono ℚ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨a.succ, rfl⟩) (w504903 y), ?_⟩
  obtain ⟨d, du⟩ := (w015032 ℚ K).2.1 p t (AlgebraicIndependent.of_comp j.toRatAlgHom ind)
  let := j.toAlgebra
  have : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun q => (j.toRatAlgHom.commutes q).symm
  choose δ hδ using fun a => ((w015032 ℚ E).2.2 K).1 (d a)
  have ap : ∀ (g : Fin p → K) b, (∑ a, g a • d a) (t b) = g b := fun g b => by
    simp [du]
  have li : LinearIndependent K d := Fintype.linearIndependent_iff.2 fun g e b => by rw [← ap g b, e]; rfl
  have sp : ⊤ ≤ Submodule.span K (Set.range d) := fun D _ => (Submodule.mem_span_range_iff_exists_fun K).2
    ⟨fun a => D (t a), sub_eq_zero.1 (Derivation.ext fun y => ((w015032 ℚ K).1 (Set.range t) y).1
      (isAlgebraic_algebraMap (⟨y, w504903 y⟩ : adjoin ℚ (Set.range t))) _ (by
        rintro _ ⟨b, rfl⟩
        rw [Derivation.sub_apply, ap, sub_self]))⟩
  refine ⟨Basis.mk li sp, δ, fun a b => (hδ a (t b)).trans ?_, fun a y => by rw [Basis.mk_apply]; exact hδ a y⟩
  rw [du]
  split_ifs
  exacts [map_one _, map_zero _]

omit [CharZero E] [CharZero K] in
theorem v511422 (j : K →+* E) (d : Fin p → K → K) (δ : Fin p → E → E) (h : ∀ a y, δ a (j y) = j (d a y)) (u : Fin p → K) :
    j (Matrix.of fun i a => d a (u i) / u i).det = (Matrix.of fun a i => δ a (j (u i)) / j (u i)).det := by
  rw [RingHom.map_det, ← Matrix.det_transpose]
  congr 1
  ext a i
  simp [h]

omit [CharZero E] in
theorem v345744 (δ : Fin p → E → E) (u : Fin p → E) (h : (Matrix.of fun a i => δ a (u i) / u i).det ≠ 0) (i : Fin p) :
    u i ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [e])

omit [CharZero E] in
theorem v844889 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (L : E → Prop) (inv : ∀ y, L y → L y⁻¹) {f : E} {a : α → E}
    {b : β → E} {c : β → γ → E} {T G : Finset E} (hf : L f) (ha : ∀ i, L (a i)) (hb : ∀ i, L (b i)) (hc : ∀ i k, L (c i k))
    (hT : ∀ y ∈ T, L y) (hG : ∀ y ∈ G, L y) : ∃ S : Finset E, (∀ y ∈ S, L y) ∧ (∀ y ∈ S, y⁻¹ ∈ S) ∧ T ⊆ S ∧ G ⊆ S ∧ f ∈ S ∧
      (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ S) ∧ ∀ i k, c i k ∈ S := by
  classical
  have w379032 : (T ∪ G ∪ {f} ∪ Set.range a ∪ Set.range b ∪ Set.range fun q : β × γ => c q.1 q.2 : Set E).Finite :=
    ((((T.finite_toSet.union G.finite_toSet).union (Set.finite_singleton f)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)
  obtain ⟨S, e⟩ := w379032.exists_finset
  have k : ∀ y ∈ S, L y := fun y h => by
    rcases (e y).1 h with ((((h | h) | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    exacts [hT _ h, hG _ h, hf, ha i, hb i, hc _ _]
  have l : ∀ {y}, _ → y ∈ S ∪ S.image (·⁻¹) := fun h => Finset.mem_union_left _ ((e _).2 h)
  refine ⟨S ∪ S.image (·⁻¹), fun y h => ?_, fun y h => ?_, fun y h => l (.inl (.inl (.inl (.inl (.inl h))))),
    fun y h => l (.inl (.inl (.inl (.inl (.inr h))))), l (.inl (.inl (.inl (.inr rfl)))),
    fun i => l (.inl (.inl (.inr ⟨i, rfl⟩))), fun i => l (.inl (.inr ⟨i, rfl⟩)), fun i k => l (.inr ⟨(i, k), rfl⟩)⟩
  all_goals obtain h | h := Finset.mem_union.1 h
  · exact k y h
  · obtain ⟨z, h', rfl⟩ := Finset.mem_image.1 h
    exact inv z (k z h')
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨z, h', rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_union_left _ (by rwa [inv_inv])

variable {B : Subalgebra ℚ E} {ev : E → F} {φ : B →+* F}

theorem nz (h : ∀ u : B, ev u = φ u) {y : E} (a : y ∈ B) (b : y⁻¹ ∈ B) (w253539 : y ≠ 0) : ev y ≠ 0 :=
  (h ⟨y, a⟩).trans_ne (left_ne_zero_of_mul_eq_one (b := φ ⟨y⁻¹, b⟩) (by
    rw [← map_mul, ← map_one φ]
    exact congrArg φ (Subtype.ext (mul_inv_cancel₀ w253539))))

omit [CharZero K] in
theorem w646030 (h : ∀ u : B, ev u = φ u) (j : K →+* E) : ∃ (A : Subring K) (χ : A →+* F), (∀ y, j y ∈ B → y ∈ A) ∧
    (∀ q : ℚ, (q : K) ∈ A) ∧ ∀ y : A, χ y = ev (j y) :=
  ⟨B.toSubring.comap j, φ.comp (j.restrict _ B fun _ k => k), fun _ k => k, fun q => by
    show j q ∈ B
    rw [map_ratCast]
    exact B.algebraMap_mem q, fun y => (h ⟨j y, y.2⟩).symm⟩

end w675311.D.w968977
