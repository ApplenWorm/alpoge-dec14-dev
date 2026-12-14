import P.M18030
import P.M45783
import P.M15912

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma w654877.mono {k : w870640} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : w654877 k P t) (i : ∀ O, Q O → P O)
    (le : t ≤ t') : w654877 k Q t' := fun S hS =>
  (h S fun v w573381 => (hS v w573381).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
lemma w711638 (h0 : v019152) {κ : Type} [Fintype κ] {k k' : w870640} [NumberField k] [NumberField k'] {y : κ → k} {y' : κ → k'}
    (e : ∀ i, (y' i : ℂ) = y i) : ht y' = ht y := by
  have one : ∀ (k : w870640) [NumberField k] (x : k), w958879 ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun k _ x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
      fun i => by fin_cases i <;> simp, by
        rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1
  simp only [ht, Finset.sum_div, ← one, e]
lemma w552000 {κ : Type} [Fintype κ] {k : w870640} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
lemma w860070 {M : ℕ} (h : 0 < M) : IsAlgebraic ℚ (w642562.w882505 M) := by
  have := (w810138.w557246.w922891 (n := 8 * M ^ 2) (by positivity)).isIntegral (by positivity)
  push_cast at this
  exact this.tower_top.isAlgebraic

lemma w510723 (A : w810138.w557246.v298013) (wt : w930260) {κ κ' : Type} [Fintype κ] [Fintype κ'] (K k k' : w870640) [NumberField k] [NumberField k']
    {ξ : κ → ℂ} {η : κ' → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ)) {n N : ℕ} (w314287 : 0 < N)
    (w402393 : ∀ (O : ValuationSubring ℂ) σ, O.valuation (N : ℂ) = 1 → w521768 O σ → ∀ a ∈ K, σ a = a)
    (w916867 : ∀ a, IsAlgebraic ℚ (η a)) (w501970 : (w773707 k η).ncard ≤ n) {σ₀ : ℂ ≃+* ℂ} (s0 : ∀ a ∈ K, σ₀ a = a) (w219224 : k ≤ k')
    (w685637 : ∀ a, σ₀ (ξ a) ∈ k') {t : ℝ} (t0 : 0 ≤ t)
    (H : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = σ₀ (ξ a)) → ∀ (k₃ : w870640) [NumberField k₃], k ≤ k₃ →
      (∀ a, η a ∈ k₃) → (∀ a, σ (η a) ∈ k₃) → w654877 k₃ (w337852 η fun a => σ (η a)) t) :
    w654877 k' (w337852 ξ fun a => σ₀ (ξ a)) (Real.log N + n ^ 3 * t) := by
  classical
  have w496529 : K ≤ k := hk ▸ le_sup_left
  have mk : ∀ a, ξ a ∈ k := fun a => hk ▸ w471619 K ξ a
  have fx : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = ξ a) → ∀ a ∈ k, σ a = a := fun σ a b => hk ▸ w374701 a b
  have := w842983 k w916867
  have w169308 := (w295469 k _ (w471619 k η)).1
  refine ((wt k').1 _ (Finset.insertNone w169308.toFinset) (fun o O => o.elim (O.valuation (N : ℂ) < 1) fun w009972 =>
    w337852 η (fun a => σ₀ (w009972 a)) O) (fun o => o.elim (Real.log N) fun _ => (n * n : ℕ) * t) _ ?_ ?_).mono (fun _ x => x) ?_
  · rintro (_ | w009972) h₀
    · exact (wt k').2.1 N w314287
    obtain ⟨ρ, hρ, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.some_mem_insertNone.1 h₀)
    have s1 : ∀ a ∈ K, (ρ.trans σ₀) a = a := fun a ha => by rw [RingEquiv.trans_apply, hρ a (w496529 ha), s0 a ha]
    have w344788 : ∀ a, IsAlgebraic ℚ (σ₀ (ρ (η a))) := fun a => w810138.w557246.w068119 (ρ.trans σ₀ : ℂ →+* ℂ) (w916867 a)
    have := w842983 k' w916867
    have sub : w773707 k' η ⊆ w773707 k η := fun _ ⟨τ, x, e⟩ => ⟨τ, fun a ha => x a (w219224 ha), e⟩
    have d2 := w518627 A k' w916867 ((Set.ncard_le_ncard sub w169308).trans w501970)
    have w066881 := w471619 k' η
    have w079641 : k' ≤ k' ⊔ IntermediateField.adjoin ℚ (Set.range η) := le_sup_left
    generalize k' ⊔ IntermediateField.adjoin ℚ (Set.range η) = k₂ at this d2 w066881 w079641
    have := w842983 k₂ w344788
    have d3 := w518627 A k₂ w344788 (c := n) (by
      refine (Set.ncard_le_ncard (t := (fun x a => σ₀ (x a)) '' w773707 k η) ?_ (w169308.image _)).trans
        ((Set.ncard_image_le w169308).trans w501970)
      rintro _ ⟨τ, x, rfl⟩
      refine ⟨_, ⟨((ρ.trans σ₀).trans τ).trans σ₀.symm, fx _ (fun a ha => ?_) fun a => ?_, rfl⟩, by ext a; simp⟩
      · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, s1 a ha, x a (w079641 (w219224 (w496529 ha))), RingEquiv.symm_apply_eq, s0 a ha]
      · simp only [RingEquiv.trans_apply]
        rw [hρ _ (mk a), x _ (w079641 (w685637 a)), RingEquiv.symm_apply_apply])
    exact ((wt k').2.2.2 _ _ _ (n * n) (w079641.trans le_sup_left)).2 (d3.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ d2))
      (H (ρ.trans σ₀) s1 (fun a => by rw [RingEquiv.trans_apply, hρ _ (mk a)]) _ (w219224.trans (w079641.trans le_sup_left))
        (fun a => le_sup_left (a := k₂) (w066881 a)) (w471619 k₂ fun a => σ₀ (ρ (η a))))
  · rintro O - ⟨σ, s1, s2⟩
    rcases ((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq with x | x
    · exact ⟨none, Finset.none_mem_insertNone, x⟩
    refine ⟨some _, Finset.some_mem_insertNone.2 ((Set.Finite.mem_toFinset _).2 ⟨σ.trans σ₀.symm,
      fx _ (fun a ha => ?_) fun a => ?_, rfl⟩), σ, s1, funext fun a => by simp⟩
    · rw [RingEquiv.trans_apply, w402393 O σ x s1 a ha, RingEquiv.symm_apply_eq, s0 a ha]
    · rw [RingEquiv.trans_apply, ← congrFun s2 a, RingEquiv.symm_apply_apply]
  · rw [Finset.sum_insertNone]
    simp only [Option.elim, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ w169308]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 w501970) (by positivity)).trans_eq ?_)
    push_cast; ring
lemma v952775 {h L s σ δ n B C w722121 w930378 w900349 W : ℝ} {c : ℕ} (h0 : 0 ≤ h) (w763331 : 0 ≤ L) (n0 : 0 ≤ n) (w858269 : 0 < B) (w930011 : 1 ≤ δ) (w332120 : 0 ≤ w900349)
    (w492572 : 0 ≤ W) (w150579 : s ≤ δ) (hσ : σ ≤ (1 + 4 * |C|) / B) (hB : 2 * |w722121| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B)
    (e1 : L ≤ w930378 * δ ^ 2 + (s * w900349 + n ^ 3 * (h * σ + s * (W * δ ^ (2 * c)))))
    (w694113 : h ≤ w722121 * (L + n * (h / B + W * δ ^ (2 * c)) + δ)) :
    n * δ + h + 2 ≤ (n + 2 * |w722121| * (|w930378| + w900349 + (n ^ 3 + n) * W + 1) + 2) * δ ^ (2 * c + 2) := by
  have δ0 : 0 ≤ δ := by linarith
  have w749787 : δ ^ 2 ≤ δ ^ (2 * c + 2) := pow_le_pow_right₀ w930011 (by omega)
  have ZY : δ * (W * δ ^ (2 * c)) ≤ W * δ ^ (2 * c + 2) := by
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w930011 (by omega)) w492572
  have w279962 : 0 ≤ W * δ ^ (2 * c) := by positivity
  generalize W * δ ^ (2 * c) = Y at *
  generalize δ ^ (2 * c + 2) = Z at *
  have w970999 : δ ≤ Z := by nlinarith
  have w033666 : L + n * (h / B + Y) + δ ≤ (n ^ 3 * (1 + 4 * |C|) + n) * (h / B) + (|w930378| + w900349 + (n ^ 3 + n) * W + 1) * Z := by
    have a1 : w930378 * δ ^ 2 ≤ |w930378| * Z := mul_le_mul (le_abs_self _) w749787 (by positivity) (abs_nonneg _)
    have a2 : s * w900349 ≤ Z * w900349 := mul_le_mul_of_nonneg_right (w150579.trans w970999) w332120
    have a3 := mul_le_mul_of_nonneg_left hσ (show (0 : ℝ) ≤ n ^ 3 * h by positivity)
    have w560602 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right w150579 w279962).trans ZY) (show (0 : ℝ) ≤ n ^ 3 by positivity)
    have w531508 := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left w279962 w930011).trans ZY) n0
    have w142267 : n ^ 3 * h * ((1 + 4 * |C|) / B) = n ^ 3 * (1 + 4 * |C|) * (h / B) := by ring
    linarith
  have a1 := w694113.trans (mul_le_mul (le_abs_self w722121) w033666 (by positivity) (abs_nonneg _))
  have a2 := mul_le_mul_of_nonneg_right hB (div_nonneg h0 w858269.le)
  rw [mul_div_cancel₀ _ w858269.ne'] at a2
  have a3 := mul_le_mul_of_nonneg_left w970999 n0
  linarith

lemma w643279 : w886607 (⊥ : Sub r) := fun S x => by rw [(Submodule.mem_bot ℚ).1 x]; exact isSymm_zero
lemma w845540 (l : w326116) {M N : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) {p T : w300491 (g + r)} (pm : p ∈ w982834 g r)
    (w534253 : T ∈ w228282.v460018 (v482476 g 𝔲) p) (s : w117227 (v482476 g 𝔲 ⊔ w902915 ⊥ T) N) : D.w632472 (D.v657442 p) N := by
  obtain ⟨a1, a2⟩ := w519241 l w643279 w534253.1
  have le : v482476 g ⊥ ≤ v482476 g 𝔲 := by
    unfold v482476
    refine LieSubalgebra.lieSpan_mono ?_
    rintro _ ⟨S, x, e⟩
    exact ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, w780697, -⟩ := w765613 l D.symm (a1.w831843 l) ((w791279 l w643279 w534253.1).trans (w208748 (sup_le_sup_left le _) T))
  refine ⟨_, T, a1.up le_sup_right u1.2.1, s, ?_⟩
  rw [v974137.v657442, ← w408916 l D.symm pm w534253]
  exact congrArg _ (Set.Subset.antisymm (w208748 (sup_le ((le_sup_left.trans a2).trans le_sup_right) le_sup_left) T) w780697)
lemma w361913 {M c : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) {V : Set (w300491 (g + r))} {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {X C : ℝ}
    (w468464 : 2 ≤ X) (w695730 : ∀ s ∈ w982834 g r, ∀ (k N : ℕ) (S : Finset (w300491 (g + r))), 1 ≤ N →
      (∀ p ∈ S, p ∈ V ∧ F.dim (w982834 g r) D.w357546 (D.v657442 p) = k ∧ ∃ 𝔥, w228282.w668408 𝔥 (w228578 s p) ∧ w117227 𝔥 N ∧
        ∀ T ∈ w982834 g r, w228282.w668408 𝔥 (w228578 s T) → T ∈ D.v657442 p) → (∀ p ∈ S, ∀ q ∈ S, w478944 (D.θ p) (D.θ q) → p = q) →
      C * (N : ℝ) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < S.card → ∃ p ∈ S, D.v383889 V p) (S : Finset (Fin D.n × Fin D.n → ℂ))
    (hS : ∀ a ∈ S, ∃ T', T' ∈ V ∧ D.w293545 (D.v657442 T') = D.w293545 (D.v657442 T) ∧ ¬ D.v383889 V T' ∧ w022064 (D.θ T') = a ∧ w775760 𝔲 ((X ^ 2) ^ c) T T') :
    (S.card : ℝ) ≤ |C| * X := by
  classical
  choose! f w085608 f1 w816711 f2 w207706 using hS
  have inj : Set.InjOn f S := fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha']
  have one : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have := _root_.mt (w695730 T hT (D.w293545 (D.v657442 T)) ⌊(X ^ 2) ^ c⌋₊ (S.image f) (Nat.le_floor (by exact_mod_cast one_le_pow₀ one))
    ?_ ?_) ?_
  · rw [Finset.card_image_of_injOn inj, not_lt] at this
    refine this.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans
      (pow_le_pow_right₀ one (Nat.le_succ c))) (by positivity)).trans_eq ?_
    rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  · refine Finset.forall_mem_image.2 fun a ha => ?_
    obtain ⟨𝔮, N', w087246, w105579, w358612, w862949⟩ := w207706 a ha
    exact ⟨w085608 a ha, f1 a ha, 𝔮, w105579, w622667 w358612 (Nat.le_floor w087246), fun T'' h1 h2 => w884074 _ (w862949 T (w529582 _ hT) T'' h1 h2)⟩
  · refine Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2 fun a' ha' e => ?_
    rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', w175206 e]]
  · rintro ⟨_, h, jp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact w816711 a ha jp
lemma w242273 (A : w810138.w557246.v298013) (E : Subfield ℂ) [FiniteDimensional ℚ E] (K : w870640) [NumberField K] (w347235 : ∀ ⦃a⦄, a ∈ E → a ∈ K)
    {κ : Type} [Fintype κ] {x : κ → ℂ} {d : ℕ} (dl : F.w047238 E d x) {ξ : κ × κ → ℂ} (hξ : ξ = w022064 x) : 1 ≤ d ∧
      ∃ (k : w870640) (_ : NumberField k), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
        Module.finrank ℚ k ≤ d * Module.finrank ℚ K := by
  obtain ⟨L, fL, w444354, hL⟩ := dl
  have w925362 : ∀ i, ξ i ∈ L := fun i => hξ ▸ hL _ _
  have w471388 : ∀ i, IsAlgebraic ℚ (ξ i) := fun i =>
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, w925362 i⟩ : L)).algHom L.val).restrictScalars ℚ
  refine ⟨(Module.finrank_pos (R := E) (M := L)).trans_le w444354, _, w842983 K w471388, rfl, w518627 A K w471388 ?_⟩
  have s : w773707 K ξ ⊆ (fun (φ : L →ₐ[E] ℂ) i => φ ⟨ξ i, w925362 i⟩) '' Set.univ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap L ℂ), fun a => hσ _ (w347235 a.2)⟩, trivial, rfl⟩
  refine (Set.ncard_le_ncard s).trans ((Set.ncard_image_le).trans ?_)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, AlgHom.card]

theorem v578396 (G : w486896) (l : w326116) (b : w920562) (w889270 : w179945) (w331016 : w584686) (wt : w930260) (h0 : v019152) (hb : w248964) (w570589 : w217989) (lc : w110939) :
    w228282.w506229 v783589 := by
  classical
  intro g
  refine w143928.mono (w143928.v873474 (b.w043067 g) (w143928.v873474 (b.w817102 g) (w143928.v873474 (w331016 g) (w143928.v873474 (w889270 g)
    (w143928.v873474 (hb g) (w143928.v873474 (w570589 g) (lc g))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, al, w935624, w695730, hb, w570589, lc⟩ r 𝔲 D E V w864189 w111714 hV -
  have A := w810138.w557246.w329596 G.f.w464591
  have hu : w886607 𝔲 := D.symm
  have w645496 := (G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al r 𝔲 D).1).2.2
  let E₀ : w870640 := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
  have w652317 : NumberField E := ⟨⟩
  have : NumberField E₀ := w652317
  have := w842983 E₀ (η := fun _ : Unit => w642562.w882505 M) fun _ => w860070 M0
  obtain ⟨K, _, w347235, w959505⟩ : ∃ (K : w870640) (_ : NumberField K), E₀ ≤ K ∧ w642562.w882505 M ∈ K := ⟨_, this, le_sup_left, w471619 E₀ _ ()⟩
  have hV' : F.v556251 (w982834 g r) D.w357546 V := w467120 (Set.subset_univ _) hV
  obtain ⟨n, hn⟩ := w141235 G l b hg D
  obtain ⟨c, w570589⟩ := w570589 r
  obtain ⟨w809109, lc⟩ := lc r
  obtain ⟨C, w695730⟩ := w695730 r 𝔲 D g r V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨w722121, hb⟩ := hb r 𝔲 D K V (w467120 w347235 hV)
  obtain ⟨w930378, w566004⟩ := v930162.w739387 G.f.w464591 K
  obtain ⟨N, w314287, w402393⟩ := v930162.w402393 K
  obtain ⟨w144888, w645297⟩ := w228110 (g := g) l 𝔲
  obtain ⟨B, w643057, hB⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |w722121| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B :=
    ⟨2 + 2 * |w722121| * (n ^ 3 * (1 + 4 * |C|) + n), le_add_of_nonneg_right (by positivity), by linarith⟩
  have A2 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨w962288, w609173⟩ := w570589 _ (A2 0).2
  obtain ⟨H, w725390, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ H = 2 * |w722121| * (|w930378| + Real.log N + (n ^ 3 + n) * ((2 * B) ^ 2) ^ c + 1) :=
    ⟨_, by have := Real.log_natCast_nonneg N; positivity, rfl⟩
  refine ⟨⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ w809109⌉₊ + (w962288 + w144888), (2 * c + 2) * w809109, fun d p hp dl w887069 => ?_⟩
  refine or_iff_not_imp_right.2 fun w266061 => ?_
  have pm : p ∈ w982834 g r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, w534253, nm, hn⟩ := hn p pm
  have hT := w534253.1
  have w485854 : w478944 (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (w884074 _ w534253)
  obtain ⟨-, w908345⟩ := (w645496 (RingEquiv.refl ℂ) rfl).2 p T ⟨pm, hT, w485854⟩
  obtain ⟨w591753, w289926⟩ := (w908345 E fun _ _ => rfl).2 V hV
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = w022064 (D.θ T) := ⟨_, rfl⟩
  obtain ⟨d1, k, _, hk, w614456⟩ := w242273 A E K w347235 dl (hξ.trans (w175206 w485854))
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ w471619 K ξ i
  subst hξ
  have w496529 : K ≤ k := hk ▸ le_sup_left
  obtain ⟨w916867, w501970⟩ := hn k (w496529 w959505) mk
  let ξ := w022064 (D.θ T)
  let η := w022064 (w228282.co M T)
  obtain ⟨k₁, _, w980861, w330046, w097384⟩ : ∃ (k₁ : w870640) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ n * Module.finrank ℚ k := ⟨_, w842983 k w916867, le_sup_left, w471619 k η, w518627 A k w916867 w501970⟩
  obtain ⟨y, w715738⟩ : ∃ y, w703009 M T k₁ y := ⟨fun i => ⟨η i, w330046 i⟩, hT, w980861 (w496529 w959505), fun _ => rfl⟩
  have w006847 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => h _ (w347235 w111714)
  have w260716 : ∀ (σ : ℂ ≃+* ℂ) T', (∀ a ∈ K, σ a = a) → F.v089376 (w982834 g r) (w228282.co M) σ T T' → ¬ w903345 𝔲 w962288 T' := by
    rintro σ T' hσ w391106 ⟨𝔫, n1, w570428, w074350, w809400⟩
    obtain ⟨s1, s2, w624511⟩ := w765613 l hu n1 w570428
    refine w266061 ⟨σ, T', _, fun a ha => hσ a (w347235 ha), ⟨pm, w391106.2.1, w958780 (fun z => D.v164908 pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, w624511 w074350, w622667 (w645297 𝔫 w962288 n1.2.1 w809400) (Nat.le_add_left _ _)⟩
    rw [w606481 (w481614 D w391106), w175206 w485854]; ext i; simp [w022064]
  obtain ⟨w859823, w430513⟩ := w295469 K k mk
  let δ := Module.finrank ℚ k
  have w930011 : 1 ≤ δ := Module.finrank_pos
  let 𝒮 := (w859823.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (w859823.diff (t := {ξ}))]; exact (Set.ncard_le_ncard Set.diff_subset w859823).trans w430513
  let I := Nat.log 2 δ + 1
  have w774279 : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have w932084 : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := w506348 𝒮 (fun i w005195 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ F.v089376 (w982834 g r) (w228282.co M) σ T T') ∧
      w022064 (D.θ T') = w005195 ∧ w775760 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |C| B I (by linarith) (abs_nonneg C) (fun i S _ hS => w361913 D hT (A2 i).1 w695730 S fun a ha => by
    obtain ⟨T', ⟨σ, hσ, w391106⟩, e, nb⟩ := hS a ha
    obtain ⟨e', w908345⟩ := (w645496 σ (w006847 σ hσ)).2 T _ (w481614 D w391106)
    obtain ⟨v, j⟩ := (w908345 E fun a ha => hσ a (w347235 ha)).2 V hV
    exact ⟨T', v.1 (w591753.1 hp), e', fun x => w887069 (w289926 (j x)), e, nb⟩)
    ((Nat.cast_le.2 cS).trans (w774279.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have w918091 := w552000 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have w279962 : 0 ≤ Y := by rw [hY]; positivity
  have w557246 : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(A2 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  have e1 := w566004 _ ξ k 𝒮 (fun t => Real.log N + n ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk (Set.Finite.coe_toFinset _)
    fun w005195 h' k' _ w219224 w685637 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨w630743, w367541⟩ := hj fun a => σ₀ (ξ a)
      refine w510723 A wt K k k' hk w314287 w402393 w916867 w501970 s0 w219224 w685637 (by positivity) fun σ s1 s2 k₃ _ w166225 w066881 w894543 => ?_
      generalize j _ = i at w630743 w367541 ⊢
      obtain ⟨T', -, -, w391106⟩ := b.w094850 g r M M0 hg.w670872 _ (w006847 _ s1) T hT
      have e' : w022064 (D.θ T') = fun a => σ₀ (ξ a) := (w606481 (w481614 D w391106)).trans (funext s2)
      have e'' : w022064 (w228282.co M T') = fun a => σ (η a) := w606481 w391106
      have p1 : w703009 M T k₃ fun a => ⟨η a, w066881 a⟩ := ⟨hT, w166225 (w496529 w959505), fun _ => rfl⟩
      have p2 : w703009 M T' k₃ fun a => ⟨_, w894543 a⟩ := ⟨w391106.2.1, w166225 (w496529 w959505), fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, w066881 a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (w711638 h0 fun i => (w715738.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, w066881 a⟩) = ht y)]; exact add_le_add le_rfl (w557246 i w630743)
      rw [← e'']
      rcases w367541 with rfl | w770535
      · exact ((w609173 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (w260716 _ _ s1 w391106)).mono (fun O x => ⟨x, trivial,
          .inl fun o => ne (e'.symm.trans (w175206 ((D.sep T hT T' w391106.2.1).2 o)))⟩) le
      · obtain ⟨_, w344810⟩ := w570589 _ (A2 i).2
        exact ((w344810 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => w770535 ⟨T', ⟨_, s1, w391106⟩, e', x⟩).mono
          (fun O x => ⟨x, trivial⟩) le
  have w858269 : 0 < B := by linarith
  have e2 : w654877 k (v261831 M 𝔲 T) (n * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ n w980861).2 w097384
    (((w609173 𝔲 T T k₁ y y hu w715738 w715738).2.resolve_right (w260716 (RingEquiv.refl ℂ) T (fun _ _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, trivial, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left w918091 w858269 (by rw [pow_zero, mul_one]; nlinarith)) (w557246 0 (Nat.zero_le _))))
  have w694113 := hb T (w591753.1 hp) k k₁ y _ w496529 (w496529 w959505) mk w715738 nm (fun Φ a1 a2 a3 w560602 => by
    by_contra! x
    have := w935624 r 𝔲 D V Φ hV' a1 a3 w560602 (by rwa [a2])
    exact w887069 (w289926 (by rwa [a2] at this))) e2
  have w797567 : 0 ≤ w909225 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY] at e1 w694113
  have w574061 := v952775 w918091 w797567 (Nat.cast_nonneg n) w858269 (Nat.one_le_cast.2 w930011) (Real.log_natCast_nonneg N) (by positivity)
    (Nat.cast_le.2 cS) sj hB e1 w694113
  rw [← hH] at w574061
  obtain ⟨N', s1, s2⟩ := lc T k₁ y w715738
  refine w845540 l D pm w534253 (w622667 (w645297 _ _ (w519241 l w643279 hT).1.2.1 s1) ?_)
  · have x : (N' : ℝ) ≤ ((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ w809109 * d ^ ((2 * c + 2) * w809109) := by
      rw [pow_mul (d : ℝ), ← mul_pow, mul_assoc, ← mul_pow]
      have w617143 : (Module.finrank ℚ k₁ : ℝ) ≤ n * δ := by exact_mod_cast w097384
      have w020316 : (δ : ℝ) ≤ Module.finrank ℚ K * d := by exact_mod_cast mul_comm d _ ▸ w614456
      exact s2.trans (pow_le_pow_left₀ (by positivity) ((le_trans (by linarith) w574061).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) w020316 _) (by positivity))) _)
    have x' : N' ≤ ⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ w809109⌉₊ * d ^ ((2 * c + 2) * w809109) := by
      exact_mod_cast x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [add_mul]
    exact add_le_add x' ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos d1 _)))
end w228282.w642562
