import P.M95907

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.w749787
open MvPolynomial IntermediateField w970999
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : w593071 k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

omit [IsAlgClosed k] in
theorem w310474 {A A' : Type} [CommRing A] [CommRing A'] [IsDomain A] [IsDomain A'] [Algebra k A] [Algebra k A']
    (φ : A →ₐ[k] A') (hφ : Function.Surjective φ) {g : A} (hg : g ≠ 0) (h0 : φ g = 0) :
    Algebra.trdeg k A' + 1 ≤ Algebra.trdeg k A := by
  obtain ⟨ι, x', hx'⟩ := exists_isTranscendenceBasis' k A'
  choose x hx using fun i => hφ (x' i)
  have e : φ ∘ x = x' := funext hx
  have hi : AlgebraicIndependent k x := AlgebraicIndependent.of_comp φ (e ▸ hx'.1)
  have ht : Transcendental (Algebra.adjoin k (Set.range x)) g := fun ha => by
    obtain ⟨⟨r, hr⟩, h1, c, h2⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨P, rfl⟩ := hr
    have h3 : φ (aeval x P) = φ (g * c) := congrArg φ h2
    rw [map_mul, h0, zero_mul, comp_aeval_apply, show (fun i => φ (x i)) = x' from e] at h3
    have := hx'.1.eq_zero_of_aeval_eq_zero P h3
    subst this
    exact h1 (Subtype.ext (map_zero _))
  have := (AlgebraicIndependent.option_iff.2 ⟨hi, ht⟩).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hx'.cardinalMk_eq_trdeg] at this

theorem w528075 (h : S.w662836 x) : v159054 k (Set.range (S.v987712 x)) = v159054 k (Set.range x) := by
  have hle : S.w397363 (S.v987712 x) ≤ S.w397363 x := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (w029557 x 1 i))
  have h1 : Algebra.IsAlgebraic (S.w397363 (S.v987712 x)) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin (S.w397363 (S.v987712 x)) (Set.range x) from extendScalars_adjoin hle]
    refine isAlgebraic_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (S.w397363 (S.v987712 x)).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (S.w757424 h i).isAlgebraic).isIntegral
  exact w543573 k (S.w397363 (S.v987712 x)) (extendScalars hle)

theorem w658002 (S : w593071 k) : ∃ dim : Ideal S.R → ℕ, ∀ D : Ideal S.R, D.IsPrime → S.I ≤ D →
    dim D ≤ S.n + S.M ∧ dim (S.push D) = dim D ∧ (S.v445937 D ↔ dim D + 1 = S.n) ∧
      ∀ D' : Ideal S.R, D'.IsPrime → D < D' → dim D' < dim D := by
  have hb : ∀ D : Ideal S.R, Algebra.trdeg k (S.R ⧸ D) ≤ (S.n + S.M : ℕ) := fun D => by
    refine (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective).trans ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  choose dim hd using fun D => Cardinal.lt_aleph0.1 ((hb D).trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨dim, fun D h1 h2 => ⟨by have := hb D; rw [hd] at this; exact_mod_cast this, ?_, ?_, fun D' h3 h4 => ?_⟩⟩
  · obtain ⟨K, _, _, _, z, rfl⟩ := v950857 h1
    have := w528075 (S := S) (x := z) h2
    rw [← (w106149 _).2, ← (w106149 _).1, ← (w106149 _).2, ← (w106149 _).1, S.w623717, hd, hd] at this
    exact_mod_cast this
  · rw [w593071.v445937, hd]
    exact ⟨fun h => by exact_mod_cast h.2.2, fun h => ⟨h1, h2, by exact_mod_cast h⟩⟩
  · obtain ⟨g, a1, a2⟩ := SetLike.exists_of_lt h4
    have := w310474 (Ideal.Quotient.factorₐ k h4.le) (Ideal.Quotient.factor_surjective h4.le)
      (g := Ideal.Quotient.mk D g) (fun h => a2 (Ideal.Quotient.eq_zero_iff_mem.1 h))
      (Ideal.Quotient.eq_zero_iff_mem.2 a1)
    rw [hd, hd] at this
    exact_mod_cast this
theorem w976355 (hS : S.w733139) {π : ℕ} (hπ : 0 < π) : ∃ c : w119941 S.R, c.I = S.I ∧
    (∀ j D, c.Φ^[j] D = S.push^[j * π] D) ∧ ∀ a D, c.ε a D = S.v807956 (a * π) D := by
  obtain ⟨G, -, hG⟩ := S.w316991 π hπ
  obtain ⟨dim, hd⟩ := w658002 S
  have e : Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom = S.push^[π] := funext fun D => (hG D).symm
  have e' : ∀ j D, (Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom)^[j] D = S.push^[j * π] D := fun j D => by
    rw [e, ← Function.iterate_mul, mul_comm]
  have hd' : ∀ (l : ℕ) (D : Ideal S.R), D.IsPrime → S.I ≤ D → dim (S.push^[l] D) = dim D := fun l D h1 h2 => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', (hd _ (w838544 h1 h2 l).1 (w838544 h1 h2 l).2.1).2.1, ih]
  refine ⟨⟨(bind₁ G : S.R →ₐ[k] S.R).toRingHom, S.I, fun a D => S.v807956 (a * π) D, dim, S.d ^ (π * S.n), S.n + S.M,
    ?_, fun D h1 h2 => ?_, fun a b D h1 h2 => ?_, fun a D h1 h2 => (w346462 hS _ h1 h2).2.1, fun a D h1 h2 => ?_,
    fun a D D' h1 h2 h3 h4 => S.w028530 hS h1 h2 h3 h4 (w346462 hS _ h1 h3).1 (w346462 hS _ h2 (h3.trans h4)).1,
    fun a D h1 h2 => ?_, fun D h1 h2 => (hd D h1 h2).1, fun D h1 h2 => ?_,
    fun D D' h1 h2 h3 h4 => (hd D h1 h3).2.2.2 D' h2 h4⟩, rfl, e', fun _ _ => rfl⟩
  · rw [e, w443326]
  · rw [zero_mul]; exact (w835282 hS h1 h2 0 0).2
  · rw [e', add_mul]; exact (w835282 hS h1 h2 _ _).1
  · rw [← pow_mul, mul_comm (π * S.n), ← mul_assoc]; exact (w346462 hS _ h1 h2).2.2.1
  · obtain ⟨ρ, a1, a2⟩ := S.w406097 hS h1 h2 (w346462 hS (a * π) h1 h2).1
    exact ⟨ρ, a1, fun D' w747348 w583709 w462446 => (w346462 hS _ w747348 (h2.trans w583709)).2.2.2 _ (a2 D' w747348 w583709 w462446)⟩
  · rw [e]; exact hd' π D h1 h2
theorem w507529 (h : S.v445937 D) (h' : S.v445937 D') (hle : D ≤ D') : D = D' := by
  obtain ⟨dim, hd⟩ := w658002 S
  by_contra w713276
  have a := (hd D h.1 h.2.1).2.2
  have a1 := a.1.1 h
  have a2 := (hd D' h'.1 h'.2.1).2.2.1.1 h'
  have := a.2 D' h'.1 (lt_of_le_of_ne hle w713276)
  omega
theorem w780089 (hS : S.w733139) {r : ℕ} (h0 : 0 < r) (hr : r ≤ S.d ^ S.n) : (r : k) ≠ 0 := fun h => by
  have hd := (ringChar.spec k r).1 h
  have hp : (ringChar k).Prime := CharP.char_prime_of_ne_zero k (fun e => by rw [e] at hd; omega)
  obtain ⟨L, _, _, w, hw, -⟩ := S.w211147
  have h1 := hS _ hp ((ringChar.spec k _).2 dvd_rfl) L w hw
  have hle : adjoin k (Set.range fun i => w (.inl i)) ≤ S.w397363 w :=
    adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  have h2 : FiniteDimensional (adjoin k (Set.range fun i => w (.inl i))) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin _ (Set.range w) from extendScalars_adjoin hle]
    refine finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (adjoin k (Set.range fun i => w (.inl i))).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (w282439 (w474246 hw) i).isAlgebraic).isIntegral
  rw [relfinrank_eq_finrank_of_le hle] at h1
  have h3 := Nat.le_mul_of_pos_left (S.d ^ S.n) 
    (Module.finrank_pos (R := adjoin k (Set.range fun i => w (.inl i))) (M := extendScalars hle))
  have := Nat.le_of_dvd h0 hd
  omega
theorem w942442 [IsAlgClosed Ω] (hS : S.w733139) (hV : Over k V) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ a, a ≠ 0 → V.valuation (τ a - a) < V.valuation a) (h : S.v893965 x) (l : ℕ)
    (hl : τ ∘ S.v987712^[l] x = S.v987712^[l] x) : τ ∘ x = x := by
  induction l generalizing x with
  | zero => exact hl
  | succ l ih =>
    have hg := (S.w906702 (w474246 h)).2 h
    have h1 := ih hg hl
    have hf := S.w467770 1 (S.v987712 x)
    have hc := S.w986397 hS 1 hg
    rw [one_mul, Set.ncard_eq_toFinset_card _ hf] at hc
    have hp : ∀ n : ℕ, ⇑(τ ^ n) ∘ S.v987712 x = S.v987712 x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; exact (congrArg (⇑(τ ^ n) ∘ ·) h1).trans ih
    obtain ⟨a, ha, b, hb, w713276, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.d ^ S.n + 1))
      (t := hf.toFinset) (by rw [hc, Finset.card_range]; omega) (f := fun n => ⇑(τ ^ n) ∘ x) fun n _ => by
        rw [Set.Finite.coe_toFinset]
        exact ⟨w164572 (w474246 h) _, (w876310 _ x 1).trans (hp n)⟩
    wlog hab : a < b generalizing a b
    · exact this b hb a ha w713276.symm e.symm (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [Finset.mem_range] at hb
    funext i
    refine w225026 hV τ hτ (w780089 hS (Nat.succ_pos r) (by omega)) ((τ ^ a).injective ?_)
    have := congrFun e i
    rw [add_assoc, pow_add] at this
    exact this.symm
theorem w967661 (h : S.v445937 D) : ∃ g ∈ D, g ∉ S.I := by
  refine SetLike.exists_of_lt (lt_of_le_of_ne h.2.1 fun e => ?_)
  obtain ⟨L, _, _, w, hw, -⟩ := S.w211147
  have h1 := h.2.2
  rw [← e, ← hw, (w106149 w).1, (w106149 w).2, (S.w023851 (w474246 hw)).1 hw] at h1
  have : S.n + 1 = S.n := by exact_mod_cast h1
  omega
theorem v207764 {A : Set (Ideal S.R)} (hA : A.Finite) (h : ∀ D ∈ A, S.v445937 D) : ∃ g ∉ S.I, ∀ D ∈ A, g ∈ D := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, fun _ h => h.elim⟩
  | @insert D A _ _ ih =>
    obtain ⟨g, h1, h2⟩ := ih fun D hD => h D (Or.inr hD)
    obtain ⟨g', h3, h4⟩ := w967661 (h D (Or.inl rfl))
    refine ⟨g * g', fun h => (S.prime.mem_or_mem h).elim h1 h4, ?_⟩
    rintro D' (rfl | hD')
    · exact D'.mul_mem_left _ h3
    · exact D'.mul_mem_right _ (h2 D' hD')
theorem w685653 (h : S.v445937 D) (l : ℕ) :
    {D' | S.v445937 D' ∧ S.push^[l] D' = D}.Finite ∧ {D' | S.v445937 D' ∧ S.push^[l] D' = D}.Nonempty := by
  constructor
  · have hm : ∀ (l : ℕ) (g : S.R) (D : Ideal S.R), g ∈ S.push^[l] D ↔ (bind₁ S.F)^[l] g ∈ D := fun l => by
      induction l with
      | zero => exact fun _ _ => Iff.rfl
      | succ l ih => intro g D; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
    obtain ⟨g, h1, h2⟩ := w967661 h
    refine (S.w260724 (g := (bind₁ S.F)^[l] g) fun h => h2 ?_).subset fun D' hD' => ⟨hD'.1, (hm _ _ _).1 ?_⟩
    · rw [← w443326 S l]; exact (hm _ _ _).2 h
    · rw [hD'.2]; exact h1
  · induction l with
    | zero => exact ⟨D, h, rfl⟩
    | succ l ih =>
      obtain ⟨D', h1, h2⟩ := ih
      obtain ⟨K, _, _, _, z, rfl⟩ := v950857 h1.1
      obtain ⟨w, h3, rfl⟩ := S.w069986 (z := z) h1.2.1
      rw [S.w623717] at h1 h2
      exact ⟨w001567 k w, (S.w027197 (RingHom.ker_isPrime _) h3).1 h1, h2⟩
theorem w937945 [IsAlgClosed Ω] (hS : S.w733139) (w976298 : S.w851393 Ω) (E : IntermediateField k Ω) [IsAlgClosed E] (hV : Over k V)
    (h : S.v893965 x) (hx : ∀ i, x i ∈ V) {m : ℕ} (hm : v159054 E (Set.range x) = m) {u : Fin m → S.ι} (hu : w744024 V E (x ∘ u)) :
    (S.w280006 E V x).Finite := by
  have ha := w652362 hu hm (w976298 x h)
  have hg : ∀ w ∈ S.w280006 E V x, S.v893965 w := fun w hw => (w120061 le_rfl hw.1).2.trans h
  have H : ∀ w ∈ S.w280006 E V x, ∃ (j : Ω ≃ₐ[k] Ω) (v : S.ι → Ω), (∀ a, a ≠ 0 → V.valuation (j a - a) < V.valuation a) ∧
      w = j ∘ v ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ (E ⊔ v460242 k (x ∘ u) : IntermediateField k Ω), τ a = a) ∧ v = τ ∘ x := by
    intro w hw
    obtain ⟨ρ, h1, rfl⟩ := w082403 E hw.1.symm (w976298 x h) (w976298 w (hg w hw))
    obtain ⟨l, hl⟩ := hw.2
    obtain ⟨η, h2, h3⟩ := w286413 hV ha ρ (w827991 hu (fun a => hx _) ρ h1 fun a => hl.2.2 (u a))
    refine ⟨ρ * η, η.symm ∘ x, fun a h0 => ?_, by funext i; simp, η.symm, fun a ha => η.symm_apply_eq.2 (h2 a ha).symm, rfl⟩
    obtain ⟨θ, w747348, w583709⟩ := w610973 hu (fun a => hx _) ha a
    have w462446 : V.valuation θ ≠ 0 := by rw [← w583709]; simpa using h0
    have := h3 (a / θ) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, w583709, div_self w462446]))
    rw [map_div₀, map_div₀, h2 θ ((le_sup_left : E ≤ _) w747348), h1 θ w747348, ← sub_div, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 w462446), ← w583709] at this
    exact this
  choose! j v h1 h2 h3 using H
  refine Set.Finite.of_finite_image (f := v) ((w749299 _ x fun i => ha.1 _).subset ?_) fun w hw w' hw' e => ?_
  · rintro _ ⟨w, hw, rfl⟩; exact h3 w hw
  have e1 : ⇑(j w * (j w').symm) ∘ w' = w := by
    funext i
    rw [congrFun (h2 w hw) i, e, Function.comp_apply, congrFun (h2 w' hw') i]; simp
  obtain ⟨l, hl⟩ := hw.2
  obtain ⟨l', hl'⟩ := hw'.2
  rw [← e1]
  refine w942442 hS hV _ (fun a h0 => ?_) (hg w' hw') (l + l') ?_
  · obtain ⟨b, rfl⟩ := (j w').surjective a
    have w277002 : b ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have w747348 := h1 w' hw' b w277002
    have := V.valuation.map_sub_lt (h1 w hw b w277002) w747348
    rw [V.valuation.map_eq_of_sub_lt w747348]
    simpa using this
  · rw [← w876310, e1, (w649958 (Nat.le_add_right l l') hl).2.1, (w649958 (Nat.le_add_left l' l) hl').2.1]
theorem w444202 [IsAlgClosed Ω] (hS : S.w733139) (h : S.v307400 y y') {b : ℤ} (hc : w082618 O (y b) D) (hc' : w082618 O (y' b) D')
    (hD : S.v445937 D) (hD' : S.v445937 D') (hf : S.v810589 S.w719490 D') (hu : ∃ u, S.w103285 (S.push^[u] D)) :
    ∃ u, S.w103285 (S.push^[u] D') := by
  by_contra hn
  obtain ⟨u, hu⟩ := hu
  obtain ⟨l, hl⟩ := v551651 h b
  have h1 : ∀ t, S.v807956 t D' = 1 := fun t => by
    induction t with
    | zero => exact (w835282 hS hD'.1 hD'.2.1 0 0).2
    | succ t ih =>
      have a := w838544 hD'.1 hD'.2.1 t
      rw [(w835282 hS hD'.1 hD'.2.1 t 1).1, ih, (w346462 hS 1 a.1 a.2.1).2.2.2 1 (not_not.1 fun h => hn ⟨t, h⟩)]
  obtain ⟨p, p1, p2, w042049, -, w182631, -⟩ := S.w642282 hS (h.w403974.1 b) hD hc (w346462 hS (u + (1 + l)) hD.1 hD.2.1).1
  obtain ⟨q, -, -, w358612, w862949, -, a, w343697, w330112⟩ :=
    S.w642282 hS (h.w798946.1 b) hD' hc' (w346462 hS (u + (1 + l)) hD'.1 hD'.2.1).1
  rw [h1, pow_one] at w330112
  rw [hl _ (by omega)] at w343697
  obtain ⟨c, c1, c2⟩ := w593071.v307400.w002671 S hS (w593071.v307400.symm S hS h) b O hD' hc' hf p
    ((le_sup_right : _ ≤ S.w397363 (y' b) ⊔ S.w397363 (y b)) p1)
  have p0 : O.valuation p ≠ 0 := by simpa using w042049
  obtain ⟨n, e1⟩ := w862949 c c1 fun h => p0 (by rw [c2, h, map_zero])
  obtain ⟨n', e2⟩ := w182631 a w343697 fun h => w358612 (by rw [h, map_zero] at w330112; simpa using w330112.symm)
  rw [← c2, ← w330112, e2, ← zpow_mul, mul_assoc] at e1
  have w694113 : (1 : ℤ) = _ := zpow_right_injective₀ (zero_lt_iff.2 p0) p2.ne ((zpow_one _).trans e1)
  have w033666 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) w694113.symm
  have a := w838544 hD.1 hD.2.1 u
  rw [Nat.cast_eq_one, (w835282 hS hD.1 hD.2.1 _ _).1, (w835282 hS a.1 a.2.1 _ _).1] at w033666
  have w574061 := (w346462 hS 1 a.1 a.2.1).1
  rw [Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_left w033666)] at w574061
  exact hu w574061

theorem w707199 {α : Type} (f : α → α) {c : α} (hw : (Set.range fun j : ℕ => f^[j] c).Infinite) {K : Set α}
    (hK : K.Finite) : ∃ a : ℕ, ∀ κ ∈ K, ∀ l j, f^[l] κ = f^[j] c → l ≤ j + a ∧ j ≤ l + a := by
  have h0 : ∀ i j, i < j → f^[i] c ≠ f^[j] c := fun i j hij e => hw (((Set.finite_Iio j).image fun j => f^[j] c).subset (by
    rintro _ ⟨t, rfl⟩
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < j
      · exact ⟨t, ht, rfl⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 ht)
        have := ih (r + i) (by omega)
        simpa only [Function.iterate_add_apply, e] using this))
  have h1 : ∀ i j, f^[i] c = f^[j] c → i = j := fun i j e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (h0 i j h), h, absurd e.symm (h0 j i h)]
  refine ((Filter.eventually_all_finite hK (l := Filter.atTop)).2 fun κ _ => ?_).exists
  by_cases h : ∃ l j, f^[l] κ = f^[j] c
  · obtain ⟨l₀, j₀, e₀⟩ := h
    filter_upwards [Filter.eventually_ge_atTop (l₀ + j₀)] with a ha l j e
    have := h1 (l₀ + j) (l + j₀) (by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ← e, ← e₀, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm])
    omega
  · exact Filter.Eventually.of_forall fun a l j e => absurd ⟨l, j, e⟩ h
theorem w499190 (hS : S.w733139) {c : Ideal S.R} (hc : S.v445937 c) (hw : (Set.range fun j : ℕ => S.push^[j] c).Infinite) {g : S.R}
    (hg : g ∉ S.I) : ∃ h ∉ S.I, ∃ (D : Ideal S.R) (i : ℕ), S.v445937 D ∧ S.push^[i] D = c ∧ g ∉ D ∧
      ∀ (D' : Ideal S.R) (l : ℕ), S.v445937 D' → S.push^[l] D' = S.push^[l] D →
        S.v810589 S.w719490 D' ∧ ((∃ u, S.w103285 (S.push^[u] D')) → h ∈ D') := by
  obtain ⟨a, ha⟩ := w707199 S.push hw ((w536584 hS).union (S.w260724 hg))
  obtain ⟨D, h1, h2⟩ := (w685653 hc (a + 1)).2
  obtain ⟨p, p1, p2⟩ := v207764 ((w536584 hS).biUnion fun κ hκ => (Set.finite_Iic (a + 1 + a)).biUnion fun u _ =>
    (w685653 hκ.1 u).1) fun D hD => by
      simp only [Set.mem_iUnion] at hD
      obtain ⟨_, _, _, _, h⟩ := hD
      exact h.1
  refine ⟨p, p1, D, a + 1, h1, h2, fun h => ?_, fun D' l h3 h4 => ?_⟩
  · have := ha D (Or.inr ⟨h1, h⟩) (a + 1) 0 h2
    omega
  have e : S.push^[a + 1 + l] D' = S.push^[l] c := by
    rw [Function.iterate_add_apply, h4, ← h2, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  constructor
  · rintro j _ ⟨κ, hκ, rfl⟩ rfl
    have := ha κ (Or.inl hκ) (a + 1 + l + (j + 1)) l (by rw [Function.iterate_add_apply]; exact e)
    omega
  · rintro ⟨u, hu⟩
    have hκ : S.v445937 (S.push^[u] D') ∧ _ := ⟨(w838544 h3.1 h3.2.1 u).2.2.2 h3, hu⟩
    have := ha _ (Or.inl hκ) (a + 1 + l) (u + l) (by
      rw [Function.iterate_add_apply _ u, ← e, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm])
    exact p2 D' (Set.mem_biUnion hκ (Set.mem_biUnion (x := u) (show u ≤ a + 1 + a by omega) ⟨h3, rfl⟩))

end
end w955610.w749787
