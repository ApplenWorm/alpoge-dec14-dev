import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

namespace w696069

open FiniteField

variable {k : Type} [Field k]

theorem w463656 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (σ : S →ₐ[k] T) (τ : R →ₐ[k] S) :
    w756521 σ ≫ w756521 τ = w756521 (σ.comp τ) := by
  apply Over.OverMorphism.ext
  simp only [w756521, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.comp_toRingHom]

theorem w193968 {R : Type} [CommRing R] [Algebra k R] : w756521 (AlgHom.id k R) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  simp only [w756521, Over.homMk_left, Over.id_left]
  exact Spec.map_id _

theorem w400927 {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {σ τ : R →ₐ[k] S} (h : (w756521 σ).left = (w756521 τ).left) : σ = τ := by
  simp only [w756521, Over.homMk_left] at h
  have h' := Spec.map_injective h
  exact AlgHom.ext fun x => congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of S => g.hom x) h'

theorem w665188 {s : Set (v251379 k)} (σ : w386139 s) {x : v251379 k}
    (hx : x ∈ insert (v910903 k) s ∪ {x | IsAlgebraic k x}) : σ.1 x = x :=
  (mem_fixingSubgroup_iff _).1 σ.2 x hx

theorem w863011 {x : v251379 k} (hx : IsAlgebraic k x) : x ∈ v942309 (v910903 k) := by
  show x ∈ integralClosure _ _
  rw [mem_integralClosure_iff]
  exact hx.isIntegral.tower_top

theorem w213155 {O : ValuationSubring (v251379 k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    {d : v251379 k} (hd : IsAlgebraic k d) (hn : d ∈ O.nonunits) : d = 0 := by
  have hinv : d⁻¹ ∈ O :=
    hO _ (mem_algebraicClosure_iff.1 (inv_mem (mem_algebraicClosure_iff.2 hd)))
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 hn with h | h
  · exact h
  · exact (h hinv).elim

theorem w325906 {O : ValuationSubring (v251379 k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    (φ : v251379 k ≃ₐ[k] v251379 k) (n : ℕ) (hφ : v154270 O φ (· ^ n)) {x : v251379 k}
    (hx : IsAlgebraic k x) : φ x = x ^ n := by
  have h1 : φ x - x ^ n ∈ O.nonunits := (hφ x (hO x hx)).2.2
  have a1 : φ x ∈ algebraicClosure k (v251379 k) :=
    mem_algebraicClosure_iff.2 (hx.algHom (φ : v251379 k →ₐ[k] v251379 k))
  have a2 : x ∈ algebraicClosure k (v251379 k) := mem_algebraicClosure_iff.2 hx
  exact sub_eq_zero.1 (w213155 hO (mem_algebraicClosure_iff.1 (sub_mem a1 (pow_mem a2 n))) h1)

variable [Fintype k]

theorem w840379 {Ω : Type} [Field Ω] [Algebra k Ω] (m : ℕ) (x : Ω) :
    (frobeniusAlgHom k Ω ^ m) x = x ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, coe_frobeniusAlgHom]
    show (x ^ _) ^ Fintype.card k = _
    rw [← pow_mul, ← pow_succ]

theorem w520314 {Ω : Type} [Field Ω] [Algebra k Ω] {X : Over (Spec (.of k))} (m : ℕ)
    (ψ : Ω →ₐ[k] Ω) (c : spec k Ω ⟶ X) :
    v254319 k Ω m ≫ w756521 ψ ≫ c = w756521 ψ ≫ v254319 k Ω m ≫ c := by
  have e : (frobeniusAlgHom k Ω ^ m).comp ψ = ψ.comp (frobeniusAlgHom k Ω ^ m) :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, w840379, w840379, map_pow]
  simp only [v254319, ← Category.assoc, w463656, e]

theorem w618772 (w978243 : w806029) {Ω : Type} [Field Ω] [Algebra k Ω]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] {m : ℕ} (hm : 0 < m)
    (c : spec k Ω ⟶ X) (hc : v254319 k Ω m ≫ c = c) (ψ : Ω →ₐ[k] Ω)
    (hψ : ∀ x, IsAlgebraic k x → ψ x = x) : w756521 ψ ≫ c = c := by
  obtain ⟨s, -, hs⟩ := w978243 k Ω X c inferInstance
  have h1 := (hs (frobeniusAlgHom k Ω ^ m) (AlgHom.id k Ω)).1
    (by rw [w193968, Category.id_comp]; exact hc)
  have h2 := (hs ψ (AlgHom.id k Ω)).2 fun x hx => by
    apply hψ
    have hx' : x ^ (Fintype.card k ^ m) = x := by simpa [w840379] using h1 x hx
    refine ⟨Polynomial.X ^ (Fintype.card k ^ m) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow hm.ne' Fintype.one_lt_card), ?_⟩
    simp [hx']
  rwa [w193968, Category.id_comp] at h2

open MonObj in
theorem w346607 (w312980 : w625081) (w007366 : w733608) (w978243 : w806029) (lan : w805659)
    (red : v760493) {p : ℕ} [Fact p.Prime] [CharP k p] (B : w864268 k) {R : Type}
    [CommRing R] [Algebra k R] (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] v251379 k)
    (hj : IsImmersion j.left) (w070888 : j ^ p = 1) (hf : w431135 f) : False := by
  obtain ⟨hfin, hrange, hint⟩ := hf
  obtain ⟨y₀, hy₀⟩ := (AlgHom.mem_range f).1 hrange
  obtain ⟨t, ht⟩ := hfin.out
  set s : Set (v251379 k) := f '' (t : Set R) with w333378
  have hs : s.Finite := t.finite_toSet.image f
  have hfix : ∀ ψ : v251379 k →ₐ[k] v251379 k, (∀ x ∈ s, ψ x = x) → ψ.comp f = f :=
    fun ψ hψ => AlgHom.ext_of_adjoin_eq_top ht fun x hx => by
      simp only [AlgHom.comp_apply]
      exact hψ _ ⟨x, hx, rfl⟩
  set P : spec k (v251379 k) ⟶ B.toOver := w756521 f ≫ j with w481624
  have w005573 : ∀ ψ : v251379 k →ₐ[k] v251379 k, (∀ x ∈ s, ψ x = x) → w756521 ψ ≫ P = P :=
    fun ψ hψ => by rw [w481624, ← Category.assoc, w463656, hfix ψ hψ]
  have hPp : P ^ p = 1 := by rw [w481624, ← MonObj.comp_pow, w070888, MonObj.comp_one]
  obtain ⟨r, hr⟩ := w312980 k p s hs
  obtain ⟨m, a, O, φ, hm, ha, hφ⟩ := w007366 k s (r + 1) hs
  obtain ⟨Q, hQ⟩ := lan k (v251379 k) B m P hm
  have w669998 : ∀ c : spec k (v251379 k) ⟶ B.toOver, v254319 k _ m ≫ c = c →
      ∀ σ : w386139 s, w756521 (σ.1 : v251379 k →ₐ[k] v251379 k) ≫ c = c := fun c hc σ =>
    w618772 w978243 hm c hc _ fun x hx => w665188 σ (Or.inr hx)
  have w712955 : ∀ ψ : v251379 k →ₐ[k] v251379 k, (∀ x ∈ s, ψ x = x) →
      v254319 k _ m ≫ ((w756521 ψ ≫ Q) / Q) = (w756521 ψ ≫ Q) / Q := fun ψ hψ => by
    rw [GrpObj.comp_div, w520314, hQ, MonObj.comp_mul, w005573 ψ hψ, mul_div_mul_left_eq_div]
  have hQp : v254319 k _ m ≫ Q ^ p = Q ^ p := by
    rw [MonObj.comp_pow, hQ, _root_.mul_pow, hPp, _root_.one_mul]
  have hgs : ∀ σ : w386139 s, ∀ x ∈ s, (σ.1 : v251379 k →ₐ[k] v251379 k) x = x :=
    fun σ x hx => w665188 σ (Or.inl (Set.mem_insert_of_mem _ hx))
  let χ : w386139 s →* (spec k (v251379 k) ⟶ B.toOver) :=
    { toFun := fun σ => (w756521 (σ.1 : v251379 k →ₐ[k] v251379 k) ≫ Q) / Q
      map_one' := by
        have e : ((1 : w386139 s).1 : v251379 k →ₐ[k] v251379 k) = AlgHom.id k _ :=
          AlgHom.ext fun _ => rfl
        simp only [e, w193968, Category.id_comp, div_self']
      map_mul' := fun σ τ => by
        have e : ((σ * τ).1 : v251379 k →ₐ[k] v251379 k) =
            (σ.1 : v251379 k →ₐ[k] v251379 k).comp (τ.1 : v251379 k →ₐ[k] v251379 k) :=
          AlgHom.ext fun _ => rfl
        have hτ := w669998 _ (w712955 _ (hgs τ)) σ
        rw [e, ← w463656, Category.assoc]
        conv_lhs => rw [← div_mul_cancel (w756521 (τ.1 : v251379 k →ₐ[k] v251379 k) ≫ Q) Q]
        rw [MonObj.comp_mul, hτ, _root_.mul_div_assoc, _root_.mul_comm] }
  have hχ : ∀ σ, χ σ = (w756521 (σ.1 : v251379 k →ₐ[k] v251379 k) ≫ Q) / Q := fun _ => rfl
  have w018146 : ∀ σ, χ σ ^ p = 1 := fun σ => by
    rw [hχ, div_pow, ← MonObj.comp_pow, w669998 _ hQp σ, div_self']
  have w916552 : v619793 χ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨s', hs', hQs⟩ := w978243 k (v251379 k) B.toOver Q inferInstance
      refine ⟨s', hs', fun σ hσ => ?_⟩
      rw [hχ, (hQs _ (AlgHom.id k _)).2 (fun x hx => hσ x hx), w193968, Category.id_comp,
        div_self']
    · intro σ O' w494166 hc
      obtain ⟨N, hN1, hN2⟩ := red k (v251379 k) B O' w494166
      have hmem : χ σ ∈ N := by
        have := hN1 (σ.1 : v251379 k →ₐ[k] v251379 k) (AlgHom.id k _) Q hc
        rwa [w193968, Category.id_comp] at this
      exact (hN2 m (χ σ) hm (w712955 _ (hgs σ))).1 hmem
  have w915352 := hr _ χ w018146 w916552
  have w143091 : ∀ i, ∀ y, IsAlgebraic k y → y ∈ O i := fun i y hy =>
    (hφ i).2.1 y (w863011 hy)
  have hφc : ∀ i, ∀ x, IsAlgebraic k x → φ i x = x ^ (Fintype.card k ^ m) := fun i x hx =>
    w325906 (w143091 i) (φ i) _ (hφ i).2.2.2.2 hx
  have w866314 : ∀ i, (φ 0)⁻¹ * φ i ∈ w386139 s := fun i => by
    rw [w386139, mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    rcases hy with hy | hy
    · rw [(hφ i).2.2.2.1 y hy, (hφ 0).2.2.2.1 y hy]
    · rw [hφc i y hy, hφc 0 y hy]
  have hg : ∀ i, ∃ g : R →ₐ[k] v251379 k,
      w756521 g ≫ j = (w756521 (φ i : v251379 k →ₐ[k] v251379 k) ≫ Q) / Q ∧
        ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ (O i).nonunits := fun i => by
    obtain ⟨N, hN1, hN2⟩ := red k (v251379 k) B (O i) fun c => w143091 i _ (isAlgebraic_algebraMap c)
    have w988918 : ∀ x ∈ s, (φ i : v251379 k →ₐ[k] v251379 k) x = x := fun x hx =>
      (hφ i).2.2.2.1 x (Set.mem_insert_of_mem _ hx)
    have e : ⇑(frobeniusAlgHom k (v251379 k) ^ m) = (· ^ (Fintype.card k ^ m)) :=
      funext (w840379 m)
    have hcong : v154270 (O i) (φ i : v251379 k →ₐ[k] v251379 k)
        ((frobeniusAlgHom k (v251379 k) ^ m : v251379 k →ₐ[k] v251379 k)) := by
      rw [AlgEquiv.coe_toAlgHom, e]
      exact (hφ i).2.2.2.2
    have h1 := hN1 _ _ Q hcong
    change (w756521 _ ≫ Q) / (v254319 k _ m ≫ Q) ∈ N at h1
    rw [hQ] at h1
    have h2 : (w756521 f ≫ j) / ((w756521 (φ i : v251379 k →ₐ[k] v251379 k) ≫ Q) / Q) ∈ N := by
      have e2 : ∀ x : spec k (v251379 k) ⟶ B.toOver, P / (x / Q) = (x / (P * Q))⁻¹ := fun x => by
        rw [_root_.inv_div, _root_.div_div_eq_mul_div]
      rw [← w481624, e2]
      exact inv_mem h1
    exact (hN2 m _ hm (w712955 _ w988918)).2 R j f hj (fun y => (hφ i).2.1 _ (hint y)) h2
  choose g w163131 w247319 using hg
  have hga : ∀ i, g i y₀ = a i := fun i => by
    have h1 := (w247319 i y₀).2
    rw [hy₀] at h1
    have h3 : g i y₀ - a i ∈ (O i).nonunits := by
      have := sub_mem (hφ i).2.2.1 h1
      rwa [sub_sub_sub_cancel_left] at this
    have halg : IsAlgebraic k (g i y₀ - a i) := mem_algebraicClosure_iff.1
      (sub_mem (mem_algebraicClosure_iff.2 (w247319 i y₀).1) (mem_algebraicClosure_iff.2 (hφ i).1))
    exact sub_eq_zero.1 (w213155 (w143091 i) halg h3)
  let τ : Fin (r + 1) → w386139 s := fun i => ⟨_, w866314 i⟩
  have hnot : ¬ Function.Injective (χ ∘ τ) := fun hinj => by
    have h1 := hinj.encard_range
    have h2 : (Set.range (χ ∘ τ)).encard ≤ (Set.range χ).encard :=
      Set.encard_le_encard (Set.range_comp_subset_range τ χ)
    rw [h1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
    have h3 := h2.trans w915352
    norm_cast at h3
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, i', hii, w713276⟩ := hnot
  have hc : ∀ l, w756521 (φ l : v251379 k →ₐ[k] v251379 k) ≫ Q =
      w756521 (φ 0 : v251379 k →ₐ[k] v251379 k) ≫ (χ (τ l) * Q) := fun l => by
    have e : (φ l : v251379 k →ₐ[k] v251379 k) =
        (φ 0 : v251379 k →ₐ[k] v251379 k).comp ((τ l).1 : v251379 k →ₐ[k] v251379 k) :=
      AlgHom.ext fun x => by simp [τ, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [hχ, _root_.div_mul_cancel, e, ← w463656, Category.assoc]
  have hcc : w756521 (g i) ≫ j = w756521 (g i') ≫ j := by
    rw [w163131, w163131, hc i, hc i']
    simp only [Function.comp_apply] at hii
    rw [hii]
  have := hj
  have hl := congrArg (fun h => h.left) hcc
  simp only [Over.comp_left] at hl
  have hgg := w400927 ((cancel_mono j.left).1 hl)
  exact w713276 (ha (by rw [← hga i, ← hga i', hgg]))

end w696069

theorem w180329 : w250251 := by
  intro w312980 w007366 w476614 w978243 lan red k _ _ p _ _ B
  rcases w476614 k (.mk B.toOver) p ⟨inferInstance, inferInstance⟩ with
    h | ⟨R, _, _, j, f, hj, w070888, hf⟩
  · exact h
  · exact (w696069.w346607 w312980 w007366 w978243 lan red B j f hj w070888 hf).elim

end w439130.w611278.w732448
