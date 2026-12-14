module
public import P.M37235
public import P.M13118
public import P.M64960

@[expose] public section

noncomputable section
namespace w387988.w430892.w334195
open w439130.V.w618655

section Conj
variable {S : w192698} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private def w106585 (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ (D (σ.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, Derivation.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ (D (σ.symm (x * y))) = x * σ (D (σ.symm y)) + y * σ (D (σ.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

private theorem w733622 (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.v294081 Ω) (b : Fin S.ω.g) :
    S.w911943 (w106585 σ D) (S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Q) b =
      σ (S.w911943 D Q b) :=
  S.G.w096168 S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) b (D.restrictScalars S.k)
    ((w106585 σ D).restrictScalars S.k) (fun t => by
      show σ (D (σ.symm (σ t))) = σ (D t)
      rw [AlgEquiv.symm_apply_apply]) Q

private theorem w866150 (D : Derivation S.E Ω Ω) (A B : S.G.v294081 Ω) :
    S.w911943 D (A + B) = S.w911943 D A + S.w911943 D B := by
  funext a
  simp [w192698.w911943, map_add]

end Conj

open w444178 in
theorem w252366 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) {S : w192698} {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.w470033 g P o ξ T) (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.w778601 (G g) θ P o ξ C) :
    ∃ (a : ℕ) (w : Fin a → Ω), AlgebraicIndependent ℚ w ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.v294081 S.E),
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i) ∧
      ∀ (m : ℕ) (x : C), g ≤ m → w854558 m (fun t : T => ξ t) (algebraMap C Ω x) →
        w854558 (G^[40] m) w (algebraMap C Ω x) := by
  classical
  obtain ⟨hch, w411594, -, w240261⟩ := hP
  obtain ⟨_, w196031, -⟩ := id hS
  have hr : S.r + 1 ≤ g := w196031.2.2.2.1
  have hL : v074912.v602443 G := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have w082438 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := w244035 hbasis
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := w082438.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  have w974735 : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.w877084 1 g).trans (hG.w324033 hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.w016201 k g
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have w933696 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have w285392 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.w188650 g; omega
  obtain ⟨b, hb⟩ := w671996.w996701 (K := Ω) hbasis
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ w854558 (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine w902306 hL hy₁ (g := G g) (w974735 1 le_rfl (by omega)) K0 (fun s => w285392 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (w285392 l) ((w240261 l).mono (hG.v269580 g).le)
    show b t (ξ s) ∈ K0 ∧ w854558 (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, w311258 _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, w311258 _ hg3 (mul_zero 0)⟩
  let w340883 := w196361.w594367 (E := S.E) S.ω o ξ
  have w863052 : ∀ D, S.w911943 D P = w340883 D := w128779 S w411594 hch
  have hV₁ : ∀ (t : T) a, S.w911943 (b t) P a ∈ K0 ∧
      w854558 (G^[2] (G (G g))) (fun t : T => ξ t) (S.w911943 (b t) P a) := by
    intro t a
    have h := w438028 hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 w933696 o ξ
      (fun l => ⟨w285392 l, (w240261 l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [w863052]
    exact h
  have w944578 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D =>
    w111186 hbasis (fun t => b t) hb D
  have hrange : LinearMap.range w340883 = Submodule.span Ω (Set.range fun (t : T) a => S.w911943 (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [w944578 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [w863052]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [w863052]⟩
  obtain ⟨q, e, w297300, he, hδ, w217862⟩ := w671996.w131125 (LinearMap.range w340883)
  obtain ⟨-, hY⟩ := w970359 hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.w911943 (b t) P a) (w974735 4 (by norm_num) (by omega)) hV₁ e w297300
    (fun s => by rw [← hrange]; exact he s) hδ (fun v w573381 => w217862 v (by rw [hrange]; exact w573381))
  obtain ⟨A, T', -, hcard, hB, halg⟩ :=
    w472767 (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T w082438
  let a := A.card
  let w : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen w = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range w) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have w214026 : AlgebraicIndependent ℚ w :=
    hB.1.comp (Sum.inl ∘ A.equivFin.symm) (Sum.inl_injective.comp A.equivFin.symm.injective)
  have ha : a ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    omega
  have w067769 : ∀ s a', IsAlgebraic (gen w) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have w728535 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ s a', D (e s a') = 0 := fun D hD s a' =>
    w671996.w715105 D (S := Set.range w) (by rintro _ ⟨i, rfl⟩; exact hD i)
      (w067769 s a')
  have w832319 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ x : C, D (algebraMap C Ω x) = 0 := by
    intro D hD x
    have hE : ∀ c : S.E, D (algebraMap S.E Ω c) = 0 := fun c => w671996.w787316 D
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
    obtain ⟨D', hD'⟩ := w671996.w141057 (E := ℚ) (C := S.E) (K := Ω) D hE
    have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := by
      intro i
      rw [← hD']
      refine (Γ.stationary D').1 ((w348631 S w411594 hch e w297300 he hδ w217862 D').2 fun s a' => ?_) i
      rw [hD']
      exact w728535 D hD s a'
    exact w671996.w715105 D
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) ((Γ.closure _).1 ⟨x, rfl⟩)
  have w830094 : ∀ x : C, IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) (algebraMap C Ω x) := by
    intro x
    have h : IsAlgebraic (gen w) (algebraMap C Ω x) := by
      refine w671996.w832477 fun D => ?_
      have w669210 : ∀ i, D.restrictScalars ℚ (w i) = 0 := fun i =>
        D.map_algebraMap (⟨w i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen w)
      exact w832319 (D.restrictScalars ℚ) w669210 x
    rwa [gen, IntermediateField.isAlgebraic_adjoin_iff] at h
  have hinv : ∀ (τ : Ω ≃ₐ[S.E] Ω) (s₀ : S.G.v294081 S.E),
      S.G.map S.homogeneous ((τ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s₀ →
        ∀ s a', τ (e s a') = e s a' := by
    intro τ s₀ hτ
    have hmem : ∀ v ∈ LinearMap.range w340883, (fun a' => τ (v a')) ∈ LinearMap.range w340883 := by
      rintro _ ⟨D, rfl⟩
      refine ⟨w106585 τ D, funext fun a' => ?_⟩
      rw [← w863052 (w106585 τ D), ← w863052 D]
      have h1 := w733622 τ D P a'
      rw [hτ, w866150, w192698.w427334.w775851, add_zero] at h1
      exact h1
    intro s a'
    have w092540 : ∀ s', τ (e s (w297300 s')) = if s = s' then 1 else 0 := by
      intro s'
      rw [hδ]
      split_ifs <;> simp
    rw [congrFun (w217862 _ (hmem _ (he s))) a']
    simp [Finset.sum_apply, w092540, ite_apply]
  have hsize : ∀ s a' m, g ≤ m → w854558 (G^[8] m) (fun t : T => ξ t) (e s a') := by
    intro s a' m hgm
    have h7 : G^[3] (G^[2] (G (G g))) = G^[7] g := rfl
    exact ((hY s a').2).mono (by rw [h7]; exact hG.w324033 (by norm_num) hgm)
  refine ⟨a, w, w214026, fun τ s₀ hτ i => hinv τ s₀ hτ _ _, fun m x hgm hx => ?_⟩
  have w683818 := hG.w877084 8 m
  have hD := (hL.2.2.1 : v074912.v834387 G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[8] m)
    (Option (Fin a)) (fun o => o.elim (algebraMap C Ω x) w) ⟨by
      show Fintype.card T ≤ G^[8] m
      omega, by
      rw [Fintype.card_option, Fintype.card_fin]
      omega, by
      rintro (_ | i)
      · exact hx.mono (hG.w016201 8 m)
      · exact hsize _ _ m hgm⟩
    fun h => ((w214026.option_iff_transcendental _).1 h) (w830094 x)
  have w966478 : G (G^[8] m) ≤ G^[40] m := by
    rw [← Function.iterate_succ_apply' G 8 m]
    exact hG.w324033 (by norm_num) le_rfl
  exact w854558.mono w966478 hD

end w387988.w430892.w334195
