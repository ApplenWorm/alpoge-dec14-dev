module
public import P.M89780
public import P.M87270
public import P.M24048
public import P.M78534
public import P.M55957
public import P.M53975
public import P.M00459
public import P.M70654
public import P.M42115
public import P.M59497
public import P.M53379
public import P.M42211
public import P.M32677

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

theorem w799815 (w678242 : w578328) (w902584 : w785084) {G G' G'' : ℕ → ℕ} (w513829 : v383889 1 G G')
    (hJ' : v383889 1 G' G'') (hT : v483322 G) (w932139 : w301977 G G') (w094007 : w564646 G) (w420806 : w660701 G)
    (w247499 : w116109 G) (w147258 : w180140 G) (S : w192698) (g : ℕ) (θ : S.k) (hS : S.w534570 g θ)
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1)))
    (Ψ : S.w101886 g P o ξ T) (σ : S.E ≃ₐ[S.k] S.E) (w194465 : ∀ t ∈ Ψ.V, σ t = t)
    (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree) (h0 : Φ.coeff 0 ≠ 0)
    (hΦs : w849874 g Φ) (x : S.G.v294081 S.E) (w : Fin (S.r + 1) → S.E) (hxw : x.v753664 w)
    (hgen : w206673 (G'' g) ξ T w) (w609280 : Polynomial.aeval (S.v089970 σ) Φ x ∈ Ψ.H) :
    ∃ (q : S.G.v294081 S.E) (N : ℕ), x - q ∈ Ψ.H ∧ N ≠ 0 ∧ N ∣ (G'' g).factorial ∧ (S.v089970 σ ^ N) q = q := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hG : w767388 G := w513829.1
  have hG' : w767388 G' := hJ'.1
  have hGG' : ∀ b, G b ≤ G' b := fun b => (hG.w464388 b).trans (by simpa using w513829.2 b)
  obtain ⟨_, ⟨w606699, hμ, -, w840286, -, w695476, -, -⟩, -⟩ := id hS
  set n := Φ.natDegree with w910356
  have hng : n ≤ g := hΦs.1
  have hpg : Ψ.p ≤ g := Ψ.constants.2.1
  let w698149 : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) → S.E := fun j =>
    j.elim (algebraMap S.k S.E θ) (Sum.elim (fun w925231 => Ψ.lam w925231.1 w925231.2) fun w281353 => (σ ^ (w281353.1 : ℕ)) (w w281353.2))
  have w179842 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) =
      Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 := by simp
  obtain ⟨m, Ω₁, _, _, _, W, T', hgm, w723505, hspec, hbasis, hsize, w132038⟩ :=
    w932139 (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) _ S.E w698149 (by omega)
  let _ : Algebra S.k Ω₁ := ((algebraMap S.E Ω₁).comp (algebraMap S.k S.E)).toAlgebra
  have : IsScalarTower S.k S.E Ω₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω₁ := charZero_of_injective_algebraMap (algebraMap S.E Ω₁).injective
  have w672386 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) ≤ m := by omega
  have w271825 : g ≤ m := by omega
  have hrm : S.r + 1 ≤ m := by omega
  have w236145 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T').trans w672386
  have w795359 : 2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g ≤ G'^[6] g := by
    rw [w179842]
    have h1 : Ψ.p * S.ω.g ≤ G'^[1] g := hG'.v904578 (i := 0) hpg w695476
    have h2 : (n + 1) * (S.r + 1) ≤ G'^[2] g :=
      hG'.v904578 (i := 1) (by have := hG'.w877084 1 g; omega) (by have := hG'.w877084 1 g; omega)
    have h3 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) ≤ G'^[3] g := hG'.v707039 (hG'.up h1 (by norm_num)) h2
    have h4 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 ≤ G'^[4] g :=
      hG'.v707039 h3 (by have := hG'.w877084 3 g; omega)
    have h5 : 2 * (Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1) ≤ G'^[5] g :=
      hG'.v904578 (by have := hG'.w877084 4 g; omega) h4
    exact hG'.v707039 h5 (hG'.w016201 5 g)
  have w172686 : m ≤ G'^[7] g := by
    have h1 := hG.w016201 50 m
    have h2 : G' (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) ≤
        G'^[7] g := by
      have := hG'.1 w795359
      rwa [← Function.iterate_succ_apply' G' 6 g] at this
    omega
  have w453135 : ∀ k b, G^[k] b ≤ G'^[k] b := by
    intro k
    induction k with
    | zero => intro b; exact le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih b))
  have hbound : ∀ k, k ≤ 80 → G^[k] m ≤ G'' g := by
    intro k hk
    have h1 : G^[k] m ≤ G'^[k + 7] g := by
      rw [Function.iterate_add_apply]; exact (w453135 k m).trans (hG'.w324033 le_rfl w172686)
    have h2 : G'^[k + 7] g ≤ w439130.V.w618655.w126701 G' g :=
      hG'.w519721 (by have := hG'.w877084 99 g; have := hG'.w016201 99 g; omega)
    exact h1.trans (h2.trans (by simpa using hJ'.2 g))
  have hrel : ∀ h : MvPolynomial _ ℤ, v992012 (G^[50] m) h → aeval w698149 h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun w713276 => w132038 h hb w713276 h0
  have w269058 : AlgebraicIndependent S.E fun t : T' => W t := hbasis.1
  have w647452 : AlgebraicIndependent ℚ fun t : T' => W t := (S.w588566 _).1 w269058
  have w739814 : g ≤ G^[50] m := w271825.trans (hG.w016201 50 m)
  have w277923 : W none = algebraMap S.k Ω₁ θ := by
    rw [w396997 W w698149 hspec hrel none (by
      obtain ⟨μ, hμ0, w611074, w661051⟩ := hμ
      refine ⟨μ, hμ0, w611074.mono w739814, ?_⟩
      change aeval (algebraMap S.k S.E ∘ fun _ : Unit => θ) μ = 0
      rw [aeval_algebraMap_apply, w661051, map_zero])]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω₁ θ).symm
  have w813805 : ∀ b a, W (some (Sum.inl (b, a))) = algebraMap S.E Ω₁ (Ψ.lam b a) := fun b a =>
    w396997 W w698149 hspec hrel _
      ((Ψ.constants.1.2 _ (Ψ.constants.2.2 b a)).mono w739814)
  let w238639 : Fin (n + 1) → Fin (S.r + 1) → Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    fun i l => some (Sum.inr (i, l))
  have hwo : S.ω.w402805 o w := w137312 S Ψ.sized.1 hgen.1
  have w911548 : ∀ i, S.ω.w402805 o fun l => w698149 (w238639 i l) := fun i => w864281 S (σ ^ (i : ℕ)) hwo
  have w909655 : ∀ i, S.ω.w402805 o fun l => W (w238639 i l) := fun i =>
    w256137 S hS W w698149 (by have := hG.w877084 50 m; omega) hrel none w277923 rfl (w238639 i) (w911548 i)
  have w109643 : ∀ i, ∃ Z : S.G.v294081 Ω₁, Z.v753664 fun l => W (w238639 i l) := fun i =>
    w473788.v294081.w345183 S.homogeneous (w909655 i).2.2 ⟨o, (w909655 i).1, by rw [(w909655 i).2.1]; exact one_ne_zero⟩
  choose w300491 w462405 using w109643
  have w167635 : ∀ i : Fin (n + 1), ((S.v089970 σ ^ (i : ℕ)) x).v753664 fun l => w698149 (w238639 i l) := fun i => by
    rw [w000423]; exact w640684 S _ hxw
  have w506912 : ∑ i : Fin (n + 1), Φ.coeff i • (S.v089970 σ ^ (i : ℕ)) x ∈ Ψ.H := by
    have e : Polynomial.aeval (S.v089970 σ) Φ x = ∑ i : Fin (n + 1), Φ.coeff i • (S.v089970 σ ^ (i : ℕ)) x := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Fin.sum_univ_eq_sum_range
        (fun i => Φ.coeff i • (S.v089970 σ ^ i) x)]
      simp only [LinearMap.smul_apply]
      rfl
    exact e ▸ w609280
  have w431630 : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p),
      ∑ i : Fin (n + 1), (Φ.coeff i : Ω₁) * ∑ a, Ψ.lam b a • S.w911943 D (w300491 i) a = 0 :=
    fun D b => w472954 w678242 hG w420806 w247499 S g θ hS Ψ W T' w698149 m w269058 hsize hspec w132038 w672386 w271825
      (by omega) w300491 (fun i => (S.v089970 σ ^ (i : ℕ)) x) w238639 w462405 w167635 (fun i => Φ.coeff i)
      (fun i => (hΦs.2 i).trans w271825) w506912 D b
  let a : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun w281353 => (w281353.1.castSucc, w281353.2))
  let b : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun w281353 => (w281353.1.succ, w281353.2))
  have hab : ∀ j, w698149 (b j) = σ.toRingEquiv (w698149 (a j)) := by
    rintro (_ | (w925231 | w281353))
    · exact (σ.commutes θ).symm
    · exact (w194465 _ (Ψ.constants.2.2 _ _)).symm
    · change (σ ^ ((w281353.1.succ : Fin (n + 1)) : ℕ)) (w w281353.2) = σ ((σ ^ ((w281353.1.castSucc : Fin (n + 1)) : ℕ)) (w w281353.2))
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ', AlgEquiv.mul_apply]
  have w428159 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤ m := by
    have : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) =
        Ψ.p * S.ω.g + n * (S.r + 1) + 1 := by simp
    rw [this]; rw [w179842] at w672386; nlinarith
  obtain ⟨s₀, hs₀⟩ := w083346 hG w094007 W T' w647452 m hsize w236145 w428159 w698149 hspec hrel σ.toRingEquiv a b hab
  have w228329 : s₀ (algebraMap S.k Ω₁ θ) = algebraMap S.k Ω₁ θ := by rw [← w277923]; exact hs₀ none
  have w942030 : ∀ c : S.k, s₀ (algebraMap S.k Ω₁ c) = algebraMap S.k Ω₁ c := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := w606699 ▸ IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact w228329
    | algebraMap x => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let s : Ω₁ ≃ₐ[S.k] Ω₁ := AlgEquiv.ofRingEquiv (f := s₀) w942030
  obtain ⟨τ, hτ⟩ := w520211 (E := S.E) s₀
  have w684530 : ∀ b a, τ (Ψ.lam b a) = Ψ.lam b a := fun b' a' => (algebraMap S.E Ω₁).injective (by
    rw [← hτ, ← w813805]; exact hs₀ (some (Sum.inl (b', a'))))
  have hshift : ∀ i : Fin n, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (w300491 i.castSucc) = w300491 i.succ := fun i =>
    w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ (w462405 i.castSucc)) (by
      convert w462405 i.succ using 1
      funext l
      exact hs₀ (some (Sum.inr (i, l))))
  have hV := w936062 S Ψ.lam Φ hn w300491 s τ hτ w684530 hshift w431630
  obtain ⟨w009972, Q₀, w686030, w452745, w850282, w225853, hframe, w128787, w280994⟩ := w268156 hG hT w420806 S g Ψ W T' w698149 m
    w269058 hsize hspec w132038 w672386 w271825 hrm (w238639 0) (w300491 0) (w462405 0) (w909655 0) x w hxw (fun l => by simp [w698149, w238639])
    (hbound 1 (by norm_num)) hgen
  obtain ⟨q, e, w297300, w654133, w755944, w477261, hquot⟩ := w002130 hG hT S hS (W ∘ a) (fun t : T' => W t) w647452 m
    w271825 (by
      have h1 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤
          Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [w179842]; simp
      have h2 : Fintype.card T' ≤ Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ T'
      omega) (fun j => hsize (a j)) none w277923 Ψ.lam (fun b' a' => some (Sum.inl (b', a'))) (fun b' a' => w813805 b' a')
    o (fun i : Fin n => w300491 i.castSucc) (fun i l => some (Sum.inr (i, l))) (fun i => w462405 i.castSucc)
    (fun i => w909655 i.castSucc)
  have w729378 : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  have w348185 : ∀ l, IsAlgebraic (gen fun w109547 : Fin q × (Fin n × Fin Ψ.p) => e w109547.1 w109547.2) (w009972 l) := fun l =>
    w622398 w902584 S hn Ψ.lam (fun i : Fin n => w300491 i.castSucc) (by simpa [w729378] using hframe) e w297300 w654133
      w477261 (w009972 l) fun D hD => w225853 D (by simpa [w729378] using hD) l
  obtain ⟨w157937, M, hxq, w646646, w588167, hMq⟩ := w664060 hG hT w147258 S W T' w698149 m w647452 hsize hspec w132038 w672386
    hrm σ s₀ a b hab hs₀ (w320174.w573890 Φ Ψ.p) (w320174.w598844 Ψ.p h0) _ hV e
    w297300 w654133 w755944 w477261 hquot (w238639 0) (w300491 0) (w462405 0) w009972 Q₀ w686030 w452745 Ψ.H w850282 T w128787 w271825 w280994 w348185 x
    (by simpa [w698149, w238639] using hxw)
  refine ⟨w157937, M, hxq, w646646, w588167.trans ?_, hMq⟩
  have w194011 : Fintype.card (Fin n × Fin Ψ.p) ≤ G^[1] m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.v904578 (i := 0) (hng.trans w271825) (hpg.trans w271825)
  have h1 : G (Fintype.card (Fin n × Fin Ψ.p)) ≤ G^[30] m := hG.up (hG.v073861 w194011) (by norm_num)
  have h2 : G (Fintype.card (Fin n × Fin Ψ.p)) + G^[30] m ≤ G'' g :=
    (hG.v707039 h1 le_rfl).trans (hbound 31 (by norm_num))
  exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial h2)

end w387988.w430892.w642734
