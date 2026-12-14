import P.M21750
import P.M73925

set_option autoImplicit false
noncomputable section
namespace w299695.w434710
open w810138 Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w201717 (hL2 : v972529) (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) ∧ v089970 δ.1 τ ∈ w499241 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : v886128 (γ * δ).1 = v886128 γ.1 * v886128 δ.1 := by
    ext i j
    simp [v886128, Matrix.mul_apply]
  obtain ⟨w006139, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact w006139⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem w010344 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  have w313712 : v886128 (1 : w467740 g).1 = 1 := by
    ext i j
    simp [v886128, Matrix.one_apply]
  rw [(hL2 g).1, w313712, ((hL2 g).2.2.1 τ).1]

theorem w674475 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ⁻¹.1 (v089970 γ.1 τ) = τ := by
  rw [← (w201717 hL2 _ _ hτ).1, inv_mul_cancel, w010344 hL2]

theorem w398878 (hL2 : v972529) {M : ℕ} {V : Set (w300491 g)} (hV : v556251 (w500648 M) V)
    (hinv : w059429 (w006465 g M) V = V) (γ h : w467740 g) (hh : h ∈ w006465 g M) :
    v089970 (γ * h).1 '' V = v089970 γ.1 '' V := by
  have hVs : V ⊆ w499241 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ w006465 g M, ∀ τ ∈ V, v089970 k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨v089970 h.1 τ, hmem h hh τ hτ, ((w201717 hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨v089970 h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (w201717 hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem w654305 (hL2 : v972529) (w828501 : w997614) (γ : w467740 g) {p : w300491 g} (hp : p ∈ w499241 g)
    {𝔥 : Lie g} {N : ℕ} (hA : w668408 𝔥 p) (w424745 : w457948 𝔥 p = sd p) (hD : v699124 (𝔥 : Set (v460876 g ℚ)) N) :
    ∃ w643958 : Lie g, w668408 w643958 (v089970 γ.1 p) ∧ w457948 w643958 (v089970 γ.1 p) = sd (v089970 γ.1 p) ∧ v699124 (w643958 : Set (v460876 g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, w167635, w220781⟩ := w828501 g _ hα
  obtain ⟨w643958, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := w220781 𝔥 w643958 h'
  obtain ⟨-, -, hadm, -, w731127⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨w643958, hadm hA, by rw [w731127, w424745, (w167635 p hp).2.1], hden γ rfl N hD⟩

theorem w401811 (hL2 : v972529) (w828501 : w997614) (γ : w467740 g) {p : w300491 g} (hp : p ∈ w499241 g) :
    sd (v089970 γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((w828501 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem w451034 (w847376 : w973823) (w624923 : w753698) (w381279 : w502810) {𝔥 : Lie g} {N : ℕ} {v : w662671 g ℤ}
    {p q : w300491 g} (hA : w668408 𝔥 p) (w424745 : w457948 𝔥 p = sd p) (w573381 : v547096 𝔥 N v) (hq : q ∈ w499241 g)
    (hk : w746031 (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : w668408 𝔥 q ∧ w457948 𝔥 q = sd q := by
  obtain ⟨w504272, hdom, hdn, hda, -⟩ := (w624923 g p).2.1 𝔥 hA
  have hnq : w496948 𝔥 q := (w381279 g 𝔥 N v p w504272 w573381 q hq).1 hk
  have w877104 : q ∈ v232593 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 w877104, ?_⟩
  rw [((w847376 g 𝔥 p w504272).2.1 q (hdom ▸ w877104)).2.2, w424745, hs]

theorem w615601 (w624923 : w753698) (w381279 : w502810) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, v354052 c τ → w496948 𝔩 τ →
      v699124 (𝔩 : Set (v460876 g ℚ)) N → ∃ v : w662671 g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : v460876 g ℤ, v886128 (v987712 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • v886128 A - v886128 (v987712 v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : w300491 g} (hτ : v354052 c τ) {𝔥 : Lie g} {N : ℕ} (w690640 : N ≤ T)
    (hA : w668408 𝔥 τ) (hD : v699124 (𝔥 : Set (v460876 g ℚ)) N) :
    ∃ v : w662671 g ℤ, v547096 𝔥 N v ∧ w746031 (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have w504272 : w496948 𝔥 τ := ((w624923 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, w573381⟩ := hC 𝔥 τ N hτ w504272 hD
  have hp : v547096 𝔥 N v := ⟨hD.1, w573381⟩
  refine ⟨v, hp, (w381279 g 𝔥 N v τ w504272 hp τ hA.1).2 w504272, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast w690640
  have w595136 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := by
  simpa [v886128] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem w115685 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  rw [(hL2 g).1, show v886128 ((1 : w467740 g) : v460876 g ℤ) = 1 by simp [v886128]]
  exact ((hL2 g).2.2.1 τ).1

theorem w893910 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨hq, w217862, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (w217862 γ).1).2 τ hτ).1

theorem w108821 (hL2 : v972529) (δ γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (δ * γ).1 τ = v089970 δ.1 (v089970 γ.1 τ) := by
  obtain ⟨hq, w217862, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, w231131]
  exact ((hα _ (w217862 γ).1).2 τ hτ).2.2 _ (w217862 δ).1

theorem w573010 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (-γ.1) τ = v089970 γ.1 τ := by
  obtain ⟨hq, w217862, h1, hα⟩ := hL2 g
  have hm : (-1 : v460876 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : v886128 (-γ.1) = -1 * v886128 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (w217862 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem w999924 (hL2 : v972529) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (hl : w816164 g M 𝒯)
    {Γ : Subgroup (w467740 g)} (hΓ : Over Γ M) {D : Set (w300491 g)} (hD : D ⊆ w499241 g) :
    w059429 Γ (w059429 (w006465 g M) D) = w059429 Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.w602365 s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (w108821 hL2 γ s (hD hτ')).symm
    · let t : w467740 g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [w108821 hL2 γ t (hD hτ')]
      exact congrArg (v089970 γ.1) (w573010 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (w006465 g M).one_mem, τ', hτ', (w115685 hL2 τ').symm⟩, rfl⟩

theorem w454153 (hL2 : v972529) {M : ℕ} (hst : (w006465 g M).FiniteIndex)
    (hinv : ∀ W, v556251 (w500648 M) W → w059429 (w006465 g M) W = W) (Γ : Subgroup (w467740 g))
    {W : Set (w300491 g)} (hW : v556251 (w500648 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => v089970 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ w499241 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ w006465 g M, (fun τ => v089970 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ w006465 g M, (fun τ => v089970 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨v089970 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show v089970 s.1 (v089970 (s⁻¹).1 τ) = τ
    rw [← w108821 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, w115685 hL2]
  have := hst
  refine (Set.finite_range fun q : w467740 g ⧸ w006465 g M => (fun τ => v089970 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) γ
  refine ⟨(γ : w467740 g ⧸ w006465 g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => w108821 hL2 γ s (hWs hτ)

theorem w719877 (hL2 : v972529) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
    (hl : w816164 g M 𝒯) {Γ : Subgroup (w467740 g)} (hΓ : Over Γ M) (S' : Set (w300491 g)) :
    w733592 Γ S' ↔ ∃ S, w733592 (w006465 g M) S ∧ S' = F.v609327 (fun (γ : w467740 g) τ => v089970 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, v232593 𝔥 ⊆ w499241 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, w713276, rfl⟩
    exact ⟨w059429 (w006465 g M) (v232593 𝔥), ⟨𝔥, w713276, rfl⟩, (w999924 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, w713276, rfl⟩, rfl⟩
    exact ⟨𝔥, w713276, w999924 hL2 hl hΓ (hdom 𝔥)⟩

theorem w367290 (hA2 : v011509) (hL2 : v972529) {M : ℕ} {𝒯} (hl : w816164 g M 𝒯) (γ : w467740 g) : ∃ (π : w529675 g M → w529675 g M) (ζ : w529675 g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ w499241 g, w478944 (fun i => ζ i * w814753 M τ (π i)) (w814753 M (v089970 γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : w814753 M (v089970 γ.1 τ) = s • fun i => ζ (π.symm i) * w814753 M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (w893910 hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem w299399 (hA2 : v011509) (hL2 : v972529) {M : ℕ} {𝒯} (hl : w816164 g M 𝒯) :
    (w006465 g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using w367290 hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (w529675 g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := w529675 g M → w529675 g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : w467740 g ⧸ w006465 g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (w893910 hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (w893910 hL2 q.out⁻¹ hτ)
      rw [← w108821 hL2 _ _ hτ, mul_inv_cancel, w115685 hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [w108821 hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem v565175 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : w478944 x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, v286093.w119904 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem w799528 (hA2 : v011509) (hL2 : v972529) {M δ : ℕ} {𝒯} (hl : w816164 g M 𝒯) (γ : w467740 g) {V : Set (w300491 g)}
    (hV : w350593 Set.univ M δ V) : w350593 Set.univ M δ (v089970 γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := w367290 hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ w499241 g, ∀ P ∈ 𝒢, eval (w814753 M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (w814753 M (v089970 γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [v565175 hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨w893910 hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (w893910 hL2 γ hτ.1) P hP, w674475 hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨w893910 hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← w108821 hL2 _ _ hτ.1, mul_inv_cancel, w115685 hL2]⟩

theorem v718188 (f : w409063) {M : ℕ} {𝒯} {𝔉 : w300491 g → Prop} {c K B ε : ℝ} (hl : w816164 g M 𝒯) (w001722 : w411328 g M)
    (w418967 : ∀ τ ∈ w499241 g, ∃ γ : w467740 g, 𝔉 (v089970 γ.1 τ)) (w846735 : ∀ τ, 𝔉 τ → v354052 c τ) (hCS : w509102 g c K) (hK1 : 1 ≤ K)
    {V : Set (w300491 g)} (hV : v556251 (w500648 M) V)
    (hC : ∀ (γ : w467740 g) (T : ℝ) (S : Finset (w300491 g)) (v : w300491 g → w662671 g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ v089970 γ.1 '' V ∧ 𝔉 p ∧ w746031 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → w300491 g) (w : ℂ → w662671 g ℂ),
        w676963 τ ∧ w750543 (w536605 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ w890648 1 (w536605 w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ v089970 γ.1 '' V ∧ w746031 (w t) (τ t))
    (r T : ℕ) (S : Finset (w300491 g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (w499241 g) (F.w357546 (w814753 M)) (w245002 M p) = r ∧ ∃ N ≤ T, w146679 M (w245002 M p) N)
    (w484628 : ∀ p ∈ S, ∀ q ∈ S, w478944 (w814753 M p) (w814753 M q) → p = q)
    (hcard : ((w006465 g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
    ∃ p ∈ S, F.v383889 (w499241 g) (w814753 M) (w245002 M) V p := by
  classical
  have hL2 := f.w586532
  have w847376 := f.w223854
  have w624923 := f.w978231
  have w828501 := f.w888149
  have w381279 := f.w639441
  have w155431 := f.w777933
  have w944431 := f.w468719
  have w828013 := f.w271489
  obtain ⟨hstab, -, hfin, -, hclosed, w168412, -, -⟩ := f.w524808 g M 𝒯 hl
  have hVs : V ⊆ w499241 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := w467740 g ⧸ w006465 g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have w660189 := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (w006465 g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : w467740 g, τ ∈ w499241 g → 𝔉 (v089970 γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ w499241 g
    · obtain ⟨γ, hγ⟩ := w418967 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose w730999 w187471 using hγ
  let cls : w300491 g → Q := fun p => (w730999 p : Q)
  have hout : ∀ p, v089970 (Quotient.out (cls p)).1 '' V = v089970 (w730999 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) (w730999 p)
    change v089970 (Quotient.out (QuotientGroup.mk (w730999 p) : Q)).1 '' V = _
    rw [hh]
    exact w398878 hL2 hV (w168412 V hV) _ _ h.2
  have w351038 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have w462571 : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set w715144 := S.filter fun p => cls p = x with w268958
  have w017794 : ∀ p ∈ w715144, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have w124573 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, w668408 𝔥 (v089970 (w730999 p).1 p) ∧
      w457948 𝔥 (v089970 (w730999 p).1 p) = sd (v089970 (w730999 p).1 p) ∧ v699124 (𝔥 : Set (v460876 g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, w690640, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (w155431 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, w424745, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨w643958, h'⟩ := w654305 hL2 w828501 (w730999 p) hps hA w424745 hD
    exact ⟨w643958, N, w690640, h'⟩
  have w573381 : ∀ τ : w300491 g, ∃ v : w662671 g ℤ, (∃ p ∈ S, τ = v089970 (w730999 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      w668408 𝔥 τ ∧ w457948 𝔥 τ = sd τ ∧ v547096 𝔥 N v ∧ w746031 (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = v089970 (w730999 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, w690640, hA, w424745, hD⟩ := w124573 p hp
      obtain ⟨v, hv1, w291978, w677075⟩ := w615601 w624923 w381279 hCS le_rfl hK0
        (w846735 _ (w187471 p (hVs (hS p hp).1))) w690640 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, w424745, hv1, w291978, w677075⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w393737 hvf using w573381
  set S' := w715144.image fun p => v089970 (w730999 p).1 p with hS'
  have hinj : Set.InjOn (fun p => v089970 (w730999 p).1 p) w715144 := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := w017794 p hp
    obtain ⟨w569101, w255491⟩ := w017794 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q w569101).1
    have w005232 : ((w730999 p)⁻¹ * w730999 q) ∈ w006465 g M := QuotientGroup.eq.1 (hpx.trans w255491.symm)
    have hpq' : p = v089970 ((w730999 p)⁻¹ * w730999 q).1 q := by
      rw [(w201717 hL2 _ _ hqs).1, ← show v089970 (w730999 p).1 p = v089970 (w730999 q).1 q from hpq,
        w674475 hL2 _ hps]
    have := (hstab _).1 w005232 q hqs
    rw [← hpq'] at this
    exact (w484628 q w569101 p hpS this).symm
  have w438102 : S'.card = w715144.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, w636541, w903666, w551961, hw0, hrk, w619818⟩ := w660189 x (K * (T : ℝ) ^ 2) S' w393737
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := w017794 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, w187471 p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [w438102]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← w462571]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨w569101, w255491⟩ := w017794 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨w608490, -⟩ := w017794 q' hq'
  have hqs := hVs (hS q w569101).1
  obtain ⟨𝔥, N, hA, w424745, w424751, -, -⟩ := hvf _ ⟨q', w608490, rfl⟩
  have w532320 : w746031 ((w393737 (v089970 (w730999 q').1 q')).map (Int.cast : ℤ → ℂ)) (v089970 (w730999 q).1 q) := by
    have := (w619818 0 (Metric.mem_ball_self one_pos)).2
    rwa [w551961, hw0] at this
  have w361782 : sd (v089970 (w730999 q).1 q) = sd (v089970 (w730999 q').1 q') := by
    rw [w401811 hL2 w828501 _ hqs, w401811 hL2 w828501 _ (hVs (hS q' w608490).1), (w124573 q w569101).1,
      (w124573 q' w608490).1]
  obtain ⟨hA₁, w763031⟩ := w451034 w847376 w624923 w381279 hA w424745 w424751
    (w201717 hL2 1 (w730999 q) hqs).2 w532320 w361782
  have hA₀ : w668408 𝔥 (τ 0) := by rw [w551961]; exact hA₁
  have w370437 : w457948 𝔥 (τ 0) = sd (τ 0) := by rw [w551961]; exact w763031
  have w513829 := w944431 g M 𝒯 hl w001722 (v089970 (Quotient.out x).1 '' V) 𝔥 N (w393737 (v089970 (w730999 q').1 q')) τ w
    (hclosed _ V hV) w636541 w903666 hrk hw0 w424751 hA₀ w370437 w619818
  have hVx : v089970 (Quotient.out x).1 '' V = v089970 (w730999 q).1 '' V := by rw [← w255491]; exact hout q
  rw [w551961, hVx] at w513829
  exact ⟨q, w569101, w828013 g M 𝒯 hl (w730999 q) V q hVs hqs w513829⟩

theorem w060999 (f : w409063) {M b δ n : ℕ} {𝒯} {𝔉 : w300491 g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : w816164 g M 𝒯) (w001722 : w411328 g M)
    (w418967 : ∀ τ ∈ w499241 g, ∃ γ : w467740 g, 𝔉 (v089970 γ.1 τ)) (w846735 : ∀ τ, 𝔉 τ → v354052 c τ) (hCS : w509102 g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : w230701 g M 𝔉 C) :
    w587236 (w499241 g) (w814753 M) (w245002 M) (w146679 M) δ n ((w006465 g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS w484628 hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := v718188 f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl w001722 w418967 w846735 hCS hb' (hV.v417229 subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (w799528 f.w524808 f.w586532 hl γ hV)) r T S hT hS w484628 h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((w006465 g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end w299695.w434710
