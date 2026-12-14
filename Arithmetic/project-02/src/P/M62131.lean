import P.M25363
import P.M97574
import P.M91796
import P.M74813

section

open w403962.w864268 w403962.v724242 w403962.w393261 w403962.v227629 w403962.w732699
namespace w595962

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : w982096} {e : w456366 →+* ℂ}

open CategoryTheory in
theorem w917216 [NumberField K] {A : w667230 K}
    {j : w340506 (Fin g) →+ w552837.w967473 A e} (t : w552837.w567798 A Ω j) :
    ∃ φ : w581640 (e '' K) →* Module.End ℤ (w552837.w967473 A e),
      v935882.w433223 Ω j φ ∧
      (∀ σ P, (φ σ P).v036027 = w894328 (σ.1 : ℂ →+* ℂ) ≫ P.v036027) ∧
        ∀ (σ : RingAut ℂ) (γ : w558530 K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → v935882.w870610 j φ B σ →
          w303205 j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := w765524.w560990 A (i := algebraMap K w456366) e rfl
  have inj : Function.Injective io := w973172 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : w552837.w967473 A e} (q : n • y = 0) : ∃ P, io P = y :=
    w653375
      (w358375 w600479) rfl z q
  have fx (σ : w581640 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : w581640 (e '' K) →* Module.End ℤ (w552837.w967473 A e) :=
    { toFun σ := (w552837.w615280 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => w765524.ext (by
        change w894328 (RingHom.id ℂ) ≫ P.v036027 = _
        simp [w894328])
      map_mul' σ τ := LinearMap.ext fun P => w765524.ext (by
        change w894328 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v036027 =
          w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 (τ.1 : ℂ →+* ℂ) ≫ P.v036027
        simp [w894328]) }
  have w733344 (σ : w581640 (e '' K)) (ν : w558530 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := w765524.ext (by
    change w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 e ≫ _ =
      w894328 e ≫ w894328 (ν.1 : w456366 →+* w456366) ≫ _
    rw [← Category.assoc, ← Category.assoc, w261056, w261056]
    congr 2
    exact RingHom.ext q)
  have ga : v935882.w433223 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := w865296 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := w220579 e (fx σ)
      rw [w733344 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.w000105 (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have w357546 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨v935882.w540858 w357546, by
        rw [← ha, ← ha']; exact w733344 _ γ hσ P⟩ ⟨v935882.w540858 w357546, by
          rw [← hb, ← hb']; exact w733344 _ γ hσ Q⟩

theorem w456721 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ w200342} {c : w200342}
    {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : w403993 r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ,
      R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine w200342.v439727 (((isUnit_transpose _).2 hr).mul_left_cancel
    (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → w200342) = 16 • E.map (↑) from map_nsmul
    (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem w388238 {A : w440208 K} {F : w683817 A e g} {χ E}
    (hχ : w063272 χ)
    (inv : ∀ s, w403993 (F.law s) (χ s) E E) {j : w340506 (Fin g) →+ w552837.w967473
      (w552837.w209709 A) e} {φ} (ga : v935882.w433223 Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : w558530 K) B, (∀ z, σ (e z) = e (γ.1 z)) →
      v935882.w870610 j φ B σ →
      w303205 j γ σ fun a b => B a b) {T : (v589840 g → ℝ) →ₗ[ℝ] w340506 (Fin g)}
        (w069986 : Function.Surjective T)
    (w415066 : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : v589840 g → ℤ,
      j (T fun i => m i) = 0)
    (hsym : ∀ x y, w040172 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : w581640 (e '' K)) :
    ∃ G, w547856 Ω 1 G ∧ (∀ l, j l = 0 → w360844 1 (16 • l) G = G) ∧ ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        φ σ (j a) = j (U a) ∧
        σ.1 (w498431 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (w244397 (16 * w040172 a b)) = w244397 (16 * w040172
            (U a) (U b)) := by
  have w357546 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := w220579 e w357546
  obtain ⟨B, G, int, w499379, law⟩ := v935882.w355667 ga w357546
  have pair := key σ.1 s B hσ (v935882.w264080 w357546 int fun n n0 =>
    (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
      toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : v589840 g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have w118672 : of D = 16 • E := w456721 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (w231453 (s := ⟨s.1, s.2⟩) hχ hσ w415066 hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * w040172 a b := by
    obtain ⟨x, rfl⟩ := w069986 a
    obtain ⟨y, rfl⟩ := w069986 b
    rw [hD, hsym, w118672, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (w499379 eq).1, (w499379 eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem w683817.w575774 [NumberField K] {A : w440208 K} (F : w683817 A e g)
    {χ E k}
    (hχ : w063272 χ) (hE : w223412 F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, w403993 (F.law s) (χ s) E E) : ∃ X : v748001 g k _ _, F.v372544 X := by
  obtain ⟨Ω, N, C, w976298, hN, hP, hC⟩ := w756920 F.w154870 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (v589840 g) (v589840 g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have w835966 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := w976298.w643088
  let T : (v589840 g → ℝ) →ₗ[ℝ] w340506 (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ w635763 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, w635763]
    congr 3 <;> exact funext fun i => by simp [T, w903786, mulVec, dotProduct]
  have w119982 (m : v589840 g → ℤ) :
    T (fun i => m i) = w099752 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, w099752, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : w340506 (Fin g) →+ w552837.w967473 (w552837.w209709 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ w635763 Ω a) := by rw [← hper]; rfl
  have w415066 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : v589840 g → ℤ) : j (T fun i => m i) = 0 := (w415066 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : w552837.w567798 (w552837.w209709 A) Ω j := ⟨F.dim_eq, w976298, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact w467943.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (w119982 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 w835966, fun l hl => by
      obtain ⟨l, rfl⟩ := w467943.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [w119982, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show w099752 _ = C.det • w099752 l by
        ext <;> simp [w099752], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, hN, hj⟩
  have hsym (x y) : w040172 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, w040172, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have w069986 : Function.Surjective T :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 w835966)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := w917216 t
  have exp (l) : j (k • w099752 l) = 0 := by
    obtain ⟨E', w745764⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero w835966).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, w745764, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [w119982, mulVec_mulVec, q, smul_mulVec, one_mulVec,
      show w099752 _ = k • w099752 l by ext <;> simp [w099752]] at this
  have w930249 := w388238 hχ inv ga key w069986 w415066 zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, w976298, k₀, t.surjective, fun a z => w467943.1 (t.ker.1 z), exp,
    w930249⟩, ⟨N, hN, hj⟩, mor⟩

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v050459 w403962.v227629 w403962.w738372
    w403962.w732699 w403962.w814108
namespace w595962

open Matrix Module NumberField Height

theorem w589780 {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ}
    (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, w623600 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x,
        σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := w016181 hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl,
    (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((w439130.w060234.w677230 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_,
      fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem w746667 (e : w456366 →+* ℂ) (σ : RingAut ℂ) :
    ∃ γ : RingAut w456366, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ w456366 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ w456366 := IsAlgClosure.normal ℚ w456366
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal w456366).toRingEquiv, τ.restrictNormal_commutes w456366⟩

variable {K : w982096} {A : w440208 K} {e : w456366 →+* ℂ} {g k N M : ℕ}

theorem w683817.w838677 (F : w683817 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : w620177 A, N • P = 0 ∧ w511088.w560990 A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.w930496.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_,
    (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.w151986 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : v589840 g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem w683817.w945790 [NumberField K] (F : w683817 A e g) {X : v748001 g k _ _}
    (c : F.v372544 X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : w745039 K) (E : w758628 w), n < E.p → w145920 A w) :
    ∃ (L : w982096) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (w814108.w352827 D * (n * n.factorial + n + 1)) ∧
        ∀ σ : w523151 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := w693972 w600479
    (w552837.w209709 A) N₀
  obtain ⟨L, _, -, deg, fix⟩ :=
    w814108.w235671 (DistribMulAction.toAddMonoidEnd (w558530 K)
    (w316265 (w552837.w209709 A))) fin
    ((w600479 _ (w552837.w209709 A) _ N₀).2.le.trans
      (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (w309365 fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := w455671 K n
  refine ⟨L, ‹_›, deg, w146794 hK size (w825794 deg S fun w hw hf γ i =>
    (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.w838677 N₀ hy
  obtain ⟨γ, hγ⟩ := w746667 e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : w115993 K) • P =
    P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine w511088.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (w134788 e) P.v036027) =
    CategoryTheory.CategoryStruct.comp (w134788 e)
      (CategoryTheory.CategoryStruct.comp (w134788 (γ : w456366 →+* w456366))
        P.v036027)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : w456366 →+* w456366) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem v748001.w108757 {C : Type} [AddCommGroup C] {Γ} (X : v748001 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.v414582 b x = 0 ∨ ∃ (n : ℤ) (r : v892385 (Fin g) M),
      X.v414582 b x = w244397 (1 / M ^ 2) ^ n * w071700 M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = v422919 M l := by
    rw [v422919, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold v748001.v414582
  split_ifs
  · exact .inr (w944069 X.w499241 _ b ▸ w480518 X.w499241 M₀ d l b)
  · exact .inl rfl

theorem v748001.w777464 {C : Type} [AddCommGroup C] {Γ} (X : v748001 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : w644027 g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (w071700 M X.Ω b₀)⁻¹ * X.v414582 a x = z.i y ∧
      logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, w568087, hκ⟩ := z.w799957
  rw [eq] at hκ
  rcases X.w108757 M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← w262027,
      w205253 (t := 0) 1 (by push_cast; field_simp; ring), w922061])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ w568087, mul_left_comm,
      inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (w747388 _ _ _)

theorem v748001.w199899 {C : Type} [AddCommGroup C] {Γ} (X : v748001 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {c ε θ} (w457948 : w246677 e X.Ω c ε θ) {b₀} (n₀ : w071700 M X.Ω b₀ ≠ 0) (a) {m : ℕ}
      (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((w071700 M X.Ω b₀)⁻¹ • X.v414582 a) x) := by
  have alg (y : w456366) : IsAlgebraic ℚ (e y) :=
    ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have w456816 (j : ℕ) (r : v892385 (Fin g) j) : w071700 j X.Ω r = c * e (θ (w560311 r)) :=
    .trans (congrArg (w498431 X.Ω) (by
      ext <;> simp [w680086, w940000,
        w560311])) (w457948.w456816 (w560311 r))
  have root (j : ℕ) : w244397 (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) :=
    ((w457948.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.w108757 (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [w456816] at n₀
  rw [v, w456816 M, w456816 (M * m), root, mul_left_comm, inv_mul_eq_div,
    mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

end w595962

end
