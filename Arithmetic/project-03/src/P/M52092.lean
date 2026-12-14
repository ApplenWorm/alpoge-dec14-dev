import P.M46280
import P.M56965

namespace w595962

open Matrix w217432 w239205 w239205.T w123946 w242173.K w892023 w892023.J w892023.J.w672824 w357067 w357067.w664428
open w521204 (v381367 w757262 w582664)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : w870640} {e : w340002 →+* ℂ}

open CategoryTheory in
theorem w917216 [NumberField K] {A : w589644 K} {j : V (Fin g) →+ w632472 A e} (t : w062698 A Ω j) :
    ∃ φ : w217432.v050344 (e '' K) →* Module.End ℤ (w632472 A e), J.w950745 Ω j φ ∧
      (∀ σ P, (φ σ P).v207258 = v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ P.v207258) ∧ ∀ (σ : RingAut ℂ) (γ : v419327 K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → w682678 j φ B σ → w303205 j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := v790910.w300491.map A (i := algebraMap K w340002) e rfl
  have inj : Function.Injective io := v790910.w350878 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : w632472 A e} (q : n • y = 0) : ∃ P, io P = y :=
    v790910.w996960 (v790910.w491231 v490912) rfl z q
  have fx (σ : w217432.v050344 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : w217432.v050344 (e '' K) →* Module.End ℤ (w632472 A e) :=
    { toFun σ := (w391106 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => v790910.w300491.ext (by
        change v790910.w756521 (RingHom.id ℂ) ≫ P.v207258 = _
        simp [v790910.w756521])
      map_mul' σ τ := LinearMap.ext fun P => v790910.w300491.ext (by
        change v790910.w756521 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v207258 =
          v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 (τ.1 : ℂ →+* ℂ) ≫ P.v207258
        simp [v790910.w756521]) }
  have w733344 (σ : w217432.v050344 (e '' K)) (ν : v419327 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := v790910.w300491.ext (by
    change v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 e ≫ _ =
      v790910.w756521 e ≫ v790910.w756521 (ν.1 : w340002 →+* w340002) ≫ _
    rw [← Category.assoc, ← Category.assoc, v790910.v739701.w463656, v790910.v739701.w463656]
    congr 2
    exact RingHom.ext q)
  have ga : J.w950745 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.w069986 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := v790910.w253155 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := w488465 e (fx σ)
      rw [w733344 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.v650697 (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have w357546 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨w672824.v817048 w357546, by rw [← ha, ← ha']; exact w733344 _ γ hσ P⟩ ⟨w672824.v817048 w357546, by rw [← hb, ← hb']; exact w733344 _ γ hσ Q⟩

theorem w456721 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ w200342} {c : w200342} {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : w403993 r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ, R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine w200342.v439727 (((isUnit_transpose _).2 hr).mul_left_cancel (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → w200342) = 16 • E.map (↑) from map_nsmul (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem w388238 {A : w807688.w589644 K} {F : w683817 A e g} {χ E} (hχ : w063272 χ)
    (inv : ∀ s, w403993 (F.law s) (χ s) E E) {j : V (Fin g) →+ w632472 (w321856 A) e} {φ} (ga : J.w950745 Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : v419327 K) B, (∀ z, σ (e z) = e (γ.1 z)) → w682678 j φ B σ →
      w303205 j γ σ fun a b => B a b) {T : (v589840 g → ℝ) →ₗ[ℝ] V (Fin g)} (w069986 : Function.Surjective T)
    (w415066 : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : v589840 g → ℤ, j (T fun i => m i) = 0)
    (hsym : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : w217432.v050344 (e '' K)) :
    ∃ G, w750543 Ω 1 G ∧ (∀ l, j l = 0 → v159054 1 (16 • l) G = G) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 → φ σ (j a) = j (U a) ∧
        σ.1 (w385834 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have w357546 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := w488465 e w357546
  obtain ⟨B, G, int, w499379, law⟩ := w672824.conj ga w357546
  have pair := key σ.1 s B hσ (w672824.w017650 w357546 int fun n n0 => (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : v589840 g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have w118672 : of D = 16 • E := w456721 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (w231453 (s := ⟨s.1, s.2⟩) hχ hσ w415066 hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * sym a b := by
    obtain ⟨x, rfl⟩ := w069986 a
    obtain ⟨y, rfl⟩ := w069986 b
    rw [hD, hsym, w118672, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (w499379 eq).1, (w499379 eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem w683817.w575774 [NumberField K] {A : w807688.w589644 K} (F : w683817 A e g) {χ E k}
    (hχ : w063272 χ) (hE : w223412 F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, w403993 (F.law s) (χ s) E E) : ∃ X : v748001 g k _ _, F.v372544 X := by
  obtain ⟨Ω, N, C, w976298, hN, hP, hC⟩ := w756920 F.w154870 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (v589840 g) (v589840 g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have w835966 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := w976298.w867373
  let T : (v589840 g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ w443008 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, w443008]
    congr 3 <;> exact funext fun i => by simp [T, w040329, mulVec, dotProduct]
  have w119982 (m : v589840 g → ℤ) : T (fun i => m i) = w502884 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, w502884, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ w632472 (w321856 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ w443008 Ω a) := by rw [← hper]; rfl
  have w415066 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : v589840 g → ℤ) : j (T fun i => m i) = 0 := (w415066 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : w062698 (w321856 A) Ω j := ⟨F.dim_eq, w976298, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact w118873.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (w119982 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 w835966, fun l hl => by
      obtain ⟨l, rfl⟩ := w118873.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [w119982, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show w502884 _ = C.det • w502884 l by
        ext <;> simp [w502884], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, hN, hj⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have w069986 : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 w835966)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := w917216 t
  have exp (l) : j (k • w502884 l) = 0 := by
    obtain ⟨E', w745764⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero w835966).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, w745764, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [w119982, mulVec_mulVec, q, smul_mulVec, one_mulVec, show w502884 _ = k • w502884 l by ext <;> simp [w502884]] at this
  have w930249 := w388238 hχ inv ga key w069986 w415066 zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, w976298, k₀, t.w069986, fun a z => w118873.1 (t.ker.1 z), exp, w930249⟩, ⟨N, hN, hj⟩, mor⟩

end w595962
