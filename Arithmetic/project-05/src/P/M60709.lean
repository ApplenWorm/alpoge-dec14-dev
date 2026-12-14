import P.M70888
import P.M06581
import P.M20217
import P.M09875

section

open w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open Matrix

variable {K : w158202} [NumberField K] {A B : w440208 K} {e : w687479 →+* ℂ}
    {g q k m m' : ℕ} {F : w683817 A e g}
  {F' : w683817 B e g} {Y : w051455 g q m (w511088 A (e.comp (algebraMap K w687479)))
    (w523151 (e '' K))}
  {Y' : w051455 g q m' (w511088 B (e.comp (algebraMap K w687479))) (w523151 (e '' K))}

omit [NumberField K] in
private theorem w683817.w528823.w683870 (h : F.w528823 Y) {σ : w523151 (e '' K)}
    {s : w115993 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : w620177 A) :
      Y.action σ (w511088.w560990 A e rfl P) = w511088.w560990 A e rfl (s • P) := by
  refine w511088.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (w134788 e) P.v036027) =
    CategoryTheory.CategoryStruct.comp (w134788 e) (CategoryTheory.CategoryStruct.comp
      (w134788 (s.1 : w687479 →+* w687479)) P.v036027)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : w687479 →+* w687479) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z =>
    (hs z).symm]

private theorem w350576 {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem w683817.w528823.w563291 (h : F.w528823 Y) (h' : F'.w528823 Y')
    {U : w340506 (Fin g) ≃ₗ[ℝ] w340506 (Fin g)}
    (u : Y.w920197 Y' U) (u' : Y'.w920197 Y U.symm) : w926949 A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.w499241.w643088
  obtain ⟨P', hP'⟩ := Y'.cover.w499241.w643088
  obtain ⟨T, hT⟩ := u.linear
  have w069986 (z) : ∃ a, N *ᵥ w635763 Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) :
    toLin' (N' * T * N⁻¹) (N *ᵥ w635763 Y.cover.Ω a) = N' *ᵥ w635763 Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, w350576 hN, ← mulVec_mulVec, ← hT,
      LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := w069986 z
    obtain ⟨b, rfl⟩ := w069986 w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, w350576 hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine w842965.w563291 F F' (.ofInjectiveEndo _ inj) (fun z =>
    ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := w069986 z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := w069986 z
    obtain ⟨b, rfl⟩ := w069986 w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := w723346 e s.1
    let τ : w523151 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.w683870 (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.w683870 (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (v589840 g → ℝ) ≃ₗ[ℝ] w340506 (Fin g)}
    {E E' a : Matrix (v589840 g) (v589840 g) ℤ}
  {U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)}

omit [NumberField K] in
private theorem w683817.w232148.w545368 (form : F.w232148 Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ w635763 Y.cover.Ω x)) {x : v589840 g →
      ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : v589840 g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.w154870.2.1 (by simpa using hc)⟩

theorem w683817.w528823.w126995 (h : F.w528823 Y) (h' : F'.w528823 Y') (w865784 : N.det ≠ 0)
    (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ w635763 Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ w635763 Y'.cover.Ω x))
      (form : F.w232148 Y.cover.Ω N T E)
    (w628307 : F'.w232148 Y'.cover.Ω N' T' E') (linear : v551114 F.complex F'.complex a)
    (conjugate : ∀ s, w290905 (F.law s) (F'.law s) a a) (hU : ∀ x,
      U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.w920197 Y' U := by
  have kernel (v) (w573381 : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.w545368 map w573381
    rw [hU, map', w628307.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ w573381 hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (w072622 F.w154870 F'.w154870).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM,
      ← w350576 hN' (w635763 _ _), hU,
      w628307.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.w546581 F' linear
  have point (c : v589840 g → ℚ) :
    Y.cover.map (T fun i => c i) = w511088.w560990 A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : v589840 g → ℚ) :
    Y'.cover.map (U (T fun i => c i)) = w511088.w560990 B e rfl (φ (F.torsion c)) := by
    rw [hU, map', w628307.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := w746667 e σ.1
  let s : w115993 K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at w573381
  obtain ⟨c, hc⟩ := form.w545368 map w573381
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i =>
    (c i : ZMod n)) i)
  have law := (F.w151986 s n c c').2 (funext hc').symm
  rw [point, h.w683870 hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.w683870 hs, (w683817.w951574 hφ hφ s).1 (conjugate s) n c, law,
    ← point', this]

omit [NumberField K] in
theorem w051455.w920197.w134859 (u : Y.w920197 Y' U) (w865784 : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ w635763 Y.cover.Ω x))
      (form : F.w232148 Y.cover.Ω N T E)
    (w628307 : F'.w232148 Y'.cover.Ω N' T' E') (hE : w223412 F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.w581457 Y' (4 ^ H) (Y.v076777 Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, w976298, hM, second⟩ := F.w868534 (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt,
        transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by
        norm_num))))).add_posSemidef small)
  refine u.w400535 (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) w976298 (fun v =>
    ?_) (fun v w573381 => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, w350576 hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.w545368 map w573381
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, w628307.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec,
      dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose,
        smul_eq_mul]
    ring

end w595962

end

section

open w403962.v724242
namespace w595962

open Matrix

theorem w838412.w012522.w563291 {K : w158202} {g k m : ℕ} {c : w838412 g k m}
    {A B : w440208 K}
    (h : c.w012522 A) (h' : c.w012522 B) : w926949 A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  w297701 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem w247456 : w710810 := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' w253013 w746456 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := w253013.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.w195284 w253013 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.w195284 w746456 he
  obtain ⟨U, u, u'⟩ := (link.w465498 v w253013.dvd t t').w867373 (by
    convert link.symm.w465498 v' w253013.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ =>
      ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.w206666 (s.w563291 s' u u')).w206666 (a.w563291 a₀)).w563291 b

theorem w350811.w572609 {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : w350811 β H) :
    w073910 β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg w739387 hg good v v' w253013 w746456 a b iso
  obtain ⟨e, -, -, he, -⟩ := w253013.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.w195284 w253013 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.w195284 w746456 he
  obtain ⟨χ, hχ⟩ := w993061 K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.w789526 Y.cover hN map
  obtain ⟨T', E', w628307, w745764⟩ := F'.w789526 Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, w582571⟩ :=
    h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), w739387⟩ (fun w D lt =>
      (a₀.w563291 a).w916235 (good.2 w D lt)) B₀ F' χ E E' hχ hE w745764
    (s.w374067 map form hχ) (s'.w374067 map' w628307 hχ)
    (((b.w206666 iso).w206666 (a₀.w563291 a)).w563291 b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (v589840 g) (v589840 g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (v589840 g) (v589840 g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (v589840 g) (v589840 g) S}
    (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p,
      ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.w126995 s' hN hN' map map' form w628307 linear conjugate hU
  have u' := s'.w126995 s hN' hN map' map w628307 form (swap linear) (fun γ =>
    (swap (conjugate γ).symm).symm) hU'
  refine w838412.w085877 v v' (((dvd_mul_right q q).mul_right _).trans w253013.dvd) t t' u
    u'
    (u.w134859 hN map form w628307 hE w745764.alternating hU small)
    (u'.w134859 hN' map' w628307 form w745764 hE.alternating hU' ?_)
  convert w582571.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear,
    transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul,
      Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end w595962

end
