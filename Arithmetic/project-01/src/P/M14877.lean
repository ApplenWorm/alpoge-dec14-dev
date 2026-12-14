import P.M17601
import P.M14847
import P.M94952

noncomputable section
namespace w439130.w611278.Dual
namespace w812402
open WeierstrassCurve.Projective w217432

variable {K : w870640}

def w073658 (g : v419327 K) : w340002 →ₐ[K] w340002 :=
  { (g.1 : w340002 →+* w340002) with commutes' := fun r => g.2 _ r.2 }

theorem w058153 (g : v419327 K) : Function.Injective (w073658 g) := fun _ _ h => g.1.injective h

theorem v986267 (g : v419327 K) {v w : Fin 3 → w340002} (h : v ≈ w) : w073658 g ∘ v ≈ w073658 g ∘ w := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (w073658 g : w340002 →* w340002) u, ?_⟩
  subst hu
  ext i
  simp [Units.smul_def]

theorem w310208 {p : MvPolynomial (Fin 3) w340002} {d : ℕ} (hp : p.IsHomogeneous d) (c : w340002)
    (v : Fin 3 → w340002) : MvPolynomial.eval (c • v) p = c ^ d * MvPolynomial.eval v p :=
  w123946.w670572 (RingHom.id w340002) hp c v

theorem w101491 {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R) :
    W.polynomial.IsHomogeneous 3 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X (R := R) (i := i)
  have hC : ∀ a : R, (MvPolynomial.C a : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    fun a => MvPolynomial.isHomogeneous_C (σ := Fin 3) (r := a)
  have h3 : ∀ {p : MvPolynomial (Fin 3) R} {n : ℕ}, p.IsHomogeneous n → n = 3 → p.IsHomogeneous 3 :=
    fun h e => e ▸ h
  rw [WeierstrassCurve.Projective.polynomial]
  refine ((((h3 (((hX 1).pow 2).mul (hX 2)) rfl).add (h3 ((((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 1)).mul ((hX 2).pow 2)) rfl)).sub ?_)
  exact (((h3 ((hX 0).pow 3) rfl).add (h3 (((hC _).mul ((hX 0).pow 2)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 0)).mul ((hX 2).pow 2)) rfl)).add (h3 ((hC _).mul ((hX 2).pow 3)) rfl)

variable {W : WeierstrassCurve.Projective K}

theorem w154882 (P : (W.baseChange w340002).Point) : (W.baseChange w340002).Nonsingular P.point.out := by
  have h := P.nonsingular
  rw [← Quotient.out_eq P.point, nonsingularLift_iff] at h
  exact h

theorem w052125 (P : (W.baseChange w340002).Point) : P.point.out ≠ 0 := by
  intro h
  have hn := (w154882 P).2
  rw [h, eval_polynomialX, eval_polynomialY, eval_polynomialZ] at hn
  simp at hn

theorem w957464 (g : v419327 K) (P : (W.baseChange w340002).Point) :
    (W.baseChange w340002).Nonsingular (w073658 g ∘ P.point.out) :=
  (baseChange_nonsingular W (w058153 g) _).2 (w154882 P)

instance : SMul (v419327 K) (W.baseChange w340002).Point where
  smul g P := ⟨(nonsingularLift_iff _).2 (w957464 g P)⟩

theorem w179479 (g : v419327 K) (P : (W.baseChange w340002).Point) :
    (g • P).point = ⟦w073658 g ∘ P.point.out⟧ := rfl

theorem w186165 (g : v419327 K) (P : (W.baseChange w340002).Point) {v : Fin 3 → w340002} (w573381 : P.point = ⟦v⟧) :
    (g • P).point = ⟦w073658 g ∘ v⟧ := by
  rw [w179479]
  refine Quotient.sound (v986267 g ?_)
  have h := Quotient.mk_out (s := MulAction.orbitRel w340002ˣ (Fin 3 → w340002)) v
  rw [← w573381] at h
  exact h

theorem w110528 (g : v419327 K) (P : (W.baseChange w340002).Point) :
    (g • P).point.out ≈ w073658 g ∘ P.point.out :=
  Quotient.mk_out (s := MulAction.orbitRel w340002ˣ (Fin 3 → w340002)) _

theorem w029728 (P Q : (W.baseChange w340002).Point) :
    (P + Q).point = ⟦(W.baseChange w340002).add P.point.out Q.point.out⟧ := by
  rw [WeierstrassCurve.Projective.Point.add_point, ← addMap_eq, Quotient.out_eq, Quotient.out_eq]

instance : DistribMulAction (v419327 K) (W.baseChange w340002).Point where
  one_smul P := by
    ext1
    exact Quotient.out_eq P.point
  mul_smul g h P := by
    ext1
    rw [w179479, w186165 g (h • P) (w179479 h P)]
    rfl
  smul_zero g := by
    ext1
    rw [w186165 g 0 WeierstrassCurve.Projective.Point.zero_point,
      WeierstrassCurve.Projective.Point.zero_point]
    congr 1
    ext i
    fin_cases i <;> simp
  smul_add g P Q := by
    ext1
    rw [w186165 g (P + Q) (w029728 P Q),
      ← baseChange_add (w073658 g) (w154882 P) (w154882 Q), w029728]
    exact Quotient.sound (add_equiv (Setoid.symm (w110528 g P)) (Setoid.symm (w110528 g Q)))

theorem w660795 {σ : Type} {f p : MvPolynomial σ K} (hf : f ≠ 0)
    (h : MvPolynomial.map (algebraMap K w340002) f ∣ MvPolynomial.map (algebraMap K w340002) p) : f ∣ p := by
  obtain ⟨Q, hQ⟩ := h
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) (algebraMap K w340002)) :=
    MvPolynomial.map_injective (f := algebraMap K w340002) (algebraMap K w340002).injective
  have hf' : MvPolynomial.map (algebraMap K w340002) f ≠ 0 := fun h0 => hf (hinj (h0.trans (map_zero _).symm))
  have hfix : ∀ m, Q.coeff m ∈ K := by
    intro m
    have := v790910.w171972.w196243 ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    let g : v419327 K := ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    have hc : (w073658 g : w340002 →+* w340002).comp (algebraMap K w340002) = algebraMap K w340002 :=
      RingHom.ext fun r => (w073658 g).commutes r
    have e := congrArg (MvPolynomial.map (w073658 g : w340002 →+* w340002)) hQ
    rw [map_mul, MvPolynomial.map_map, MvPolynomial.map_map, hc] at e
    have hQ' : MvPolynomial.map (w073658 g : w340002 →+* w340002) Q = Q := mul_left_cancel₀ hf' (e.symm.trans hQ)
    have := congrArg (fun P => P.coeff m) hQ'
    simp only [MvPolynomial.coeff_map] at this
    exact this
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m ⟨Q.coeff m, hfix m⟩, hinj ?_⟩
  rw [hQ, map_mul, map_sum]
  simp only [MvPolynomial.map_monomial]
  congr 1
  exact (MvPolynomial.support_sum_monomial_coeff Q).symm

theorem w888291 (hsmooth : ∀ y : Fin 3 → w340002, y ≠ 0 → (W.baseChange w340002).Equation y →
    (W.baseChange w340002).Nonsingular y) (y : Fin 3 → w340002) (hy : (W.baseChange w340002).Equation y) :
    ∃ (a : (W.baseChange w340002).Point) (c : w340002), y = c • a.point.out := by
  by_cases w253539 : y = 0
  · exact ⟨0, 0, by rw [w253539, zero_smul]⟩
  obtain ⟨u, hu⟩ := Quotient.mk_out (s := MulAction.orbitRel w340002ˣ (Fin 3 → w340002)) y
  change u • y = _ at hu
  refine ⟨⟨(nonsingularLift_iff y).2 (hsmooth y w253539 hy)⟩, ((u⁻¹ : w340002ˣ) : w340002), ?_⟩
  show y = ((u⁻¹ : w340002ˣ) : w340002) • (⟦y⟧ : PointClass w340002).out
  rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

theorem w356303 (P : (W.baseChange w340002).Point) (c : w340002) :
    MvPolynomial.eval (c • P.point.out) (W.baseChange w340002).polynomial = 0 := by
  rw [w310208 (w101491 _), (w154882 P).1, mul_zero]

theorem w312536 (hprime : Prime (W.baseChange w340002).polynomial)
    (w307406 : ∀ p : MvPolynomial (Fin 3) w340002, (∀ y, (W.baseChange w340002).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange w340002).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → w340002, y ≠ 0 → (W.baseChange w340002).Equation y → (W.baseChange w340002).Nonsingular y) :
    w123946.v973323 K fun P : (W.baseChange w340002).Point => P.point.out where
  nonempty := ⟨0⟩
  ne a := w052125 a
  inj a b c h := by
    have h' : a.point.out = c • b.point.out := h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact w052125 a (by rw [h', zero_smul])
    ext1
    rw [← Quotient.out_eq a.point, ← Quotient.out_eq b.point]
    refine Quotient.sound ⟨Units.mk0 c c0, ?_⟩
    show Units.mk0 c c0 • b.point.out = a.point.out
    rw [Units.smul_def, Units.val_mk0, ← h']
  smul g a := by
    obtain ⟨u, hu⟩ := w110528 g a
    change u • _ = _ at hu
    refine ⟨((u⁻¹ : w340002ˣ) : w340002), ?_⟩
    show w073658 g ∘ a.point.out = ((u⁻¹ : w340002ˣ) : w340002) • (g • a).point.out
    rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  closed y _ h := w888291 hsmooth y (h _ fun a c => w356303 a c)
  w403806 p q h := by
    have hd : (W.baseChange w340002).polynomial ∣ p * q := w307406 _ fun y hy => by
      obtain ⟨a, c, rfl⟩ := w888291 hsmooth y hy
      exact h a c
    refine (hprime.dvd_or_dvd hd).imp (fun ⟨r, hr⟩ a c => ?_) fun ⟨r, hr⟩ a c => ?_
    · rw [hr, map_mul, w356303, zero_mul]
    · rw [hr, map_mul, w356303, zero_mul]

theorem w194873 (A : w589644 K) (θ : v790910.w207321 A ≃+ (W.baseChange w340002).Point)
    (w098009 : Nat.card {P : (W.baseChange w340002).Point // 2 • P = 0} = 4) : v790910.dim A = 1 := by
  have h2 := (w123946.v490912 K A 2 two_ne_zero).2
  have hcard : Nat.card (nsmulAddMonoidHom (α := v790910.w207321 A) 2).ker =
      Nat.card {P : (W.baseChange w340002).Point // 2 • P = 0} := by
    refine Nat.card_congr (θ.toEquiv.subtypeEquiv fun P => ?_)
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    change 2 • P = 0 ↔ 2 • θ P = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  rw [h2, w098009] at hcard
  have w209487 : 2 ^ (2 * v790910.dim A) = 2 ^ 2 := by rw [hcard]; norm_num
  have := Nat.pow_right_injective (le_refl 2) w209487
  omega

theorem w256399 (hprime : Prime (W.baseChange w340002).polynomial)
    (w307406 : ∀ p : MvPolynomial (Fin 3) w340002, (∀ y, (W.baseChange w340002).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange w340002).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → w340002, y ≠ 0 → (W.baseChange w340002).Equation y → (W.baseChange w340002).Nonsingular y)
    {R : Type} [CommRing R] (e : K →+* R) (y : Fin 3 → R) :
    (∀ (p : MvPolynomial (Fin 3) K) d, p.IsHomogeneous d →
      (∀ a : (W.baseChange w340002).Point, MvPolynomial.eval₂ (algebraMap K w340002) a.point.out p = 0) →
        MvPolynomial.eval₂ e y p = 0) ↔ MvPolynomial.eval₂ e y W.polynomial = 0 := by
  have w724196 : (W.baseChange w340002).polynomial = MvPolynomial.map (algebraMap K w340002) W.polynomial :=
    map_polynomial W (algebraMap K w340002)
  constructor
  · intro h
    refine h _ 3 (w101491 W) fun a => ?_
    rw [← MvPolynomial.eval_map, ← w724196]
    exact (w154882 a).1
  · intro h p d hp hp0
    have w428092 : (W.baseChange w340002).polynomial ∣ MvPolynomial.map (algebraMap K w340002) p :=
      w307406 _ fun y' hy' => by
        obtain ⟨a, c', rfl⟩ := w888291 hsmooth y' hy'
        rw [MvPolynomial.eval_map, w123946.w670572 _ hp, hp0, mul_zero]
    have w547309 : W.polynomial ≠ 0 := fun h0 => hprime.ne_zero (by rw [w724196, h0, map_zero])
    rw [w724196] at w428092
    obtain ⟨q, rfl⟩ := w660795 w547309 w428092
    rw [MvPolynomial.eval₂_mul, h, zero_mul]

end w812402

open w812402 w217432 in
theorem w470077 : w812402 := by
  intro w947525 w547959 K _ W _
  haveI : (W.baseChange w340002).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K w340002)).IsElliptic
  obtain ⟨hprime, w307406, hsmooth, w098009⟩ := w547959 (W.baseChange w340002)
  obtain ⟨A, c, θ, -, -, hA⟩ :=
    (w312536 hprime w307406 hsmooth).v960740
      (w947525 (W.baseChange w340002) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, w194873 A θ w098009, fun R _ e y hy =>
    (hA R e y hy).trans (w256399 hprime w307406 hsmooth e y)⟩

end w439130.w611278.Dual
