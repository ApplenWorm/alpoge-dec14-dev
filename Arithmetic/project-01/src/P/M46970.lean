module
public import P.M16101

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w273462
open MvPolynomial w439130.V.w618655 Matrix TrivSqZeroExt

section Laws
variable {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g) {S S' : Type} [CommRing S] [CommRing S']

theorem v713420 {σ : Type} (h : S →+* S') (x : σ → S) (P : MvPolynomial σ ℤ) :
    aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w409687 (h : S →+* S') (x v : 𝒞.θ ⊕ 𝒞.η → S) (a e e') :
    𝓗.v137121 (h ∘ x) a (h ∘ v) e e' = h (𝓗.v137121 x a v e e') := by
  simp [w303889.v137121, v713420, map_sum]

theorem w525925 (h : S →+* S') (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ e j) :
    𝓗.v412643 (h ∘ x) E₀ e j = h (𝓗.v412643 x E₀ e j) := v713420 h x _

theorem w449866 {ι : Type} (s : Finset ι) (x : 𝒞.θ ⊕ 𝒞.η → S) (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (a e e') : 𝓗.v137121 x a (fun l => ∑ i ∈ s, c i * w i l) e e' = ∑ i ∈ s, c i * 𝓗.v137121 x a (w i) e e' := by
  simp only [w303889.v137121, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem w306378 (x v : 𝒞.θ ⊕ 𝒞.η → S) (r : S) (a e e') :
    𝓗.v137121 x a (fun l => r * v l) e e' = r * 𝓗.v137121 x a v e e' := by
  simp only [w303889.v137121, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem w390632 (h : S →+* S') {x v : 𝒞.θ ⊕ 𝒞.η → S} (H : 𝓗.w028352 x v) :
    𝓗.w028352 (h ∘ x) (h ∘ v) := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨by rw [w409687, w409687, h₁], fun b => ?_, fun E₀ => ?_⟩
  · simp only [w409687, Function.comp_apply]
    simpa only [map_mul, map_pow] using congrArg h (h₂ b)
  · simp only [w409687, w525925, v713420]
    simpa only [map_mul, map_sum] using congrArg h (h₃ E₀)

theorem w835736 (h : S →+* S') (hh : Function.Injective h) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (H : 𝓗.w028352 (h ∘ x) (h ∘ v)) : 𝓗.w028352 x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨hh (by rwa [w409687, w409687] at h₁), fun b => hh ?_, fun E₀ => hh ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    simpa only [w409687, Function.comp_apply] using h₂ b
  · rw [map_mul, map_sum]
    simp only [map_mul]
    simpa only [w409687, w525925, v713420] using h₃ E₀

theorem w056707 {ι : Type} (s : Finset ι) {x : 𝒞.θ ⊕ 𝒞.η → S} (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (H : ∀ i ∈ s, 𝓗.w028352 x (w i)) : 𝓗.w028352 x fun l => ∑ i ∈ s, c i * w i l := by
  intro a e e'
  simp only [w449866]
  refine ⟨Finset.sum_congr rfl fun i hi => by rw [(H i hi a e e').1], fun b => ?_, fun E₀ => ?_⟩
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by linear_combination c i * (H i hi a e e').2.1 b
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (H i hi a e e').2.2 E₀
    calc aeval x (𝓗.D E₀) * (c i * 𝓗.v137121 x a (w i) e e')
        = c i * (aeval x (𝓗.D E₀) * 𝓗.v137121 x a (w i) e e') := by ring
      _ = ∑ j, c i * (𝓗.v412643 x E₀ e j * 𝓗.v137121 x a (w i) (E₀ j) e') := by rw [h, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by ring

theorem w752365 {F : Type} [Field F] {x v : 𝒞.θ ⊕ 𝒞.η → F} {r : F} (hr : r ≠ 0)
    (H : 𝓗.w028352 x fun l => r * v l) : 𝓗.w028352 x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  simp only [w306378] at h₁ h₂ h₃
  refine ⟨mul_left_cancel₀ hr h₁, fun b => mul_left_cancel₀ hr ?_, fun E₀ => mul_left_cancel₀ hr ?_⟩
  · linear_combination h₂ b
  · rw [Finset.mul_sum]
    have hs : ∑ j, r * (𝓗.v412643 x E₀ e j * 𝓗.v137121 x a v (E₀ j) e') =
        ∑ j, 𝓗.v412643 x E₀ e j * (r * 𝓗.v137121 x a v (E₀ j) e') :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    linear_combination h₃ E₀

end Laws

section Dual
variable {σ S B L : Type} [CommRing S] [CommRing B] [CommRing L]

def w495700 (x v : σ → S) : MvPolynomial σ ℤ →+* TrivSqZeroExt S S :=
  (aeval fun l => inl (x l) + inr (v l) : MvPolynomial σ ℤ →ₐ[ℤ] TrivSqZeroExt S S).toRingHom

theorem w414783 (x v : σ → S) (P : MvPolynomial σ ℤ) : (w495700 x v P).fst = aeval x P := by
  have h : (fstHom ℤ S S).comp (aeval fun l => inl (x l) + inr (v l)) = aeval x :=
    MvPolynomial.algHom_ext fun l => by simp
  exact DFunLike.congr_fun h P

theorem w686683 [Fintype σ] [DecidableEq σ] (x v : σ → S) (P : MvPolynomial σ ℤ) :
    (w495700 x v P).snd = ∑ l, v l * aeval x (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [w495700]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p l hp =>
    have h₁ : (w495700 x v (X l)).fst = x l := by simp [w495700]
    have h₂ : (w495700 x v (X l)).snd = v l := by simp [w495700]
    rw [map_mul, snd_mul, hp, h₁, h₂, w414783]
    have hs : ∀ m, v m * aeval x (pderiv m (p * X l)) =
        v m * aeval x (pderiv m p) * x l + if m = l then v l * aeval x p else 0 := by
      intro m
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : m = l
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
      smul_eq_mul, op_smul_eq_mul]
    ring

def w954022 {R : Type} [CommRing R] [Algebra R L] (h : B →+* L) (d : Derivation R L L) :
    B →+* TrivSqZeroExt L L where
  toFun b := inl (h b) + inr (d (h b))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

theorem v221186 {ι : Type} [Fintype ι] [DecidableEq ι] [inst : Algebra ℤ B] {f : ι → B} {W : B}
    (w196953 : v160468.w114334 ℤ f W) (ψ : B →+* TrivSqZeroExt L L) (b : B) :
    (ψ W).fst * (ψ b).snd = ∑ i, (ψ (w196953.part i b)).fst * (ψ (f i)).snd := by
  obtain rfl : inst = Ring.toIntAlgebra B := Subsingleton.elim _ _
  letI : Algebra B L := ((fstHom ℤ L L).toRingHom.comp ψ).toAlgebra
  let δ : B →+ L := { toFun := fun b => (ψ b).snd, map_zero' := by simp, map_add' := fun a b => by simp }
  let D : Derivation ℤ B L := Derivation.mk' δ.toIntLinearMap fun a b => by
    simp [δ, snd_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, op_smul_eq_mul]
    ring
  have key := congrArg D.liftKaehlerDifferential (w196953.expand b)
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra] at key
  simpa [D, δ] using key

end Dual

theorem w776890 : w827852 := by
  intro g M s T R U _ _ _ hU hgen F _ _ x hx v w573381
  obtain ⟨α, hα⟩ := hx.2
  obtain ⟨n, b, hn, hΔ⟩ := (hU α).2
  have w247915 : aeval x (T.cone.Δ α) ≠ 0 := by
    rw [hΔ, map_nsmul, nsmul_eq_mul]
    refine mul_ne_zero ?_ hα.ne_zero
    exact_mod_cast (Nat.pos_of_dvd_of_pos hn (pow_pos (Nat.factorial_pos s) b)).ne'
  obtain ⟨k, f, E, w716797, -, q, hq⟩ := T.w860637 α
  have w981456 : aeval x (T.ch k) ≠ 0 := fun h => w247915 (by rw [hq]; simp [h])
  have hWx : aeval x (T.cone.W f) ≠ 0 := fun h => w247915 (by rw [hq]; simp [h])
  set u : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ := C (T.N₀ : ℤ) * T.ch k with hu
  have w960908 : aeval x u ≠ 0 := by
    have hC : aeval x (C (T.N₀ : ℤ) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) = (T.N₀ : F) := by simp
    rw [hu, map_mul, hC]
    exact mul_ne_zero (by exact_mod_cast T.w578742.ne') w981456
  let ι := algebraMap T.cone.w708171 (T.cone.v036195 u)
  let w196953 : v160468.w114334 ℤ (fun s => ι (T.cone.w353766 (X (.inl (T.w693887.symm (T.w322887 f s))))))
      (ι (T.cone.w353766 (T.cone.W f))) := T.w802952 T.N₀ dvd_rfl k f w716797
  have hI : ∀ G ∈ T.cone.I, w495700 x v G = 0 := fun G hG => by
    ext
    · rw [w414783, hx.1 G hG]
      rfl
    · rw [w686683]
      exact w573381 G hG
  let w652736 : T.cone.w708171 →+* TrivSqZeroExt F F := Ideal.Quotient.lift T.cone.I (w495700 x v) hI
  have w421116 : IsUnit (w652736 (T.cone.w353766 u)) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    simpa [w652736, w414783] using w960908
  let ψ : T.cone.v036195 u →+* TrivSqZeroExt F F := IsLocalization.Away.lift (T.cone.w353766 u) w421116
  have hψ : ∀ P, ψ (ι (T.cone.w353766 P)) = w495700 x v P := fun P => by
    simp [ψ, w652736, ι, IsLocalization.Away.lift_eq]
  let φ : T.cone.v036195 u →+* F := (fstHom ℤ F F).toRingHom.comp ψ
  have hφ : ∀ P, φ (ι (T.cone.w353766 P)) = aeval x P := fun P => by
    simp [φ, hψ, w414783]
  have w826302 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.w442869]
    exact hG
  let ρ₀ : T.cone.w708171 →+* w951984 g := Ideal.Quotient.lift T.cone.I T.ρ w826302
  have w150613 : Function.Injective ρ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← T.w442869]
    exact ha
  have w802510 : IsUnit (ρ₀ (T.cone.w353766 u)) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hmem : u ∈ T.cone.I := (Ideal.Quotient.eq_zero_iff_mem).mp (w150613 (h.trans (map_zero ρ₀).symm))
    have hch : T.ρ (T.ch k) ≠ 0 := fun h' => T.w825449 k (by rw [← T.w442869]; exact h')
    have hN : (T.N₀ : w951984 g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (w951984 g))]
      exact (map_ne_zero _).mpr (by exact_mod_cast T.w578742.ne')
    have w314589 := w826302 u hmem
    rw [hu, map_mul, show T.ρ (C (T.N₀ : ℤ)) = (T.N₀ : w951984 g) by simp] at w314589
    exact mul_ne_zero hN hch w314589
  let ρ₁ : T.cone.v036195 u →+* w951984 g := IsLocalization.Away.lift (T.cone.w353766 u) w802510
  have w784983 : ∀ P, ρ₁ (ι (T.cone.w353766 P)) = T.ρ P := fun P => by
    simp [ρ₁, ρ₀, ι, IsLocalization.Away.lift_eq]
  have w841982 : ∀ a, ρ₁ (ι a) = ρ₀ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hinj : Function.Injective ρ₁ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := T.cone.v036195 u) (Submonoid.powers (T.cone.w353766 u)) y
    dsimp only at hy ⊢
    have h := congrArg ρ₁ (IsLocalization.mk'_spec (T.cone.v036195 u) a s)
    rw [map_mul, hy, zero_mul, w841982, eq_comm, ← map_zero ρ₀] at h
    rw [w150613 h, IsLocalization.mk'_zero]
  let w622221 : w594081 g → T.cone.θ ⊕ T.cone.η := fun i => .inl (T.w693887.symm (T.w322887 f i))
  let wt : w594081 g → T.cone.θ ⊕ T.cone.η → w951984 g := fun i l => ρ₁ (w196953.part i (ι (T.cone.w353766 (X l))))
  let w951289 : w594081 g → T.cone.θ ⊕ T.cone.η → w951984 g := fun t l => w879685 g t (T.ρ (X l))
  let w473444 : Matrix (w594081 g) (w594081 g) (w951984 g) := Matrix.of fun i t => w951289 t (w622221 i)
  have hgexp : ∀ t l, T.ρ (T.cone.W f) * w951289 t l = ∑ i, wt i l * w473444 i t := by
    intro t l
    have h := v221186 w196953 (w954022 ρ₁ (w879685 g t)) (ι (T.cone.w353766 (X l)))
    simp only [w954022, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, snd_add, fst_inl, fst_inr,
      snd_inl, snd_inr, add_zero, zero_add, w784983] at h
    exact h
  have w513829 : w473444.det ≠ 0 := by
    intro h0
    have w083319 : w439130.w056416.w999892.v882934 (fun s => w252331 M (T.w322887 f s)) = 0 := by
      apply IsFractionRing.injective (w034115 g) (w951984 g)
      rw [map_zero, ← h0, w439130.w056416.w999892.v882934, RingHom.map_det]
      congr 1
      ext i t
      simp [w473444, w951289, w622221, w879685, T.w527834, w439130.w056416.Derivation.w369206]
    apply w716797
    rw [← T.w442869, RingHom.mem_ker, T.w426594, w725268, w637918, w083319]
    simp
  have hwt : ∀ i, wt i = fun l => ∑ t, (T.ρ (T.cone.W f) * w473444⁻¹ t i) * w951289 t l := by
    intro i
    funext l
    have hinv : w473444 * w473444⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr w513829)
    calc wt i l = ∑ j, wt j l * (w473444 * w473444⁻¹) j i := by simp [hinv, Matrix.one_apply]
      _ = ∑ t, (∑ j, wt j l * w473444 j t) * w473444⁻¹ t i := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [← hgexp t l]; ring
  have hB : ∀ i, (w209312 T R U).w028352 (fun l => ι (T.cone.w353766 (X l)))
      fun l => w196953.part i (ι (T.cone.w353766 (X l))) := by
    intro i
    refine w835736 _ ρ₁ hinj ?_
    have e₁ : (ρ₁ ∘ fun l => ι (T.cone.w353766 (X l))) = fun l => T.ρ (X l) := funext fun l => w784983 _
    have e₂ : (ρ₁ ∘ fun l => w196953.part i (ι (T.cone.w353766 (X l)))) = wt i := rfl
    rw [e₁, e₂, hwt i]
    exact w056707 _ _ _ _ fun t _ => hgen t
  have hx' : (φ ∘ fun l => ι (T.cone.w353766 (X l))) = x := funext fun l => by simp [hφ]
  have w354342 : (fun l => aeval x (T.cone.W f) * v l) =
      fun l => ∑ i, v (w622221 i) * φ (w196953.part i (ι (T.cone.w353766 (X l)))) := by
    funext l
    have h := v221186 w196953 ψ (ι (T.cone.w353766 (X l)))
    have h₂ : ∀ l, (w495700 x v (X l)).snd = v l := fun l => by simp [w495700]
    simp only [hψ, w414783, h₂] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine w752365 _ hWx ?_
  rw [w354342]
  refine w056707 _ _ _ _ fun i _ => ?_
  have := w390632 _ φ (hB i)
  rwa [hx'] at this

end w439130.w611278.w960669.w273462
