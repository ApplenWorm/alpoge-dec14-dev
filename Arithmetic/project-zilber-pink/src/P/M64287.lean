import P.M77925

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.E.w344946
open Matrix Module w581521.L w581521.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : w148367 n} {L' : w148367 m} {ε : w427199 n F}
  {P : Matrix (Fin n) (Fin m) F}

abbrev w974190 (F : Type) [Field F] : 𝓞 F →+* F := algebraMap (𝓞 F) F
abbrev w277309 (A : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem w600122 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : w295602 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem w101144 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : w295602 n R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext fun i => f.map_mulVec A x i
theorem w227965 (A : Matrix (Fin m) (Fin k) ℤ) : w246276 F (w277309 A) = A.map (Int.cast : ℤ → F) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w903948 (c : ℚ) (x : w295602 m ℚ) : w972854 F (c • x) = (c : F) • w972854 F x := funext fun _ => Rat.cast_mul _ _
theorem w144121 (x y : w295602 m ℚ) : w972854 F (x - y) = w972854 F x - w972854 F y := funext fun _ => Rat.cast_sub _ _
variable (L ε P) in
structure v574918 : Prop where
  cf : ε ∈ v325187 L F
  id : ε * ε = ε
  int : ∃ P₀ : Matrix (Fin n) (Fin m) (𝓞 F), P = ε * P₀.map (w974190 F)
  inj : ∀ x, P *ᵥ w972854 F x = 0 → x = 0
  w069986 : ∀ v : w295602 n (𝓞 F), ∃ x, P *ᵥ w972854 F (w684624 x) = ε *ᵥ (w974190 F ∘ v)
theorem w502884 (c : ε ∈ v325187 L F) (i : ε * ε = ε) : ∃ (m : ℕ) (P : Matrix (Fin n) (Fin m) F), m ≤ n * finrank ℚ F ∧ v574918 L ε P := by
  let π : w295602 n (𝓞 F) →ₗ[ℤ] w295602 n F := (ε.mulVecLin.toAddMonoidHom.comp ((w974190 F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
  let b := finBasis ℤ (LinearMap.range π)
  choose v w573381 using fun k => LinearMap.mem_range.1 (b k).2
  have li : LinearIndependent ℚ fun k => (b k).1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (LinearMap.range π).subtype (Submodule.ker_subtype _))
  have e : ∀ x, (of fun i k => (b k).1 i) *ᵥ w972854 F x = ∑ k, x k • (b k).1 := fun x => funext fun i => by
    simp only [mulVec, dotProduct, of_apply, w972854, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  refine ⟨_, of fun i k => (b k).1 i, π.finrank_range_le.trans_eq ?_, c, i, ⟨of fun i k => v k i, Matrix.ext fun i k =>
    (congrFun (w573381 k) i).symm⟩, fun x z => funext (Fintype.linearIndependent_iff.1 li x ((e x).symm.trans z)), fun w => ?_⟩
  · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, RingOfIntegers.rank, smul_eq_mul]
  · refine ⟨b.repr ⟨π w, w, rfl⟩, (e _).trans (Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨π w, w, rfl⟩)))⟩
    simp only [w684624, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul]

namespace v574918
variable (h : v574918 L ε P)
include h
theorem v062926 : ε * P = P := by
  obtain ⟨P₀, e⟩ := h.int
  rw [e, ← Matrix.mul_assoc, h.id]
theorem w115801 {x y : w295602 m ℚ} (e : P *ᵥ w972854 F x = P *ᵥ w972854 F y) : x = y :=
  sub_eq_zero.1 (h.inj _ (by rw [w144121, mulVec_sub, e, sub_self]))
theorem w376731 {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * w246276 F A = P * w246276 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.w115801 (by rw [← w172034, ← w172034, mulVec_mulVec, mulVec_mulVec, e])
theorem w856639 (w : w295602 n F) : ∃ x, P *ᵥ w972854 F x = ε *ᵥ w := by
  classical
  obtain ⟨N, w314287, hN⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image w)
  obtain ⟨x, e⟩ := h.w069986 fun i => ⟨N • w i, hN _ (Finset.mem_image_of_mem w (Finset.mem_univ i))⟩
  refine ⟨(N : ℚ)⁻¹ • w684624 x, ?_⟩
  rw [w903948, mulVec_smul, e, ← mulVec_smul]
  refine congrArg _ (funext fun i => ?_)
  change _ * (N • w i) = _
  rw [zsmul_eq_mul, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 w314287)]
theorem w268028 (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * w246276 F B = ε * A := by
  choose x hx using fun j => h.w856639 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem w042993 (A : Matrix (Fin n) (Fin k) (𝓞 F)) :
    ∃ B : Matrix (Fin m) (Fin k) ℤ, P * w246276 F (w277309 B) = ε * A.map (w974190 F) := by
  choose x hx using fun j => h.w069986 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem w382864 (v : w295602 n F) : ad L F (ε *ᵥ v) * P = ad L F v * P := by
  rw [w112261 h.cf, w327887.1 h.cf, Matrix.mul_assoc, h.v062926]
theorem v056009 : ∃ L' : w148367 m, w949582 L' L P := by
  obtain ⟨P₀, e⟩ := h.int
  choose c hc using fun i => h.w042993 (ad L (𝓞 F) (fun a => P₀ a i) * P₀)
  have c2 : ∀ i, P * (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ Pi.single i 1) * P := fun i => by
    have q : P *ᵥ Pi.single i 1 = ε *ᵥ (w974190 F ∘ fun a => P₀ a i) := by
      rw [e, ← mulVec_mulVec, mulVec_single_one]; rfl
    refine ((congrArg (P * ·) (w227965 _).symm).trans (hc i)).trans ?_
    rw [q, h.w382864, Matrix.map_mul, w600122, ← Matrix.mul_assoc, w327887.1 h.cf, Matrix.mul_assoc, ← e]
  have w942729 : ∀ x : w295602 m F, P * ∑ i, x i • (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ x) * P := fun x => by
    rw [congrArg P.mulVec (pi_eq_sum_univ' x)]
    simp only [w945512, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, P *ᵥ w972854 F (w684624 fun a => c i a j) = ad L F (P *ᵥ Pi.single i 1) *ᵥ P *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, ← c2, ← mulVec_mulVec, mulVec_single_one, ← w227965 (F := F)]; rfl
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) (h.w376731 ?_)⟩, w942729⟩
  · have : (w684624 fun a => c i a j) = (-1 : ℚ) • w684624 fun a => c j a i := h.w115801 (by
      rw [w903948, mulVec_smul, hw, hw, w605519, Rat.cast_neg, Rat.cast_one, neg_one_smul])
    have := congrFun this a
    rw [Pi.smul_apply, neg_one_smul, w684624, w684624] at this
    exact_mod_cast this
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → F) = ∑ a, w972854 F (w684624 fun a => c i a j) a • (c a).map (Int.cast : ℤ → F) :=
      Matrix.ext fun p q => by
        simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, w972854, w684624, Rat.cast_intCast]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → F) = (c i).map (Int.cast : ℤ → F) * (c j).map (Int.cast : ℤ → F) -
        (c j).map (Int.cast : ℤ → F) * (c i).map (Int.cast : ℤ → F) := Matrix.ext fun p q => by simp [mul_apply]
    rw [w227965, w227965, s, t, w942729, hw, w343292, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2,
      Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
theorem v159054 {A : w427199 n F} {B : w427199 m ℚ} (e : P * w246276 F B = A * P) (e' : A * ε = A) : B.trace = Algebra.trace ℚ F A.trace := by
  let T : w295602 m ℚ →ₗ[ℚ] w295602 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  have hT : ∀ x, T x = P *ᵥ w972854 F x := fun _ => rfl
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ w972854 F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ w972854 F x)
    rw [mulVec_mulVec _ A, ← e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.v062926, w172034, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← w602206]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ w972854 F (S (ε *ᵥ w)) = A *ᵥ w
  obtain ⟨x, hx⟩ := h.w856639 w
  rw [← hx, s, hx, mulVec_mulVec, e']
variable (l : w949582 L' L P)
include l
theorem v324100 (u v : w295602 m ℚ) : u ⬝ᵥ w825663 L' ℚ *ᵥ v = Algebra.trace ℚ F ((P *ᵥ w972854 F u) ⬝ᵥ w825663 L F *ᵥ P *ᵥ w972854 F v) := by
  rw [w891079, w891079]
  refine h.v159054 ?_ ?_
  · rw [w675402, ← w824640, ← w824640, ← Matrix.mul_assoc, l, Matrix.mul_assoc, l, Matrix.mul_assoc]
  · rw [mul_assoc, ← w327887.1 h.cf, ← w112261 h.cf, mulVec_mulVec _ ε, h.v062926]
theorem v757872 {u : w295602 m ℚ} {i : Fin n} {t : F} (e : P *ᵥ w972854 F u = ε *ᵥ Pi.single i t) (x : w295602 m ℚ) :
    u ⬝ᵥ w825663 L' ℚ *ᵥ x = Algebra.trace ℚ F ((w825663 L F *ᵥ P *ᵥ w972854 F x) i * t) := by
  rw [h.v324100 l, e, w650234 h.cf, mulVec_mulVec _ ε, h.v062926, single_dotProduct, mul_comm]
theorem det {J : w295602 n ℝ} (p : J ∈ w715738 L) : (w825663 L' ℚ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  refine x0 (h.inj x (eq_zero_of_mulVec_eq_zero (w084195 p) (funext fun i => by_contra fun w => ?_)))
  obtain ⟨u, hu⟩ := h.w856639 (Pi.single i ((w825663 L F *ᵥ P *ᵥ w972854 F x) i)⁻¹)
  have := h.v757872 l hu x
  rw [e, dotProduct_zero, mul_inv_cancel₀ w, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_one] at this
  exact finrank_pos.ne' (Nat.cast_eq_zero.1 this.symm)
theorem den {x : w295602 m ℚ} {z : w295602 m ℤ} (e : w825663 L' ℚ *ᵥ x = w684624 z) : ∃ x', w684624 x' = ((discr F * (w825663 L ℤ).det : ℤ) : ℚ) • x := by
  have : ∀ i, ∃ b : 𝓞 F, (discr F : F) * (w825663 L F *ᵥ P *ᵥ w972854 F x) i = b := fun i => w154373 fun b => by
    obtain ⟨u, hu⟩ := h.w069986 (Pi.single i b)
    rw [show w974190 F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
      by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
    exact ⟨u ⬝ᵥ z, by rw [← h.v757872 l hu, e]; simp [dotProduct, w684624]⟩
  choose b hb using this
  obtain ⟨x', q⟩ := h.w069986 ((w825663 L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F) *ᵥ b)
  refine ⟨x', h.w115801 ?_⟩
  have s : w974190 F ∘ b = (discr F : F) • (w825663 L ℤ).map (Int.cast : ℤ → F) *ᵥ P *ᵥ w972854 F x := funext fun i => (hb i).symm
  have t : ((w825663 L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F)).map (w974190 F) = (w825663 L ℤ).adjugate.map (Int.cast : ℤ → F) :=
    Matrix.ext fun _ _ => map_intCast (w974190 F) _
  rw [q, w101144, s, t, mulVec_smul, ← v179057, smul_smul, mulVec_smul, mulVec_mulVec _ ε, h.v062926, w903948, mulVec_smul,
    Rat.cast_intCast, Int.cast_mul]
theorem bound {J : w295602 n ℝ} (p : J ∈ w715738 L) : (w825663 L' ℤ).det.natAbs ≤ ((discr F).natAbs * (w825663 L ℤ).det.natAbs) ^ m := by
  choose x hx using fun i => h.den l (x := (w825663 L' ℚ)⁻¹ *ᵥ w684624 (Pi.single i 1)) (z := Pi.single i 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec])
  have e : w825663 L' ℤ * of (fun a i => x i a) = (discr F * (w825663 L ℤ).det) • 1 := Matrix.ext fun a i => by
    have := congrFun (congrArg (w825663 L' ℚ).mulVec (hx i)) a
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec] at this
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ (this.trans ?_))
    · simp [mul_apply, mulVec, dotProduct, w684624, w825663]
    · simp only [w684624, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply, smul_eq_mul, Int.cast_mul]
  have d : (w825663 L ℤ).det ≠ 0 := fun z => w084195 (R := ℚ) p ((Int.cast_det (w825663 L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  rw [← Int.natAbs_mul, ← Int.natAbs_pow]
  refine Int.natAbs_le_of_dvd_ne_zero ⟨(of fun a i => x i a).det, ?_⟩ (pow_ne_zero _ (mul_ne_zero (discr_ne_zero F) d))
  rw [← det_mul, e, det_smul, det_one, mul_one, Fintype.card_fin]
end v574918

end w581521.E.w344946
