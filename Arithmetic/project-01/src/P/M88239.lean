import P.M92619
import P.M65890

namespace w595962

open w242173.K w242173.K.w561525 w123946 Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
  {x z : V (Fin h)} {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem w181545 (φ : V (Fin h) →ₗ[ℝ] ℝ) : ∃ x, ∀ c, sym x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : V (Fin h)) + ∑ i, c.1 i • (Pi.single i 1, 0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [sym, dotProduct, mul_comm]

private theorem w353148 (hW : w421579 W) : ∃ J : V (Fin h) → V (Fin h),
    (∀ a, w443008 W (J a) = Complex.I • w443008 W a) ∧ (∀ a b, sym (J a) b = sym (J b) a) ∧
      ∀ a, sym (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.w867373
  obtain ⟨J, w513829⟩ : ∃ J : V (Fin h) → V (Fin h), ∀ a, w443008 W (J a) = Complex.I • w443008 W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (w443008 W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← w892125]
    funext i
    simp [w443008, w040329]
  have re : ∀ a, (fun i => (w443008 W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, w513829]
    funext i
    simp
  have w922021 : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, w513829, w513829, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, sym a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (w860235 hW.1 (w040329 a.1) (w040329 b.1))
    rw [← re, ← re]
    simp only [w443008, w040329, dotProduct, Complex.re_sum, Complex.re_ofReal_mul, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, sym] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, sym (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, w922021, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, w513829, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem w916352 (hW : w421579 W) {J : V (Fin g) → V (Fin g)} {J' : V (Fin h) → V (Fin h)}
    (w513829 : ∀ a, w443008 Ω (J a) = Complex.I • w443008 Ω a) (hJ' : ∀ a, w443008 W (J' a) = Complex.I • w443008 W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, w443008 W (N a) = M *ᵥ w443008 Ω a) (a : V (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.w867373
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, w513829, hJ', hM, mulVec_smul])

theorem w036192 (e : ∀ a, sym x a = sym z a) : x = z := by
  ext i
  · simpa [sym, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem w179861 : w426358 W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, w488219.symm⟩⟩
  funext i
  simp [w443008, w040329, mulVec, dotProduct]

theorem w426358.comp (w573381 : w426358 W v) (hw : w426358 W w) : w426358 W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := w573381.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact w573381.integral m

theorem w426358.w888987 (w573381 : w426358 W v) (hW : w421579 W) :
    ∃ w, w426358 W w ∧ ∀ a c, sym (w a) c = sym a (v c) := by
  choose u hu using fun a : V (Fin h) => w181545
    { toFun c := sym a (v c)
      map_add' c d := by rw [map_add, w668331]
      map_smul' t c := by rw [map_smul, w542873]; rfl }
  replace hu : ∀ a c, sym (u a) c = sym a (v c) := hu
  let w : V (Fin h) →ₗ[ℝ] V (Fin h) :=
    { toFun := u
      map_add' a b := w036192 fun c => by rw [w728276, hu, hu, hu, w728276]
      map_smul' t a := w036192 fun c => by rw [w370283, hu, hu, w370283]; rfl }
  refine ⟨w, ⟨?_, fun l => w376303 fun m => ?_⟩, hu⟩
  · obtain ⟨J, w513829, symm, -⟩ := w353148 hW
    obtain ⟨P, hP⟩ := hW.w867373
    have comm : ∀ a, w (J a) = J (w a) := fun a => w036192 fun c => by
      change sym (u _) _ = sym (J (u a)) c
      rw [hu, symm, ← w916352 hW w513829 w513829 w573381.complex, w129431, ← hu, ← w129431, symm]
    have unit : ∀ y, P (w (P.symm (Complex.I • y))) = Complex.I • P (w (P.symm y)) := fun y => by
      have : P.symm (Complex.I • y) = J (P.symm y) := P.injective (by
        rw [P.apply_symm_apply, hP, w513829, ← hP, P.apply_symm_apply])
      rw [this, comm, hP, w513829]
    let T : (Fin h → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
      { toFun y := P (w (P.symm y))
        map_add' y y' := by simp only [map_add]
        map_smul' t y := by
          have e : ∀ y : Fin h → ℂ, t • y = t.re • y + t.im • Complex.I • y := fun y => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
          simp only [RingHom.id_apply, e, map_add, map_smul, unit] }
    refine ⟨LinearMap.toMatrix' T, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [T]
  · obtain ⟨m', e⟩ := w573381.integral m
    exact ⟨_, by rw [w129431]; change -sym (u _) _ = _; rw [hu, e, ← w129431, w319795]⟩

theorem w544855.w365375.w888987 (r : X.w365375 W N Q' Q q n) : w426358 W (N ∘ₗ Q) ∧
    ∃ w, w426358 W w ∧ (∀ a c, sym (w a) c = sym a (N (Q c))) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have w713764 : w426358 W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.w129731.1.1
    obtain ⟨M', hM'⟩ := r.w129731.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.w069986 l
    rw [LinearMap.comp_apply, e]
    exact r.w995028 m hm
  obtain ⟨w, hw, adj⟩ := w713764.w888987 r.w499241
  have e : ∀ a, w (N a) = Q' a := fun a => w036192 fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨w713764, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, w513829, -⟩ := w353148 X.w499241
    obtain ⟨J', hJ', -, pos⟩ := w353148 r.w499241
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← w916352 r.w499241 w513829 hJ' r.w129731.2.1.1, r.adjoint, r.square]
      simp [sym])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := w036192 fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [sym, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end w595962
