import P.M60607
import P.M86570
import P.M89915
import P.M49108
import P.M67690
import P.M68913
import P.M48934

namespace w595962.v240081

open w242173.K w807688 Matrix CategoryTheory
open scoped ComplexOrder

namespace w860681

variable {g m : ℕ} {Ω N H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}

noncomputable def v489398 (Ω N H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ) (i : Fin m)
    (a : V (Fin g)) : ℂ :=
  Complex.exp (-(Real.pi / 2) * w239205.T.v229546 H (N *ᵥ w443008 Ω a) (N *ᵥ w443008 Ω a)) * ϑ (N *ᵥ w443008 Ω a) i

theorem w756712 (z y : Fin g → ℂ) :
    w239205.T.v229546 ((16 : ℂ) • (Nᴴ * H * N)) z y = 16 * w239205.T.v229546 H (N *ᵥ z) (N *ᵥ y) := by
  simp only [w239205.T.v229546, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, star_mulVec, smul_eq_mul]

theorem w499379 (w976298 : w421579 Ω) (w735293 : H.IsHermitian) (diff : Differentiable ℂ ϑ)
    (hs : ∀ a b, (w239205.T.v229546 H (N *ᵥ w443008 Ω a) (N *ᵥ w443008 Ω b)).im = sym a b) (i : Fin m) : w750543 Ω 1 (v489398 Ω N H ϑ i) := by
  have w680625 : ((16 : ℂ) • (Nᴴ * H * N)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_mul N w735293).eq, star_ofNat]
  obtain ⟨f, f1, f2⟩ := w239205.T.w987175.w499379 w976298 w680625 fun a b => by
    rw [w756712, Complex.mul_im, hs]
    norm_num
  refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ (N *ᵥ z) i,
    ((f1.const_mul _).cexp).mul ((differentiable_pi.1 diff i).comp
      (LinearMap.toContinuousLinearMap (mulVecLin N)).differentiable), fun a => ?_⟩
  simp only [v489398, f2, w756712, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

theorem v684303 {Λ : AddSubgroup (Fin g → ℂ)} (w589363 : w239205.T.w292459 Λ H ϑ)
    (hs : ∀ a b, (w239205.T.v229546 H (N *ᵥ w443008 Ω a) (N *ᵥ w443008 Ω b)).im = sym a b) {l : V (Fin g)}
    (hl : N *ᵥ w443008 Ω l ∈ Λ) : ∃ χ : ℂ, ∀ i, v159054 1 l (v489398 Ω N H ϑ i) = χ • v489398 Ω N H ϑ i := by
  obtain ⟨χ, -, h⟩ := w589363.w443008 _ hl
  refine ⟨χ, fun i => funext fun a => ?_⟩
  set x := N *ᵥ w443008 Ω a
  set y := N *ᵥ w443008 Ω l
  have hs' : (w239205.T.v229546 H x y).im = sym a l := hs a l
  have e : N *ᵥ w443008 Ω (a + l) = x + y := by rw [w479325, mulVec_add]
  have key : ex (1 * sym l a) * Complex.exp (-(Real.pi / 2) * w239205.T.v229546 H (x + y) (x + y)) *
      Complex.exp (Real.pi * (w239205.T.v229546 H x y + w239205.T.v229546 H y y / 2)) =
        Complex.exp (-(Real.pi / 2) * w239205.T.v229546 H x x) := by
    rw [ex, ← Complex.exp_add, ← Complex.exp_add, w239205.T.w987175.w534684, w239205.T.w987175.w814679 w589363.w735293 x y]
    congr 1
    have c := Complex.sub_conj (w239205.T.v229546 H x y)
    have s : sym l a = -sym a l := by simp only [sym, dotProduct_comm l.1, dotProduct_comm l.2]; ring
    rw [s, ← hs']
    push_cast at c ⊢
    linear_combination (Real.pi / 2 : ℂ) * c
  simp only [v159054, v489398, e, h, Pi.smul_apply, smul_eq_mul]
  linear_combination (χ * ϑ x i) * key

end w860681

theorem w413444 : w860681 := by
  intro K _ A e m c U t u hu
  have hΛ := w860681.w068963 hu
  obtain ⟨H, ϑ, w589363, co⟩ := w860681.w736489 c hu hΛ
  have ne : ϑ ≠ 0 := fun z => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [z]; rfl)
  obtain ⟨Ω, N, k, w976298, hN, k₀, ker, exp, hs⟩ :=
    w860681.w479152 hΛ (w860681.v177402 c hΛ w589363 co) (w239205.T.w292459.v585129 w589363 hΛ ne).2.1
  let cover : V (Fin (dim A)) →+ w300491 A (e.comp (algebraMap K w340002)) :=
    .mk' (fun a => u (N *ᵥ w443008 Ω a)) fun a b => by rw [w479325, mulVec_add, map_add]
  exact ⟨k, ⟨{
    Ω := Ω
    linear := N
    cover := cover
    form := w860681.v489398 Ω N H ϑ
    w499241 := w976298
    det_ne_zero := hN
    ne_zero := k₀
    w673644 := fun _ => rfl
    kernel := fun a h => ker a h
    exponent := fun l => exp l
    w817967 := fun a => (w874488.w375031.v947086 (co (N *ᵥ w443008 Ω a))).2
      ⟨Units.mk0 _ (Complex.exp_ne_zero (-(Real.pi / 2) * w239205.T.v229546 H (N *ᵥ w443008 Ω a) (N *ᵥ w443008 Ω a))),
        funext fun _ => rfl⟩
    w357069 := w860681.w499379 w976298 w589363.w735293 w589363.diff hs
    periodic := fun l h => w860681.v684303 w589363 hs h }⟩⟩

end w595962.v240081
