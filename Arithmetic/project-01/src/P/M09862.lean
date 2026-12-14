import P.M42459
import P.M99624
import P.M68913
import P.M83603
set_option autoImplicit false

open w239205.T w242173.K Matrix
theorem w249175.P.w131841 : w249175.w549248 := by
  intro g h Λ W N s hl
  obtain ⟨H, hH, k⟩ := w249175.P.w750512.w664767 s.1 s.2
  replace k (a b) : (v229546 H (w443008 W a) (w443008 W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, e⟩ := w987175.w499379 s hH k
  obtain ⟨Λ', -, t⟩ := w532184 s
  obtain ⟨P, hP⟩ := s.w867373
  have p (z w) : v229546 (Nᴴ * H * N) z w = v229546 H (N *ᵥ z) (N *ᵥ w) := w249175.P.w750512.pull H N z w
  have v (a) : Complex.exp (Real.pi / 2 * f (w443008 W a)) • w619250 4 W (w443008 W a) = Complex.exp (Real.pi / 2 * v229546 H (w443008 W a) (w443008 W a)) • v821038 4 W a := by
    rw [e, w249175.P.w750512.v357555, s.w176660, smul_smul, ex]
  have w225860 : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z := (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  refine ⟨Nᴴ * H * N, fun z => Complex.exp (Real.pi / 2 * f (N *ᵥ z)) • w619250 4 W (N *ᵥ z), ⟨isHermitian_conjTranspose_mul_mul N hH,
    (((d.comp w225860).const_mul _).cexp).smul (t.diff.comp w225860), fun l m => ⟨1, norm_one, fun z => ?_⟩⟩, fun z w b b' u u' => by rw [p, ← u, ← u', k],
    fun z b u => ⟨Complex.exp (Real.pi / 2 * v229546 H (w443008 W b) (w443008 W b)), Complex.exp_ne_zero _, by beta_reduce; rw [← u]; exact v b⟩⟩
  obtain ⟨b, m, u⟩ := hl l m
  obtain ⟨l', rfl⟩ := w987175.w803498 m
  obtain ⟨a, u'⟩ := P.surjective (N *ᵥ z)
  rw [hP] at u'
  beta_reduce
  rw [p, p, mulVec_add, ← u, ← u', v a, ← w479325, v, s.w520184 (by decide), w479325, w987175.w534684, w987175.w814679 hH (w443008 W a) (w443008 W (w502884 l')), smul_smul, smul_smul, ex,
    w249175.P.w750512.e2 _ _ _ (k _ _)]
