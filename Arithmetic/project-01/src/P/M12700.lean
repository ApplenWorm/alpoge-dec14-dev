import P.M02337
import P.M75847
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace
namespace w341306.w776185
namespace v999912
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {h : w303889 S} {r : ℕ} {b : Fin r → S}

theorem w883369 {u : S} (hu : h.D u = 0) : u = h.H u + h.D (h.D' (h.G u)) := by
  have c : Commute h.D (h.D * h.D' + h.D' * h.D) := by
    show h.D * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D
    rw [mul_add, add_mul, ← mul_assoc, h.sq, mul_assoc h.D', h.sq, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have g : h.D (h.G u) = h.G (h.D u) := LinearMap.congr_fun (h.comm _ c).2 u
  have e : h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := LinearMap.congr_fun h.split u
  rw [g, hu, map_zero, map_zero, add_zero] at e
  exact e.symm

theorem v062926 (f : w012146 h b) (j : Fin r) : h.H (b j) = b j := by
  simp only [f.2, orthonormal_iff_ite.1 f.1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem v500975 (f : w012146 h b) (j : Fin r) : h.D (b j) = 0 := by rw [← v062926 f j]; exact LinearMap.congr_fun h.w286322 _

theorem w749805 (f : w012146 h b) (i : Fin r) (u : S) : ⟪b i, h.D u⟫_ℂ = 0 := by
  rw [← v062926 f i, h.w740367, show h.H (h.D u) = 0 from LinearMap.congr_fun h.HD u, inner_zero_right]

theorem w857745 (f : w012146 h b) {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) (i : Fin r) : ⟪b i, x u⟫_ℂ = ∑ k, v152324 b x i k * ⟪b k, u⟫_ℂ := by
  have e : ∀ v, x (h.D v) = h.D (x v) := fun v => (LinearMap.congr_fun c v).symm
  rw [congrArg x (w883369 hu), map_add, e, inner_add_right, w749805 f, add_zero, f.2, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]; rfl

theorem w884758 {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) : h.D (x u) = 0 := by
  have e : h.D (x u) = x (h.D u) := LinearMap.congr_fun c u
  rw [e, hu, map_zero]

theorem hom (f : w012146 h b) {A : Type} [CommRing A] [Algebra ℂ A] (m : A →ₐ[ℂ] Module.End ℂ S) (c : ∀ ξ, Commute h.D (m ξ)) :
    ∃ θ : A →+* Matrix (Fin r) (Fin r) ℂ, ∀ ξ, v152324 b (m ξ) = θ ξ := by
  have ap : ∀ (x : Module.End ℂ S) i j, v152324 b x i j = ⟪b i, x (b j)⟫_ℂ := fun _ _ _ => rfl
  refine ⟨⟨⟨⟨fun ξ => v152324 b (m ξ), Matrix.ext fun i j => ?_⟩, fun ξ η => Matrix.ext fun i j => ?_⟩, Matrix.ext fun i j => ?_, fun ξ η => Matrix.ext fun i j => ?_⟩, fun _ => rfl⟩
  · rw [ap, map_one, Module.End.one_apply, orthonormal_iff_ite.1 f.1, Matrix.one_apply]
  · simp only [Matrix.mul_apply, map_mul, ap (m η), ap (m ξ * m η), Module.End.mul_apply]
    exact w857745 f (c ξ) (w884758 (c η) (v500975 f j)) i
  · simp only [ap, map_zero, LinearMap.zero_apply, inner_zero_right, Matrix.zero_apply]
  · simp only [ap, map_add, LinearMap.add_apply, inner_add_right, Matrix.add_apply]

theorem w585816 (f : w012146 h b) (y : Module.End ℂ S) : v152324 b (h.D * y + y * h.D) = 0 := Matrix.ext fun i j => by
  show ⟪b i, h.D (y (b j)) + y (h.D (b j))⟫_ℂ = 0
  rw [v500975 f, map_zero, add_zero, w749805 f]

theorem w508400 (f : w012146 h b) {x : Module.End ℂ S} (c : Commute h.D x) (h0 : v152324 b x = 0) {u : S} (hu : h.D u = 0) : ∃ v, x u = h.D v := by
  have a : h.H (x u) = 0 := by
    rw [f.2]
    exact Finset.sum_eq_zero fun i _ => by simp only [w857745 f c hu i, h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul]
  have := w883369 (w884758 c hu)
  rw [a, zero_add] at this
  exact ⟨_, this⟩
end v999912

theorem w422289 : w556306 → w838211 → v556251 → v821188 := by
  intro sh w942729 cl n S _ _ M d r F h b d1 hF hD f
  have c : ∀ ξ, Commute h.D (M.m ξ) := fun ξ => by rw [hD]; exact (sh n S M F ξ).1.w218667
  obtain ⟨θ, hθ⟩ := v999912.hom f M.m c
  obtain ⟨-, -, -, s1, s2⟩ := sh n S M F 0
  obtain ⟨w624511, w886459⟩ := w942729 n d F d1 hF.1
  have k : ∀ i, θ (pderiv i F) = 0 := fun i => by rw [← hθ, s1 i, ← hD, v999912.w585816 f]
  refine ⟨fun ξ η => ?_, fun ξ hξ => ⟨?_, fun h0 => by_contra fun w408590 => ?_, fun ht => ?_⟩⟩
  · rw [hθ, hθ]
    exact (Commute.all ξ η).map θ
  · rw [hθ]
    exact v999912.v509967 θ k d1 (w886459 (w624511.1 hF.2)) hξ
  · obtain ⟨u, u0, u1⟩ := cl n S M d F ξ d1 hF.1 hξ w408590
    rw [← hD] at u0 s2
    obtain ⟨v, w573381⟩ := v999912.w508400 f (c ξ) h0 u0
    rw [w573381, s2] at u1
    exact zero_ne_one u1
  rw [hθ]
  exact v999912.v833398 θ k ht
end w341306.w776185
