import P.M56055
import P.M64872
import P.M96860
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix Polynomial
open L (w954675)
variable {n m : ℕ} {L : w148367 n} {K : Type} [Field K] {U V W : w508236 n} {A B π : w427199 n ℚ} {x y : w295602 n K}

theorem w958368 {A : w427199 n K} {B : w427199 m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (P : K[X]) :
    W * aeval A P = aeval B P * W := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, w975880 h]
theorem proj (hk : (w825663 L ℚ).det ≠ 0) (nd : ∀ w ∈ U, (∀ a ∈ U, w ⬝ᵥ w825663 L ℚ *ᵥ a = 0) → w = 0) :
    ∃ π : w427199 n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ (∀ a ∈ U, π *ᵥ a = a) ∧ πᵀ * w825663 L ℚ = w825663 L ℚ * π := by
  choose u hu using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toBilin' (w825663 L ℚ)).domRestrict₁₂ U U)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (nd _ w.2 fun a m =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩))) (toBilin' (w825663 L ℚ) (Pi.single i 1) ∘ₗ U.subtype)
  obtain ⟨π, p1, p2⟩ : ∃ π : w427199 n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ a ∈ U, πᵀ *ᵥ w825663 L ℚ *ᵥ a = w825663 L ℚ *ᵥ a :=
    ⟨(of fun i => (u i).1)ᵀ, fun x => by
      rw [mulVec_transpose, vecMul_eq_sum]; exact sum_mem fun i _ => U.smul_mem _ (u i).2, fun a m => funext fun i =>
      (toBilin'_apply' (w825663 L ℚ) (u i).1 a).symm.trans ((LinearMap.congr_fun (hu i) ⟨a, m⟩).trans
        ((toBilin'_apply' (w825663 L ℚ) (Pi.single i 1) a).trans (single_one_dotProduct _ _)))⟩
  have w419095 : (w825663 L ℚ)ᵀ = w825663 L ℚ := w581521.L.w307637 fun a b => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, w581521.L.w891079, w581521.L.w891079, trace_mul_comm]
  have e : πᵀ * w825663 L ℚ * π = w825663 L ℚ * π := ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, p2 _ (p1 x)]
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_mul, w419095, transpose_transpose, ← mul_assoc, e] at e'
  exact ⟨π, p1, fun a m => mulVec_injective_of_det_ne_zero hk (by rw [mulVec_mulVec, e', ← mulVec_mulVec, p2 a m]), e'.symm⟩
variable [CharZero K]
theorem w181772 {P : ℚ[X]} (h : aeval A P = 0) : aeval (A.map (Rat.cast : ℚ → K)) (P.map (algebraMap ℚ K)) = 0 := by
  rw [aeval_map_algebraMap, show A.map Rat.cast = (Algebra.ofId ℚ K).mapMatrix A from
    Matrix.ext fun _ _ => (eq_ratCast (algebraMap ℚ K) _).symm, aeval_algHom_apply, h, map_zero]
theorem w707144 (A : w427199 n ℚ) (x : w295602 n ℚ) : A.map Rat.cast *ᵥ v516306 K x = v516306 K (A *ᵥ x) :=
  funext fun i => ((Rat.castHom K).map_mulVec A x i).symm
theorem w423360 (φ : K →ₗ[ℚ] ℚ) (A : w427199 n ℚ) (x : w295602 n K) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) := by
  funext i
  show φ (∑ j, (A i j : K) * x j) = ∑ j, A i j * φ (x j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Rat.smul_def, φ.map_smul, smul_eq_mul]
theorem w068516 {S : Submodule K (w295602 n K)} {g : w427199 n K} (h : ∀ a ∈ U, g *ᵥ v516306 K a ∈ S) (m : x ∈ w769829 K U) : g *ᵥ x ∈ S :=
  (Submodule.span_le (p := S.comap g.mulVecLin)).2 (by rintro _ ⟨a, m, rfl⟩; exact h a m) m
theorem w660412 (h : ∀ a ∈ U, A *ᵥ a = a) (m : x ∈ w769829 K U) : A.map Rat.cast *ᵥ x = x := by
  have := w068516 (S := ⊥) (g := A.map Rat.cast - 1) (fun a m => by
    rw [sub_mulVec, w707144, h a m, one_mulVec, sub_self]; exact zero_mem _) m
  rwa [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem w135911 (h : ∀ a, A *ᵥ a = a → a ∈ U) (e : A.map Rat.cast *ᵥ x = x) : x ∈ w769829 K U :=
  w581521.L.w395428.2 fun φ => h _ (by rw [← w423360, e])
theorem w276215 {S : Submodule K (w295602 n K)} (h : ∀ a ∈ U, ∀ b ∈ U, v516306 K (ad L ℚ a *ᵥ b) ∈ S) (m : x ∈ w769829 K U) (m' : y ∈ w769829 K U) :
    ad L K x *ᵥ y ∈ S := w068516 (fun a u => by
  rw [w581521.L.w605519]
  exact neg_mem (w068516 (fun b v => by
    rw [show ad L K (v516306 K a) = _ from (w600122 (Rat.castHom K) a).symm]; exact (w707144 (K := K) _ b).symm ▸ h a u b v) m)) m'

theorem w437977 (w109143 : w851932.w851079) : w870908 := fun D U y 𝔱 x ρ hU ⟨a₀, u1, w780697⟩ mt it w408590 F _ _ a g ha e hg z hz => by
  have hk := w581521.L.w084195 (R := ℚ) D.mem
  obtain ⟨π, p1, p2, w042049⟩ := proj hk fun w => v286093.w458269 (v286093.w115923 hU)
  have w182631 : ∀ a, π *ᵥ a = a → a ∈ U := fun a e => e ▸ p1 a
  have sep := (w109143 D x mt.1.1 ρ it.1.1 it.2.1 (LinearMap.mem_eqLocus.1 ((w581521.L.w934931 (W := LinearMap.eqLocus (w343542 ρ).mulVecLin .id)).2
    (fun a m => (w581521.L.w506176 ρ a).trans (congrArg w729349 (it.2.2 a m))) mt.1.2.2))).2.1
  have i := mul_nonsing_inv a ((isUnit_iff_isUnit_det a).1 ha.1)
  obtain ⟨K, _, _, _, ⟨ι⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have c1 : ∀ A : w427199 D.n ℚ, ι.mapMatrix (A.map Rat.cast) = A.map Rat.cast := fun A => Matrix.ext fun _ _ => map_ratCast ι _
  have c2 : ∀ (A : w427199 D.n F) v, ι ∘ (A *ᵥ v) = ι.mapMatrix A *ᵥ (ι ∘ v) := fun A v => funext (ι.map_mulVec A v)
  have w915672 : ∀ v : w295602 D.n ℚ, ι ∘ v516306 F v = v516306 K v := fun v => funext fun _ => map_ratCast ι _
  refine w135911 w182631 (ι.injective.comp_left (show ι ∘ _ = ι ∘ _ from ?_))
  replace hg : ∀ z ∈ U, ι.mapMatrix g *ᵥ v516306 K z ∈ w769829 K U := fun z m => w135911 w182631 (by
    rw [← w915672, ← c2, ← c1, ← c2, w660412 p2 (hg z m)])
  replace e := congrArg ι.mapMatrix e
  replace i := congrArg ι.mapMatrix i
  replace ha : Lie.v298013 D.L (ι.mapMatrix a) := w468587 ι ha
  rw [map_mul, map_mul, c1] at e
  rw [map_mul, map_one] at i
  rw [c2, c2, c1, w915672]
  generalize ι.mapMatrix a = a, ι.mapMatrix a⁻¹ = b, ι.mapMatrix g = g at hg e i ha
  have w842588 := mulVec_injective_of_isUnit ha.1
  have w087246 : ∀ v : w295602 D.n K, π.map Rat.cast *ᵥ v ∈ w769829 K U := fun v => w581521.L.w395428.2 fun φ => by rw [w423360]; exact p1 _
  have w105579 : ∀ A : w427199 D.n K, (∀ v ∈ w769829 K U, A *ᵥ v ∈ w769829 K U) → π.map Rat.cast * (A * π.map Rat.cast) = A * π.map Rat.cast :=
    fun A h => ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, w660412 p2 (h _ (w087246 v))]
  have f1 : ∀ m : ℕ, 0 < m → ∀ v, g ^ m *ᵥ v = v → a *ᵥ v ∈ w769829 K 𝔱 := fun m o v c => w135911 (w408590 m o) (by
    rw [show (ρ ^ m).map Rat.cast = ρ.map Rat.cast ^ m from map_pow (Rat.castHom K).mapMatrix ρ m, mulVec_mulVec, ← w975880 e.symm,
      ← mulVec_mulVec, c])
  have f2 : ∀ v, a *ᵥ v ∈ w769829 K 𝔱 → g *ᵥ v = v := fun v c => w842588 (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, w660412 it.2.2 c])
  have k : (Rat.castHom K).mapMatrix (w825663 D.L ℚ) = w825663 D.L K := Matrix.ext fun _ _ => Rat.cast_intCast _
  have r := w468587 (Rat.castHom K) (⟨(isUnit_iff_isUnit_det ρ).2 it.2.1.isUnit, it.1.1⟩ : Lie.v298013 D.L ρ)
  refine v537254 (g := g) hk (by simpa only [one_mul] using w105579 1 fun v m => by rwa [one_mulVec]) ?_ (fun u => w105579 _ fun v => w276215
    (fun a m b m' => Submodule.subset_span ⟨_, hU.2.1 a m b m', rfl⟩) (w087246 u)) ((w707144 π a₀).trans (congrArg _ (p2 _ u1)))
    (fun b c => w660412 p2 (w581521.L.w395428.2 fun φ => w780697 _ ?_)) ?_ ?_ (w105579 g fun _ => w068516 hg) (fun m o v c => f2 v (f1 m o v c))
    (fun v w c c' => w842588 ?_) (f2 _ ?_)
  · have := congrArg (Rat.castHom K).mapMatrix w042049
    rwa [map_mul, map_mul, k] at this
  · rw [← w423360, show (ad D.L ℚ a₀).map Rat.cast = ad D.L K (v516306 K a₀) from w600122 (Rat.castHom K) a₀, c]
    exact funext fun _ => φ.map_zero
  · rw [← one_mul g, ← mul_eq_one_comm.1 i, mul_assoc, ← e]
    exact ⟨(IsUnit.of_mul_eq_one_right _ i).mul (r.1.mul ha.1), w954675.mul (w954675.v308409 ha.2 i) (w954675.mul r.2 ha.2)⟩
  · refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' g) (sep.map (f := algebraMap ℚ K)).squarefree
      ?_).iSup_eigenspace_eq_top
    rw [aeval_algHom_apply, ha.1.mul_left_cancel ((w958368 e.symm _).trans (by
      rw [w181772 (minpoly.aeval ℚ ρ), zero_mul, mul_zero]) : _ = a * 0), map_zero]
  · rw [w954675.w059037 ha.2, mulVec_zero]
    exact w276215 (S := ⊥) (fun a m b m' => by rw [(mt.2 b).1 m' a m]; exact funext fun _ => Rat.cast_zero)
      (f1 1 one_pos v (by rwa [pow_one])) (f1 1 one_pos w (by rwa [pow_one]))
  · rw [mulVec_mulVec, i, one_mulVec]
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end w581521.w380013.B
