module
public import P.M04227
public import P.M90723

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open v160468 Matrix

namespace w425428

variable {k : Type} [Field k] {𝒮 : w192698 k} {T A : Type} [CommRing T] [Algebra k T] [Field A]
  (M : v827334 𝒮 T) (y : T →+* A)

def v015178 (l : v493898 𝒮) (w : 𝒮.w042895 → A) : A :=
  (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
    (j.elim 0 fun b => M.w823243.v157218 y (M.w335355.v690442 (M.w823243.func (l.1 b)))) (l.2 i))
    none fun i => w (l.2 i)).det

def w383169 (l : v493898 𝒮) : (𝒮.w042895 → A) →ₗ[A] A where
  toFun := v015178 M y l
  map_add' w w' := by
    simp only [v015178]
    rw [show (fun i => (w + w') (l.2 i)) = (fun i => w (l.2 i)) + fun i => w' (l.2 i) from rfl,
      det_updateCol_add]
  map_smul' c w := by
    simp only [v015178, RingHom.id_apply, smul_eq_mul]
    rw [show (fun i => (c • w) (l.2 i)) = c • fun i => w (l.2 i) from rfl, det_updateCol_smul]

@[simp] theorem w020977 (l : v493898 𝒮) (w : 𝒮.w042895 → A) : w383169 M y l w = v015178 M y l w := rfl

theorem w050824 (l : v493898 𝒮) (ω : M.w335355.w382262) : y (w238639 M l ω) = v015178 M y l (M.w823243.v157218 y ω) := by
  rw [w861498, RingHom.map_det, v015178]
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply, w194980.w428298.v157218]

theorem w519222 (l : v493898 𝒮) (ω : M.w335355.w382262) :
    y (w238639 M l ω) = w383169 M y l (M.w823243.v157218 y ω) := by
  rw [w020977, w050824]

end w425428

open w425428 in
public theorem w434201 : w425428 := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hP A _ x f I ξ ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ w713276
  obtain ⟨δ, w287526, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).w335355.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have : CharP A p := charP_of_injective_ringHom (f := y.comp (algebraMap k (𝒜.Loc a)))
    (y.comp (algebraMap k (𝒜.Loc a))).injective p
  simp only [map_mul] at w713276
  obtain ⟨hW, hD⟩ := mul_ne_zero_iff.mp w713276
  obtain ⟨Ψ, w886878, w694793⟩ := w439130.w611278.v160468.w792530 p _ _ _ _ _ _ _ _ (𝒜.loc a).w335355
  obtain ⟨ω, hω⟩ := 𝒜.split a
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 𝒮.dim → (𝒮.w042895 → A) →ₗ[A] A, ∀ b v, Φ b v = ∑ L, v L * e (Ψ b (ω L)) :=
    ⟨fun b =>
      { toFun := fun v => ∑ L, v L * e (Ψ b (ω L))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have w107972 : ∀ b ϑ, Φ b ((𝒜.loc a).w823243.v157218 y ϑ) = e (Ψ b ϑ) := by
    intro b ϑ
    conv_rhs => rw [hω ϑ, map_sum, map_sum]
    simp [hΦ, w194980.w428298.v157218, Algebra.smul_def, he]
  obtain ⟨w, w381514⟩ : ∃ w : Fin 𝒮.dim → 𝒮.w042895 → A, ∀ a', w a' = (𝒜.loc a).w823243.v157218 y (w287526 f a') +
      ∑ i, ξ i • (𝒜.loc a).w823243.v157218 y (ϖ f i a') := ⟨_, fun _ => rfl⟩
  have hε : y ((𝒜.loc a).w335355.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).w698718, map_pow, hy]
    exact pow_ne_zero p hW
  have hw : ∀ a' b, Φ b (w a') =
      if a' = b then y ((𝒜.loc a).w335355.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) else 0 := by
    intro a' b
    simp [w381514, map_sum, w107972, w694793 _ _ _ (hϖ f).1, w694793 _ _ _ ((hϖ f).2 _), he, apply_ite y]
  obtain ⟨c, hc⟩ : ∃ c : Fin 𝒮.dim → Fin 𝒮.dim → A, ∀ j b,
      c j b = y ((𝒜.loc a).w335355.base ((η.loc a).η (I j) b)) ^ p := ⟨_, fun _ _ => rfl⟩
  have w619250 : ∀ j l, x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i =
      w383169 (𝒜.loc a) y l (∑ a', c j a' • w a') := by
    intro j l
    obtain ⟨h0, h1⟩ := hPl l f (I j)
    simp only [← hy, h0, h1, w158790, map_sum, map_mul, map_pow, w519222, hc, w381514, map_add,
      map_smul, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.linearIndependent_iff]
  intro lam w605702
  obtain ⟨w847231, w133151⟩ : ∃ w847231 : 𝒮.w042895 → A, w847231 = ∑ j, lam j • ∑ a', c j a' • w a' := ⟨_, rfl⟩
  have w579418 : ∀ l, v015178 (𝒜.loc a) y l w847231 = 0 := by
    intro l
    have h := congrFun w605702 l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w619250, Pi.zero_apply] at h
    rw [← w020977, w133151, map_sum]
    simpa only [map_smul, smul_eq_mul] using h
  have w477261 : w847231 ∈ Submodule.span A
      (Set.range fun b => (𝒜.loc a).w823243.v157218 y ((𝒜.loc a).w335355.v690442 ((𝒜.loc a).w823243.func (β b)))) := by
    by_contra hn
    have hli : LinearIndependent A fun o : Option (Fin 𝒮.rank) => o.elim w847231 fun b =>
        (𝒜.loc a).w823243.v157218 y ((𝒜.loc a).w335355.v690442 ((𝒜.loc a).w823243.func (β b))) :=
      linearIndependent_option.mpr ⟨hβ, hn⟩
    obtain ⟨γ, hγ⟩ := w439130.w611278.v160468.w274029 A _ _ _ hli
    apply hγ
    have h := w579418 (β, γ)
    rw [v015178] at h
    convert h using 2
    ext i j
    cases j <;> simp [updateCol_apply]
  have w441061 : ∀ b, Φ b w847231 = 0 := fun b => LinearMap.mem_ker.mp <| (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [w107972, w886878, map_zero]))) w477261
  have w952903 : ∀ b, ∑ j, lam j * c j b = 0 := by
    intro b
    have h := w441061 b
    simp only [w133151, map_sum, map_smul, hw, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h' : (∑ j, lam j * c j b) * y ((𝒜.loc a).w335355.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) = 0 := by
      rw [Finset.sum_mul]
      simpa only [mul_assoc] using h
    exact (mul_eq_zero.mp h').resolve_right hε
  have w557112 : (Matrix.of fun j b => c j b).det ≠ 0 := by
    have hC : (Matrix.of fun j b => c j b) = (frobenius A p).mapMatrix
        ((y.comp (𝒜.loc a).w335355.base).mapMatrix (Matrix.of fun i => (η.loc a).η (I i))) := by
      ext j b
      simp [hc, frobenius_def]
    rw [hC, ← RingHom.map_det, ← RingHom.map_det, (η.loc a).det_eq I, RingHom.comp_apply,
      (𝒜.loc a).w698718, hy, frobenius_def]
    exact pow_ne_zero p hD
  have w573381 : lam ᵥ* (Matrix.of fun j b => c j b) = 0 := by
    ext b
    simpa [vecMul, dotProduct] using w952903 b
  intro j
  simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero w557112 w573381) j
