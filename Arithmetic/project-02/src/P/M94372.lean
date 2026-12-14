module
public import P.M85583
public import P.M67905
public import P.M78302

@[expose] public section

noncomputable section
namespace w387988.w430892.w047818
open MvPolynomial TensorProduct

namespace v922250

theorem w022380 (k E K₀ K : Type) [Field k] [Field E] [IsAlgClosed E] [Field K₀] [Field K]
    [Algebra k E] [Algebra E K₀] [Algebra E K] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (i' : K →ₐ[E] K₂), ∀ (g₀ : K₀ ≃ₐ[E] K₀) (g : K ≃ₐ[E] K),
        ∃ σ : K₂ →ₐ[E] K₂, (∀ x, σ (i x) = i (g₀ x)) ∧ ∀ y, σ (i' y) = i' (g y) := by
  haveI := w883088.w650454 (E := E) (A := K₀) (B := K)
  letI : Algebra k (FractionRing (K₀ ⊗[E] K)) :=
    ((algebraMap E (FractionRing (K₀ ⊗[E] K))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K₀ ⊗[E] K), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K₀ →ₐ[E] K₀ ⊗[E] K),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K →ₐ[E] K₀ ⊗[E] K),
    fun g₀ g => ?_⟩
  let e : K₀ ⊗[E] K ≃ₐ[E] K₀ ⊗[E] K := Algebra.TensorProduct.congr g₀ g
  let σ : FractionRing (K₀ ⊗[E] K) ≃+* FractionRing (K₀ ⊗[E] K) :=
    IsFractionRing.ringEquivOfRingEquiv (e : K₀ ⊗[E] K ≃+* K₀ ⊗[E] K)
  have hσ : ∀ t, σ (algebraMap (K₀ ⊗[E] K) _ t) = algebraMap _ (FractionRing (K₀ ⊗[E] K)) (e t) := fun t =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ t
  refine ⟨{ (σ : FractionRing (K₀ ⊗[E] K) →+* FractionRing (K₀ ⊗[E] K)) with
    commutes' := fun c => ?_ }, fun x => ?_, fun y => ?_⟩
  · rw [IsScalarTower.algebraMap_apply E (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K))]
    show σ _ = _
    rw [hσ, e.commutes]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (x ⊗ₜ[E] (1 : K))) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (g₀ x ⊗ₜ[E] (1 : K))
    rw [hσ]
    simp [e]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] y)) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] g y)
    rw [hσ]
    simp [e]

theorem w236424 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : κ → ι → F) (u : ι → F) (h : ∀ β : ι → F, (∀ k, ∑ j, β j * A k j = 0) → ∑ j, β j * u j = 0) :
    ∃ ℓ : κ → F, ∀ j, u j = ∑ k, ℓ k * A k j := by
  let f : (ι → F) →ₗ[F] (κ → F) := LinearMap.pi fun k => ∑ j, A k j • LinearMap.proj j
  let g : Module.Dual F (ι → F) := ∑ j, u j • LinearMap.proj j
  have hf : ∀ β k, f β k = ∑ j, β j * A k j := fun β k => by
    simp [f, LinearMap.sum_apply, mul_comm]
  have hg : ∀ β, g β = ∑ j, β j * u j := fun β => by
    simp [g, LinearMap.sum_apply, mul_comm]
  have hmem : g ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro β hβ
    rw [hg]
    exact h β fun k => by rw [← hf]; exact congrFun (LinearMap.mem_ker.1 hβ) k
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨fun k => φ (Pi.single k 1), fun j => ?_⟩
  have h1 : g (Pi.single j 1) = φ (f (Pi.single j 1)) := by rw [← hφ]; rfl
  have h2 : f (Pi.single j 1) = ∑ k, A k j • Pi.single k 1 := by
    funext k'
    rw [hf]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hg, h2, map_sum] at h1
  simpa [Pi.single_apply, mul_comm] using h1

theorem w047968 {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L]
    [Algebra E M] (i : L →ₐ[E] M) {n : ℕ} {t : Fin n → L} (ht : IsTranscendenceBasis E t)
    (v : Fin n → Derivation E L L) (w573381 : ∀ a b, v a (t b) = if a = b then 1 else 0) (D : Derivation E M M)
    (f : L) : D (i f) = ∑ a, D (i (t a)) * i (v a f) := by
  letI : Algebra L M := i.toRingHom.toAlgebra
  haveI : IsScalarTower E L M := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  exact w883088.w973886 ht v w573381 D f

end v922250

namespace v922250

theorem w268920 {E L : Type} [Field E] [Field L] [Algebra E L] {n : ℕ} (β : Fin n → L)
    (v : Fin n → Derivation E L L) (x : L) : (∑ m, β m • v m) x = ∑ m, β m * v m x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := L) (M := L)) (fun m => β m • v m)
    Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem w435602 {E M ι : Type} [Field E] [Field M] [Algebra E M] {g : ℕ} (lam : Fin g → E)
    (w : ι → Fin g → M) (hw : ∀ j, ∑ a, lam a • w j a = 0) {x : Fin g → M}
    (hx : x ∈ Submodule.span M (Set.range w)) : ∑ a, lam a • x a = 0 := by
  let φ : (Fin g → M) →ₗ[M] M := ∑ a, algebraMap E M (lam a) • LinearMap.proj a
  have hφ : ∀ z, φ z = ∑ a, lam a • z a := fun z => by
    simp [φ, LinearMap.sum_apply, Algebra.smul_def]
  have hle : Submodule.span M (Set.range w) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact LinearMap.mem_ker.2 ((hφ _).trans (hw j)))
  exact (hφ x).symm.trans (LinearMap.mem_ker.1 (hle hx))

end v922250

variable (S : w192698) {K K₀ K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

namespace v922250

theorem w070534 (i : K₀ →ₐ[S.E] K₂) {n : ℕ} {t : Fin n → K₀} (ht : IsTranscendenceBasis S.E t)
    (v : Fin n → Derivation S.E K₀ K₀) (w573381 : ∀ a b, v a (t b) = if a = b then 1 else 0)
    (D : Derivation S.E K₂ K₂) (P : S.G.v294081 K₀) (a : Fin S.ω.g) :
    S.w911943 D (S.G.map S.homogeneous (i.restrictScalars S.k) P) a =
      ∑ m, D (i (t m)) * i (S.w911943 (v m) P a) := by
  obtain ⟨o, x, ho, hx⟩ := w473788.v294081.w940428 S.homogeneous P
  have w152338 : S.ω.w402805 o fun l => (i.restrictScalars S.k) (x l) :=
    ⟨ho.1, show i (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [w883088.w075495, ho.2.2 j, map_zero]⟩
  simp only [w192698.w911943]
  rw [S.G.w326862 S.homogeneous a _ (S.G.w508735 S.homogeneous _ hx) w152338]
  have hv' : ∀ m, S.G.v489398 S.homogeneous a ((v m).restrictScalars S.k) P =
      S.ω.v080867 a o x ((v m).restrictScalars S.k) := fun m => S.G.w326862 S.homogeneous a _ hx ho
  simp only [hv', w473788.v080867, Derivation.restrictScalars_apply, w883088.w075495,
    AlgHom.restrictScalars_apply]
  have hD : ∀ l, D (i (x l)) = ∑ m, D (i (t m)) * i (v m (x l)) := fun l =>
    w047968 i ht v w573381 D (x l)
  simp only [hD, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (aeval fun l => i (x l)) (S.ω.c a o l) = i (aeval x (S.ω.c a o l)) from
    w883088.w075495 (i.restrictScalars S.k) x _]
  ring

end v922250

namespace v922250

theorem w124009 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (f : K₀ →ₐ[S.E] L) (c : S.G.v294081 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K₀ c) = S.const L c := by
  unfold w192698.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.v708928, e]

theorem v639987 (Y : S.G.v294081 K) (w294601 : S.w788159 Y Y) (Z : S.G.v294081 K₀) (w512847 : S.v129616 Z) {c : K₀}
    (hc : ∀ D : Derivation S.E K₀ K₀, w255565 S Y D Z → D c = 0) (i : K₀ →ₐ[S.E] K₂) (i' : K →ₐ[S.E] K₂)
    (D : Derivation S.E K₂ K₂)
    (hD : S.w911943 D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) =
      S.w911943 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)) : D (i c) = 0 := by
  classical
  obtain ⟨o, ζ, ho, hζ, htop⟩ := w512847
  obtain ⟨n, t, ht⟩ := w671996.w741882 (E := S.E) (C := K₀) (K := K₀) htop
  obtain ⟨bv, hbv⟩ := w671996.w996701 (E := S.E) (C := K₀) (K := K₀) ht
  obtain ⟨w098071, p, e, lam, -, hNe, w605702⟩ := S.w308571 Y
  have he : ∀ j, ∃ D' : Derivation S.E K K, S.w911943 D' Y = fun a => algebraMap S.E K (e j a) :=
    fun j => (hNe (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have w326079 : ∀ k (w : Fin S.ω.g → S.E),
      (∃ D' : Derivation S.E K K, S.w911943 D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, lam k a * w a = 0 := by
    intro k w hw
    have h1 := (w605702 S.E w).2 (by simpa using (hNe w).1 hw) k
    simpa [smul_eq_mul] using h1
  have hY' : ∀ w952561 : Fin S.ω.g → S.E, (∀ w : Fin S.ω.g → S.E,
      (∃ D' : Derivation S.E K K, S.w911943 D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, w952561 a * w a = 0) →
      ∑ a, w952561 a • S.w911943 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y) a = 0 := by
    intro w952561 w078144
    have hmem := (S.w252547 i' (fun _ : Unit => Y)
      (fun _ => S.w911943 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y))).1 ⟨D, fun _ => rfl⟩
    have w455385 := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := K₂) (φ := fun _ : Unit => Fin S.ω.g → K₂) ()) hmem
    rw [Submodule.map_span, ← Set.range_comp] at w455385
    refine w435602 w952561 _ (fun D' => ?_) w455385
    simp only [Function.comp_apply, LinearMap.proj_apply]
    rw [show ∑ a, w952561 a • i' (S.w911943 D' Y a) = i' (∑ a, w952561 a • S.w911943 D' Y a) by
      simp [map_sum, map_smul], w294601 w952561 w078144 D', map_zero]
  have hZ' : ∀ k, ∑ a, lam k a • S.w911943 D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) a = 0 :=
    fun k => by rw [hD]; exact hY' (lam k) (w326079 k)
  have w863052 : ∀ (β : Fin n → K₀) a, S.w911943 (∑ m, β m • bv m) Z a = ∑ m, β m * S.w911943 (bv m) Z a := by
    intro β a
    simp only [w192698.w911943]
    rw [S.G.w326862 S.homogeneous a _ hζ ho]
    have hv' : ∀ m, S.G.v489398 S.homogeneous a ((bv m).restrictScalars S.k) Z =
        S.ω.v080867 a o ζ ((bv m).restrictScalars S.k) := fun m => S.G.w326862 S.homogeneous a _ hζ ho
    simp only [hv', w473788.v080867, Derivation.restrictScalars_apply, w268920, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  set A : Fin p → Fin n → K₀ := fun k m => ∑ a, lam k a • S.w911943 (bv m) Z a
  have w908846 : ∀ β : Fin n → K₀, (∀ k, ∑ m, β m * A k m = 0) → ∑ m, β m * bv m c = 0 := by
    intro β hβ
    have w495259 : w255565 S Y (∑ m, β m • bv m) Z := by
      intro w952561 w078144
      have w217862 : S.w911943 (∑ m, β m • bv m) Z ∈
          Submodule.span K₀ (Set.range fun j a => algebraMap S.E K₀ (e j a)) := by
        refine (w605702 K₀ _).1 fun k => ?_
        rw [← hβ k]
        simp only [w863052, A, Finset.smul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm]
      refine w435602 w952561 _ (fun j => ?_) w217862
      rw [show ∑ a, w952561 a • algebraMap S.E K₀ (e j a) = algebraMap S.E K₀ (∑ a, w952561 a * e j a) by
        simp [map_sum, Algebra.smul_def], w078144 (e j) (he j), map_zero]
    have h1 := hc _ w495259
    rwa [w268920] at h1
  obtain ⟨ℓ, hℓ⟩ := w236424 A (fun m => bv m c) w908846
  have hk : ∀ k, ∑ m, D (i (t m)) * i (A k m) = 0 := by
    intro k
    rw [← hZ' k]
    simp only [w070534 S i ht (fun m => bv m) hbv D Z, A, map_sum, map_smul, Finset.smul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm]
  rw [w047968 i ht (fun m => bv m) hbv D c]
  calc ∑ m, D (i (t m)) * i (bv m c) = ∑ m, D (i (t m)) * i (∑ k, ℓ k * A k m) :=
        Finset.sum_congr rfl fun m _ => by rw [← hℓ m]
    _ = ∑ k, i (ℓ k) * ∑ m, D (i (t m)) * i (A k m) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    _ = 0 := by simp [hk]

end v922250

variable (S : w192698) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem w170262 (Y : S.G.v294081 K) (hY : S.v129616 Y) (w294601 : S.w788159 Y Y) (S₀ : AddSubgroup (S.G.v294081 S.E))
    (w052208 : S.w213036 Y = S₀) (w209012 : v140306 S₀) (Z : S.G.v294081 K₀) (w512847 : S.v129616 Z)
    (w060562 : S₀ ≤ S.w885065 Z) (Ψ : S.G.v294081 K₀) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K₀} (hy : Ψ.v753664 y)
    (hb : y b = 1) (w492350 : ∀ D : Derivation S.E K₀ K₀, w255565 S Y D Z → ∀ l, D (y l) = 0)
    {s : S.G.v294081 S.E} (hs : s ∈ S₀) (f : K₀ ≃ₐ[S.E] K₀)
    (hf : S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ := by
  classical
  have hsY : ∀ s' ∈ S₀, s' ∈ S.w885065 Y := fun s' hs' => by
    rw [S.w594019]
    intro p hp
    rw [w052208] at hp ⊢
    exact S₀.add_mem hp hs'
  obtain ⟨w002717, w486499⟩ := w192698.v129616.w428862 S w512847
  obtain ⟨w287581, w115762⟩ := w192698.v129616.w428862 S hY
  obtain ⟨K₂, _, _, _, _, i, i', hσ⟩ := v922250.w022380 S.k S.E K₀ K
  set W := S.G.map S.homogeneous (i.restrictScalars S.k) Z - S.G.map S.homogeneous (i'.restrictScalars S.k) Y
    with hW
  obtain ⟨o', w, hwo, hw⟩ := w473788.v294081.w940428 S.homogeneous W
  set F := IntermediateField.adjoin S.E (Set.range w)
  haveI : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap S.E F).injective
  have w619246 : ∀ s' (hs' : s' ∈ S₀), ∃ σ : K₂ →ₐ[S.E] K₂,
      (∀ x, σ (i x) = i (w002717 (.ofAdd ⟨s', w060562 hs'⟩) x)) ∧ ∀ a ∈ F, σ a = a := by
    intro s' hs'
    obtain ⟨σ, hσi, w603590⟩ := hσ (w002717 (.ofAdd ⟨s', w060562 hs'⟩)) (w287581 (.ofAdd ⟨s', hsY s' hs'⟩))
    refine ⟨σ, hσi, ?_⟩
    have w485397 : S.G.map S.homogeneous (σ.restrictScalars S.k) W = W := by
      have e1 : (σ.restrictScalars S.k).comp (i.restrictScalars S.k) = (i.restrictScalars S.k).comp
          (((w002717 (.ofAdd ⟨s', w060562 hs'⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
        AlgHom.ext hσi
      have e2 : (σ.restrictScalars S.k).comp (i'.restrictScalars S.k) = (i'.restrictScalars S.k).comp
          (((w287581 (.ofAdd ⟨s', hsY s' hs'⟩) : K ≃ₐ[S.E] K) : K →ₐ[S.E] K).restrictScalars S.k) :=
        AlgHom.ext w603590
      rw [hW, map_sub, S.G.v708928, S.G.v708928, e1, e2, ← S.G.v708928, ← S.G.v708928, w486499, w115762, map_add, map_add,
        v922250.w124009, v922250.w124009]
      abel
    have hfix : ∀ l, σ (w l) = w l := by
      have h1 := S.G.w508735 S.homogeneous (σ.restrictScalars S.k) hw
      rw [w485397] at h1
      obtain ⟨u, -, he⟩ := hw.w317189 h1
      have hu : u = 1 := by
        have := congrFun he o'
        simp only [hwo.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one, AlgHom.restrictScalars_apply] at this
        exact this.symm
      intro l
      have := congrFun he l
      simpa [hu] using this
    intro a ha
    have hle : Algebra.adjoin S.E (Set.range w) ≤ AlgHom.equalizer σ (AlgHom.id S.E K₂) :=
      Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hfix l
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    have h₁ : σ a₁ = a₁ := hle ha₁
    have h₂ : σ a₂ = a₂ := hle ha₂
    rw [map_div₀, h₁, h₂]
  have hderiv : ∀ l, ∀ D : Derivation S.E K₂ K₂, (∀ a ∈ F, D a = 0) → D (i (y l)) = 0 := by
    intro l D hDF
    refine v922250.v639987 S Y w294601 Z w512847 (fun D' hD' => w492350 D' hD' l) i i' D ?_
    have w547309 : S.w911943 D W = 0 := by
      funext a
      simp only [w192698.w911943, Pi.zero_apply]
      rw [S.G.w326862 S.homogeneous a _ hw hwo]
      simp only [w473788.v080867, Derivation.restrictScalars_apply]
      exact Finset.sum_eq_zero fun l _ => by
        rw [hDF _ (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩), mul_zero]
    have hWY : W + S.G.map S.homogeneous (i'.restrictScalars S.k) Y = S.G.map S.homogeneous (i.restrictScalars S.k) Z :=
      by rw [hW]; exact sub_add_cancel _ _
    have h1 := w866150 S D W (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)
    rwa [hWY, w547309, zero_add] at h1
  have w972530 : ∀ l s' (hs' : s' ∈ S₀), w002717 (.ofAdd ⟨s', w060562 hs'⟩) (y l) = y l := by
    intro l
    obtain ⟨μ, hμ, w592142⟩ : IsAlgebraic F (i (y l)) :=
      w671996.w832477 (E := F) (K := K₂) fun D =>
        hderiv l (D.restrictScalars S.E) fun a ha => D.map_algebraMap ⟨a, ha⟩
    let τ' : Multiplicative S₀ →* (K₀ ≃ₐ[S.E] K₀) :=
      w002717.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion w060562))
    have hroots : {θ : K₂ | Polynomial.aeval θ μ = 0}.Finite := by
      have hm : μ.map (algebraMap F K₂) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F K₂).injective).2 hμ
      refine ((μ.map (algebraMap F K₂)).roots.toFinset.finite_toSet).subset fun θ hθ => ?_
      simp only [Set.mem_setOf_eq] at hθ
      simp [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hθ]
    have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • y l).Finite := by
      refine (hroots.preimage i.injective.injOn).subset ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨σ, hσi, w001928⟩ := w619246 _ (Multiplicative.toAdd b).2
      show Polynomial.aeval (i (τ' b • y l)) μ = 0
      have hb : τ' b • y l = w002717 (.ofAdd ⟨_, w060562 (Multiplicative.toAdd b).2⟩) (y l) := rfl
      let w571368 : K₂ →ₐ[F] K₂ := { σ.toRingHom with commutes' := fun a => w001928 a a.2 }
      have w466155 : σ (i (y l)) = w571368 (i (y l)) := rfl
      rw [hb, ← hσi, w466155, Polynomial.aeval_algHom_apply, w592142, map_zero]
    intro s' hs'
    exact v140306.v938846 w209012 τ' hfin (.ofAdd ⟨s', hs'⟩)
  have hfτ : (f : K₀ →ₐ[S.E] K₀) = (w002717 (.ofAdd ⟨s, w060562 hs⟩) : K₀ →ₐ[S.E] K₀) :=
    w192698.w382609.v129616.v970391 S w512847 (by rw [hf, w486499])
  have hfy : (fun l => ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (y l)) = y := by
    funext l
    rw [AlgHom.restrictScalars_apply, hfτ]
    exact w972530 l s hs
  have h1 := S.G.w508735 S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) hy
  rw [hfy] at h1
  exact w473788.v294081.v753664.ext h1 hy

end w387988.w430892.w047818
