import Mathlib
import P.M39459
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w176804 (R : Type) [Field R] : w772616 g r R →ₗ[R] w772616 g r R →ₗ[R] w599178 r R := LinearMap.mk₂ R w601501
  (fun a b c => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem w853254 {R : Type} [Field R] (x y : w772616 g r R) : w176804 R x y = w601501 x y := rfl
theorem w063415 {R : Type} [Field R] (x y : w772616 g r R) : w601501 x y = -w601501 y x := (neg_sub _ _).symm
theorem w419177 {R : Type} [Field R] (x : w772616 g r R) : w601501 x x = 0 := sub_self _
theorem w192163 (R : Type) [CommRing R] (γ δ : w467740 g) : w154094 R (γ * δ) = w154094 R γ * w154094 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem w081574 (R : Type) [CommRing R] : w154094 R (1 : w467740 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w994687 {K m n V : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [AddCommGroup V]
    [Module K V] (μ : Matrix m n K →ₗ[K] V) (x : Matrix m n K) :
    μ x = ∑ a : m × n, x a.1 a.2 • μ (single a.1 a.2 1) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [Fintype.sum_prod_type, map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem w615601 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ ∀ x ∈ W, P x = x := by
  obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨W.subtype ∘ₗ f, fun x => (f x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, hx⟩)⟩

section
variable {Γ : Type} [Group Γ] {π : Γ →* w467740 g}

omit [Group Γ] in
theorem w473002 {S ι : Type} [Fintype ι] [SetLike S (Γ → ℚ)] [AddSubmonoidClass S (Γ → ℚ)] {A : S} {f : ι → Γ → ℚ}
    (h : ∀ i, f i ∈ A) : (fun γ => ∑ i, f i γ) ∈ A := by
  have h1 := sum_mem (S := A) (t := Finset.univ) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem w107541 (a : ℚ) : (fun _ => a) ∈ v010477 π := (v010477 π).algebraMap_mem a
theorem w340233 {f f' : Γ → ℚ} (h : f ∈ v010477 π) (h' : f' ∈ v010477 π) : (fun γ => f γ * f' γ) ∈ v010477 π := mul_mem h h'
theorem w305053 {f f' : Γ → ℚ} (h : f ∈ v010477 π) (h' : f' ∈ v010477 π) : (fun γ => f γ + f' γ) ∈ v010477 π := add_mem h h'
theorem w820338 {f f' : Γ → ℚ} (h : f ∈ v010477 π) (h' : f' ∈ v010477 π) : (fun γ => f γ - f' γ) ∈ v010477 π := sub_mem h h'
theorem w698356 {S : Type} [SetLike S (Γ → ℚ)] {A : S} {f f' : Γ → ℚ} (h : f ∈ A) (e : ∀ γ, f' γ = f γ) : f' ∈ A :=
  (funext e : f' = f) ▸ h
def w201609 (π : Γ →* w467740 g) {m n : Type} (x : Γ → Matrix m n ℚ) : Prop := ∀ i j, (fun γ => x γ i j) ∈ v010477 π
theorem w845401 : w201609 π fun γ => w154094 ℚ (π γ) := fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩
theorem w281734 {m n : Type} (x : Matrix m n ℚ) : w201609 π fun _ => x := fun _ _ => w107541 _
theorem w201609.mul {m n k : Type} [Fintype n] {x : Γ → Matrix m n ℚ} {y : Γ → Matrix n k ℚ} (h : w201609 π x) (h' : w201609 π y) :
    w201609 π fun γ => x γ * y γ := fun i j => w473002 fun l => w340233 (h i l) (h' l j)
theorem w201609.w002935 {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : w201609 π x)
    {μ : Γ → Matrix m n ℚ →ₗ[ℚ] ℚ} (hμ : ∀ y, (fun γ => μ γ y) ∈ v010477 π) : (fun γ => μ γ (x γ)) ∈ v010477 π := by
  classical
  exact w698356 (w473002 fun a : m × n => w340233 (h a.1 a.2) (hμ (single a.1 a.2 1))) fun γ => w994687 _ _
theorem w201609.v957874 {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : w201609 π x)
    (μ : Matrix m n ℚ →ₗ[ℚ] ℚ) : (fun γ => μ (x γ)) ∈ v010477 π := h.w002935 (μ := fun _ => μ) fun _ => w107541 _

theorem w047193 {f : Γ → ℚ} (hf : f ∈ v010477 π) : ∃ (ι : Type) (_ : Fintype ι) (u w : ι → Γ → ℚ),
    (∀ k, u k ∈ v010477 π ∧ w k ∈ v010477 π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨w768082 g, inferInstance, fun k γ => w154094 ℚ (π γ) a.1 k, fun k γ => w154094 ℚ (π γ) k a.2,
      fun k => ⟨w845401 _ _, w845401 _ _⟩, fun γ δ => by
        rw [← Matrix.mul_apply, ← w192163, ← map_mul]; rfl⟩
  | algebraMap a =>
    exact ⟨Unit, inferInstance, fun _ _ => a, fun _ _ => 1, fun _ => ⟨w107541 _, w107541 _⟩, fun γ δ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', w860464, h2'⟩ := hy
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim u u', Sum.elim w w', ?_, fun γ δ => ?_⟩
    · rintro (k | k)
      exacts [h1 k, w860464 k]
    · rw [Fintype.sum_sum_type, Pi.add_apply, h2, h2']; rfl
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', w860464, h2'⟩ := hy
    refine ⟨ι × ι', inferInstance, fun k γ => u k.1 γ * u' k.2 γ, fun k γ => w k.1 γ * w' k.2 γ,
      fun k => ⟨w340233 (h1 _).1 (w860464 _).1, w340233 (h1 _).2 (w860464 _).2⟩, fun γ δ => ?_⟩
    rw [Fintype.sum_prod_type, Pi.mul_apply, h2, h2', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem w353983 {f : Γ → ℚ} (hf : f ∈ v010477 π) (δ : Γ) : (fun γ => f (γ * δ)) ∈ v010477 π :=
  let ⟨_, _, _, _, h1, h2⟩ := w047193 hf
  w698356 (w473002 fun k => w340233 (h1 k).1 (w107541 _)) fun γ => h2 γ δ
theorem w597685 {f : Γ → ℚ} (hf : f ∈ v010477 π) (δ : Γ) : (fun γ => f (δ * γ)) ∈ v010477 π :=
  let ⟨_, _, _, _, h1, h2⟩ := w047193 hf
  w698356 (w473002 fun k => w340233 (w107541 _) (h1 k).2) fun γ => h2 δ γ
theorem w383128 {f : Γ → ℚ} (hf : f ∈ v010477 π) : (fun γ => f γ⁻¹) ∈ v010477 π := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have h : w201609 π fun γ => (-J (Fin g) ℤ).map (Int.castRingHom ℚ) * (w154094 ℚ (π γ))ᵀ *
        (J (Fin g) ℤ).map (Int.castRingHom ℚ) :=
      ((w281734 _).mul fun i j => w845401 j i).mul (w281734 _)
    refine w698356 (h a.1 a.2) fun γ => ?_
    have e : (w154094 ℚ (π γ))ᵀ = ((π γ).1ᵀ).map (Int.castRingHom ℚ) := rfl
    beta_reduce
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, ← SymplecticGroup.coe_inv, ← map_inv]
    rfl
  | algebraMap a => exact w107541 a
  | add x y _ _ hx hy => exact w305053 hx hy
  | mul x y _ _ hx hy => exact w340233 hx hy
end

theorem co : w872523 := fun _ _ _ _ f hf => by
  refine ⟨w383128 hf, fun δ δ' => w597685 (w353983 hf δ') δ, ?_⟩
  obtain ⟨ι, _, u, w, h1, h2⟩ := w047193 hf
  exact ⟨_, u ∘ (Fintype.equivFin ι).symm, w ∘ (Fintype.equivFin ι).symm, fun k => h1 _, fun γ δ => by
    rw [h2, ← Equiv.sum_comp (Fintype.equivFin ι).symm]; rfl⟩

theorem w333239 : w300114 := by
  intro g Γ _ π 𝒩 ι _ m t hmul hR hm hs δ₀
  classical
  choose κ _ u w h1 h2 using fun a => w047193 (hm a).1
  let Φ : ((Σ a, κ a) → ℚ) →ₗ[ℚ] Γ → ℚ := Fintype.linearCombination ℚ fun i γ => u i.1 i.2 γ * t i.1 γ
  have hΦ : ∀ δ γ, Φ (fun i => w i.1 i.2 δ) γ = ∑ a, m a (γ * δ) * t a γ := fun δ γ => by
    simp only [Φ, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_mul,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨P, hP1, hP2⟩ := w615601 (𝒩.comap Φ)
  have hw : ∀ δ, (fun i : Σ a, κ a => w i.1 i.2 δ) ∈ 𝒩.comap Φ := fun δ =>
    w698356 (A := 𝒩) (𝒩.sub_mem (hR _ hs δ) (w473002 fun a => hmul _ (w353983 (hm a).1 δ) _ ((hm a).2 δ))) fun γ => by
      rw [hΦ, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  refine w698356 (w473002 fun i : Σ a, κ a => hmul _ (w383128 (w353983 (h1 i.1 i.2).2 δ₀)) _
    (hP1 (Pi.single i 1))) fun γ => ?_
  have h3 := hΦ (γ⁻¹ * δ₀) γ
  rw [mul_inv_cancel_left, ← hP2 _ (hw _), pi_eq_sum_univ' (fun i : Σ a, κ a => w i.1 i.2 (γ⁻¹ * δ₀))] at h3
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  exact h3.symm

theorem w938861 : w301589 := by
  intro g r Γ _ π b K hM hb h
  obtain ⟨P, hP1, hP2⟩ := w615601 K
  obtain ⟨s, t, ht, hs⟩ := hM (Set.range fun (a : w613553 g × Fin r) γ => (b γ - P (b γ)) a.1 a.2) (Set.finite_range _) (by
    rintro _ ⟨a, rfl⟩
    exact h (entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ (LinearMap.id - P)) fun x hx => by simp [hP2 x hx])
  refine ⟨∑ δ ∈ s, t δ • b δ, fun γ => ?_⟩
  have e1 : b γ + w154094 ℚ (π γ) * ∑ δ ∈ s, t δ • b δ = ∑ δ ∈ s, t δ • b (γ * δ) := by
    simp only [hb, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul, Matrix.mul_sum, Matrix.mul_smul]
  have e2 : ∑ δ ∈ s, t δ • (b (γ * δ) - P (b (γ * δ))) = ∑ δ ∈ s, t δ • (b δ - P (b δ)) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hs _ ⟨(i, j), rfl⟩ γ
  simp only [smul_sub, Finset.sum_sub_distrib] at e2
  rw [e1, sub_eq_sub_iff_sub_eq_sub.1 e2]
  exact K.sub_mem (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _)) (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _))

section
variable {Γ : Type} [Group Γ] {π : Γ →* w467740 g} {b : Γ → w772616 g r ℚ} {c : Γ → w599178 r ℚ} {B : Submodule ℚ (w772616 g r ℚ)}
  {L : Sub r}

theorem w725154 (A : w399253 π b c B L) {μ : Γ → w772616 g r ℚ →ₗ[ℚ] ℚ} (hμ : ∀ x, (fun γ => μ γ x) ∈ v010477 π)
    (h : (fun γ => μ γ (b γ)) ∈ v010477 π) (δ : Γ) : ∀ x ∈ B, μ δ x = 0 := by
  have e : ∀ γ δ, μ δ (b γ) = ∑ a : w613553 g × Fin r, μ δ (single a.1 a.2 1) * b γ a.1 a.2 := fun γ δ => by
    rw [w994687]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine A.w561670 _ (w698356 (A := Subalgebra.toSubmodule (v010477 π)) (w333239 g Γ π _ (w613553 g × Fin r)
    (fun a γ => μ γ (single a.1 a.2 1)) (fun a γ => b γ a.1 a.2) (fun f hf n hn => (v010477 π).mul_mem hf hn)
    (fun n hn δ => w353983 hn δ) (fun a => ⟨hμ _, fun δ => ?_⟩) (w698356 h fun γ => (e γ γ).symm) δ) fun γ => e γ δ)
  exact w698356 ((w845401.mul (w281734 (b δ))) a.1 a.2) fun γ => by rw [A.w692588.w108574, Matrix.add_apply, add_sub_cancel_left]

theorem w907449 (A : w399253 π b c B L) (l : w599178 r ℚ →ₗ[ℚ] ℚ) (q : w772616 g r ℚ →ₗ[ℚ] w772616 g r ℚ →ₗ[ℚ] ℚ)
    {ν : Γ → w772616 g r ℚ →ₗ[ℚ] ℚ} {n : Γ → ℚ} (hν : ∀ x, (fun γ => ν γ x) ∈ v010477 π) (hn : n ∈ v010477 π)
    (h : ∀ γ, l (c γ) + q (b γ) (b γ) = ν γ (b γ) + n γ) : (∀ S ∈ L, l S = 0) ∧ ∀ x ∈ B, q x x = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : w772616 g r ℚ →ₗ[ℚ] w772616 g r ℚ →ₗ[ℚ] ℚ, ∀ x y, β x y = 2⁻¹ * l (w601501 x y) + q x y + q y x :=
    ⟨(2⁻¹ : ℚ) • (w176804 ℚ).compr₂ l + q + q.flip, fun _ _ => rfl⟩
  have hy : ∀ δ, w201609 π fun γ => w154094 ℚ (π γ) * b δ := fun δ => w845401.mul (w281734 _)
  have h1 : ∀ δ, ∀ x ∈ B, β x (b δ) = ν δ x - ν 1 x := by
    intro δ x hx
    have h2 := w725154 A (μ := fun γ => β.flip (w154094 ℚ (π γ) * b δ) - ν (γ * δ) + ν γ)
      (fun x => w305053 (w820338 ((hy δ).v957874 (β x)) (w353983 (hν x) δ)) (hν x))
      (w698356 (w820338 (w820338 (w305053 ((hy δ).w002935 (μ := fun γ => ν (γ * δ)) fun x => w353983 (hν x) δ)
        (w820338 (w353983 hn δ) hn)) (w107541 (l (c δ))))
        ((hy δ).w002935 (μ := fun γ => q (w154094 ℚ (π γ) * b δ)) fun x => (hy δ).v957874 (q.flip x))) fun γ => by
        have e1 := h (γ * δ)
        have e2 := h γ
        rw [A.w692588.w040872, A.w692588.w108574] at e1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, hβ,
          smul_eq_mul] at e1 ⊢
        linarith) 1 x hx
    simp only [map_one, w081574, Matrix.one_mul, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply] at h2
    linarith
  have h2 : ∀ x ∈ B, ∀ y ∈ B, β x y = 0 := fun x hx =>
    A.w561670 _ (w698356 (w820338 (hν x) (w107541 (ν 1 x))) fun δ => h1 δ x hx)
  have h3 : ∀ x ∈ B, q x x = 0 := fun x hx => by
    have := h2 x hx x hx
    rw [hβ, w419177, map_zero] at this
    linarith
  have h4 : ∀ x ∈ B, ∀ y ∈ B, l (w601501 x y) = 0 := fun x hx y hy => by
    have e1 := h2 x hx y hy
    have e2 := h2 y hy x hx
    rw [hβ] at e1 e2
    rw [w063415 y x, map_neg] at e2
    linarith
  have h5 : ∀ γ, l (c γ) = ν 1 (b γ) + n γ := fun γ => by
    have e1 := h γ
    have e2 := h1 γ _ (A.mem γ).1
    rw [h2 _ (A.mem γ).1 _ (A.mem γ).1] at e2
    rw [h3 _ (A.mem γ).1] at e1
    linarith
  have w911673 : ∀ γ δ, ν 1 (w154094 ℚ (π γ) * b δ) - ν 1 (b δ) = n γ + n δ - n (γ * δ) := fun γ δ => by
    have e1 := h5 (γ * δ)
    rw [A.w692588.w040872, A.w692588.w108574, map_add, map_add, map_add, map_smul, h4 _ (A.mem γ).1 _ (A.w006465 γ _ (A.mem δ).1),
      smul_zero, h5, h5] at e1
    linarith
  have h7 : ∀ γ δ, n (γ * δ) = n γ + n δ := fun γ δ => by
    have e1 : ν 1 (w154094 ℚ (π γ) * b δ) - ν 1 (b δ) = 0 :=
      A.w561670 (ν 1 ∘ₗ mulLeftLinearMap (Fin r) ℚ (w154094 ℚ (π γ)) - ν 1)
        (w698356 (w820338 (w305053 (w107541 (n γ)) hn) (w597685 hn γ)) fun δ => w911673 γ δ) _ (A.mem δ).1
    linarith [w911673 γ δ]
  obtain ⟨s, t, ht, hs⟩ := A.mean {n} (Set.finite_singleton _) (Set.singleton_subset_iff.2 hn)
  refine ⟨A.w876437 l (-ν 1) h4 fun γ => ?_, h3⟩
  have e1 := hs n rfl γ
  simp only [h7, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht] at e1
  rw [h5, LinearMap.neg_apply]
  linarith

def w966260 (π : Γ →* w467740 g) (b : Γ → w772616 g r ℚ) : Submodule ℚ (Γ → ℚ) where
  carrier := {f | ∃ ν : Γ → w772616 g r ℚ →ₗ[ℚ] ℚ, (∀ x, (fun γ => ν γ x) ∈ v010477 π) ∧
    ∃ n ∈ v010477 π, ∀ γ, f γ = ν γ (b γ) + n γ}
  zero_mem' := ⟨0, fun _ => w107541 0, 0, zero_mem _, fun _ => by simp⟩
  add_mem' := fun ⟨ν, h1, n, h2, h3⟩ ⟨ν', w860464, n', h2', w977972⟩ =>
    ⟨ν + ν', fun x => w305053 (h1 x) (w860464 x), n + n', add_mem h2 h2', fun γ => by
      simp only [Pi.add_apply, LinearMap.add_apply, h3, w977972]; ring⟩
  smul_mem' := fun a _ ⟨ν, h1, n, h2, h3⟩ =>
    ⟨a • ν, fun x => w340233 (w107541 a) (h1 x), a • n, (v010477 π).smul_mem h2 a, fun γ => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, h3, smul_add]⟩
end

theorem v957260 : w969794 := by
  intro g r Γ _ π b c B L A l q μ m hl hq hμ hm h
  have hy : ∀ δ, w201609 π fun γ => w154094 ℚ (π γ) * b δ := fun δ => w845401.mul (w281734 _)
  let mm : (Fin r × Fin r) ⊕ (w613553 g × Fin r) × (w613553 g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => l γ (single a.1 a.2 1)) fun a γ => q γ (single a.1.1 a.1.2 1) (single a.2.1 a.2.2 1)
  let tt : (Fin r × Fin r) ⊕ (w613553 g × Fin r) × (w613553 g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => c γ a.1 a.2) fun a γ => b γ a.1.1 a.1.2 * b γ a.2.1 a.2.2
  have e : ∀ γ δ, ∑ a, mm a δ * tt a γ = l δ (c γ) + q δ (b γ) (b γ) := fun γ δ => by
    rw [Fintype.sum_sum_type, w994687 (l δ), w994687 (q δ), LinearMap.sum_apply,
      Fintype.sum_prod_type (α₁ := w613553 g × Fin r)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [LinearMap.smul_apply, w994687 (q δ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => by simp only [mm, tt, Sum.elim_inr, smul_eq_mul]; ring
  have k : ∀ δ, (∀ S ∈ L, l δ S = 0) ∧ ∀ x ∈ B, q δ x x = 0 := by
    intro δ
    obtain ⟨ν, h1, n, h2, h3⟩ := w333239 g Γ π (w966260 π b) _ mm tt
      (fun f hf _ ⟨ν, h1, n, h2, h3⟩ => ⟨fun γ => f γ • ν γ, fun x => w340233 hf (h1 x), f * n, mul_mem hf h2,
        fun γ => by simp only [Pi.mul_apply, LinearMap.smul_apply, h3, smul_eq_mul, mul_add]⟩)
      (fun _ ⟨ν, h1, n, h2, h3⟩ δ => ⟨fun γ => ν (γ * δ), fun x => w353983 (h1 x) δ, _,
        w305053 ((hy δ).w002935 (μ := fun γ => ν (γ * δ)) fun x => w353983 (h1 x) δ) (w353983 h2 δ), fun γ => by
          simp only [h3, A.w692588.w108574, map_add, add_assoc]⟩)
      (by
        rintro (a | a)
        · refine ⟨hl _, fun δ => ⟨fun γ => (2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ
            (w176804 ℚ).flip (w154094 ℚ (π γ) * b δ), fun x => (hy δ).v957874 ((2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ w176804 ℚ x),
            _, w107541 (c δ a.1 a.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inl, A.w692588.w040872, Matrix.add_apply, Matrix.smul_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, w853254, entryLinearMap_apply]
          ring
        · refine ⟨hq _ _, fun δ => ⟨fun γ => (w154094 ℚ (π γ) * b δ) a.2.1 a.2.2 • entryLinearMap ℚ ℚ a.1.1 a.1.2 +
            (w154094 ℚ (π γ) * b δ) a.1.1 a.1.2 • entryLinearMap ℚ ℚ a.2.1 a.2.2,
            fun x => w305053 (w340233 (hy δ _ _) (w107541 _)) (w340233 (hy δ _ _) (w107541 _)),
            _, w340233 (hy δ a.1.1 a.1.2) (hy δ a.2.1 a.2.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inr, A.w692588.w108574, Matrix.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
            entryLinearMap_apply, smul_eq_mul]
          ring)
      ⟨-μ, fun x => neg_mem (hμ x), -m, neg_mem hm, fun γ => by
        simp only [e, Pi.neg_apply, LinearMap.neg_apply]; linarith [h γ]⟩ δ
    exact w907449 A _ _ h1 h2 fun γ => by rw [← e, ← h3]
  have h1 : ∀ γ, μ γ (b γ) = -m γ := fun γ => by
    have := h γ
    rw [(k γ).1 _ (A.mem γ).2, (k γ).2 _ (A.mem γ).1] at this
    linarith
  have h2 := w725154 A hμ (w698356 (neg_mem hm) h1)
  exact fun γ => ⟨(k γ).1, fun x hx => ⟨(k γ).2 x hx, h2 γ x hx⟩, by
    rw [← neg_eq_zero, ← h1, h2 γ _ (A.mem γ).1]⟩

theorem w830175 : w403384 := fun _ => w333239
theorem w350179 : w544347 := fun _ _ => v957260

end w228282.w468798.w799655
