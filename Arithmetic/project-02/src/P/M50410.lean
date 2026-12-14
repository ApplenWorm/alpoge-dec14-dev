import P.M01546
import P.M18349
import P.M75367

noncomputable section

namespace w439130.w893729.w135607

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

section

variable {O A Ω : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] [Field Ω]
  {ν : ℕ} (J : Ideal A) (ev : Fin ν → A →+* Ω) (m : Fin ν → ℕ) (ρ : O →+* Ω)

structure w342859 : Prop where
  const : ∀ p a, ev p (algebraMap O A a) = ρ a
  closed : ∀ _ : Fin ν, IsLocalHom ρ
  zero : ∀ p, ∀ f ∈ J, ev p f = 0
  w717044 : ∀ p, m p = 1 ∨ ∀ (a : O) f, ev p f ≠ 0 → a • f ∈ J → a ∈ maximalIdeal O ^ m p

variable {J ev m ρ}

theorem w342859.v078602 (h : w342859 J ev m ρ) {N : ℕ} (g : Fin N → A) (x : Fin N → O) (p : Fin ν) :
    ev p (∑ k, x k • g k) = ∑ k, ρ (x k) * ev p (g k) := by
  simp only [map_sum, Algebra.smul_def, map_mul, h.const]

theorem w342859.v791119 (h : w342859 J ev m ρ) {N N' N'' : ℕ} {g : Fin N → A} {g' : Fin N' → A}
    {g'' : Fin N'' → A} (h1 : LinearIndependent Ω fun j k => ev j (g k))
    (h2 : LinearIndependent Ω fun j k => ev j (g' k)) (h3 : ∀ i l, ∃ x : Fin N'' → O, g i * g' l = ∑ k, x k • g'' k) :
    LinearIndependent Ω fun j k => ev j (g'' k) := by
  refine Fintype.linearIndependent_iff.2 fun c hc j => by_contra fun hj => h1.ne_zero j (funext fun i => ?_)
  refine (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 h2 (fun j => c j * ev j (g i)) (funext fun l => ?_)
    j)).resolve_left hj
  obtain ⟨x, hx⟩ := h3 i l
  have := fun k => congrFun hc k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  simp only [mul_assoc, ← map_mul, hx, h.v078602, Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, this, mul_zero, Finset.sum_const_zero]

theorem w342859.v347674 (h : w342859 J ev m ρ) {N : ℕ} {g : Fin N → A} (h1 : LinearIndependent Ω fun j k => ev j (g k)) :
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ (y : Fin N → O) (j : Fin N) (hj : j < ν),
      ∑ i, y i • ∑ k, γ i k • g k ∈ J → y j ∈ maximalIdeal O ^ m ⟨j, hj⟩ := by
  rcases Nat.eq_zero_or_pos ν with h0 | h0
  · exact ⟨1, by simp, fun _ _ hj => by omega⟩
  have := h.closed ⟨0, h0⟩
  let _ := (ResidueField.lift ρ).toAlgebra
  have hρ : ∀ a, ρ a = algebraMap _ Ω (residue O a) := fun a => (ResidueField.lift_residue_apply ρ a).symm
  obtain ⟨l, hl⟩ := v932612 (κ := ResidueField O) _ h1
  choose z hz using fun j k => residue_surjective (l j (ev j (g k)))
  have w456038 : ∀ j (x : Fin N → O), ev j (∑ k, x k • g k) = 0 →
      Fintype.linearCombination O (z j) x ∈ maximalIdeal O := fun j x hx => by
    have := congrArg (l j) (h.v078602 g x _ ▸ hx)
    rw [← residue_eq_zero_iff]
    simpa [hρ, ← Algebra.smul_def, Fintype.linearCombination_apply, hz] using this
  choose r r1 r2 using fun j => w879743 ((J.restrictScalars O).comap (Fintype.linearCombination O g))
    (Fintype.linearCombination O (z j)) (m j) fun a ha x hx => w456038 j x (by_contra fun h0 => ha (by
      rw [Submodule.mem_comap, map_smul] at hx
      rcases h.w717044 j with e | e
      · have := h.zero j _ hx
        rw [Algebra.smul_def, map_mul, h.const, hρ] at this
        rw [e, pow_one, ← residue_eq_zero_iff]
        exact (map_eq_zero _).1 ((mul_eq_zero.1 this).resolve_right h0)
      · exact e a _ h0 hx))
  obtain ⟨τ, w565506, w381718⟩ := w999685 (fun j k => r j (Pi.single k 1)) (by
    convert hl using 3 with j k
    have := (residue_eq_zero_iff _).2 (r1 j (Pi.single k 1))
    rwa [map_sub, sub_eq_zero, Fintype.linearCombination_apply_single, one_smul, hz] at this)
  rw [← Matrix.det_transpose] at w565506
  refine ⟨τ.transpose⁻¹, Matrix.isUnit_nonsing_inv_det _ w565506, fun y j hj => ?_⟩
  have e1 : ∑ i, y i • ∑ k, τ.transpose⁻¹ i k • g k = ∑ k, Matrix.vecMul y τ.transpose⁻¹ k • g k := by
    simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  have e2 : y j = r ⟨j, hj⟩ (Matrix.vecMul y τ.transpose⁻¹) := by
    conv_lhs => rw [← Matrix.vecMul_one y, ← Matrix.nonsing_inv_mul _ w565506, ← Matrix.vecMul_vecMul]
    rw [LinearMap.pi_apply_eq_sum_univ, Matrix.vecMul_transpose]
    simp only [Matrix.mulVec, dotProduct, w381718 j hj, smul_eq_mul, mul_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    exact funext fun i => by simp [Pi.single_apply, eq_comm]
  rw [e1, e2]
  exact fun w513829 => r2 _ _ w513829

end

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K)

def v372544 : Prop := (∀ i, w039318 O d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, Scheme.w652623 O W → ∃ i, (B i : Set K) ⊆ W

def w723047 [IsDiscreteValuationRing O] (μ : ℕ) : Prop := ∃ (k : Type) (_ : Field k) (ν N : ℕ)
  (ev : Fin ν → (∀ i, B i) →+* k) (m : Fin ν → ℕ) (ρ : O →+* k) (φ : Fin N → K) (g : Fin N → ∀ i, B i),
    w342859 (v511422 O d B θ) ev m ρ ∧ (∀ j, w799124 d 2 (φ j)) ∧ (∀ j i, (g j i : K) = φ j / θ i ^ 2) ∧
      (LinearIndependent k fun p j => ev p (g j)) ∧ μ ≤ ∑ p, m p

end

theorem v922057 (w840653 : v342224) (w115381 : v269328) : w699490 fun {F K} _ _ _ _ O d => ∀ (n : ℕ) (B : Fin n → _) θ,
    v372544 O d B θ → ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e →
      (∀ φ, w799124 d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ G : Fin N → K, v359387 O d B θ w G := by
  intro F K _ _ _ _ w653367 O d hO hd n B θ hA w N e he w064394
  have : IsDiscreteValuationRing O := (w840653 F O hO).1
  let T : (Fin N → F) →ₗ[F] K := Fintype.linearCombination F e
  have hT : ∀ x : Fin N → F, T x = ∑ j, x j • e j := fun x =>
    Fintype.linearCombination_apply F e x
  have w249976 : Function.Injective T :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp he
  let Λ : Submodule O (Fin N → F) :=
    { carrier := {x | ∀ i, T x / θ i ^ w ∈ B i}
      add_mem' := by
        intro x y hx hy i
        simpa [map_add, add_div] using (B i).add_mem (hx i) (hy i)
      zero_mem' := by intro i; simp
      smul_mem' := by
        intro o x hx i
        have := (B i).smul_mem (hx i) o
        simp only [LinearMap.map_smul_of_tower]
        rwa [smul_div_assoc] }
  have w267307 : ∀ x, x ∈ Λ ↔ ∀ i, T x / θ i ^ w ∈ B i := fun x => Iff.rfl
  obtain ⟨W₀, w783065⟩ := w330918.w965236 (K := K) O
  obtain ⟨i₀, hcov⟩ := hA.2 W₀ w783065
  have hθ₀ : θ i₀ ^ w ≠ 0 := pow_ne_zero _ (hA.1 i₀).ne
  have hli : LinearIndependent F (fun j => e j / θ i₀ ^ w) := by
    have := he.map' (LinearMap.mulRight F (θ i₀ ^ w)⁻¹)
      (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ (inv_ne_zero hθ₀)))
    convert this using 1
    funext j
    simp [div_eq_mul_inv]
  obtain ⟨c, hc0, hc⟩ := w115381 F K w653367 O d hO hd (B i₀) (θ i₀) (hA.1 i₀) ⟨W₀, w783065, hcov⟩ N _ hli
  have hbound : ∀ x ∈ Λ, ∀ j, c * x j ∈ O := by
    intro x hx
    apply hc
    have := (w267307 x).mp hx i₀
    rw [hT, Finset.sum_div] at this
    simpa [smul_div_assoc] using this
  have w491845 : ∀ j, ∃ c' : F, c' ≠ 0 ∧ c' • Pi.single j 1 ∈ Λ := by
    intro j
    have hR : w799124 d w (e j) := (w064394 _).mpr (Submodule.subset_span ⟨j, rfl⟩)
    have hci : ∀ i, ∃ c : O, c ≠ 0 ∧ c • (e j / θ i ^ w) ∈ B i := by
      intro i
      refine (hA.1 i).normal _ fun W hW w739831 => ?_
      obtain ⟨z, hz, a, ha, hza⟩ := hR W hW
      have hl := (hA.1 i).loc W hW w739831 z hz
      have : e j / θ i ^ w = a * (d z / θ i) ^ w := by rw [hza, div_pow, mul_div_assoc]
      rw [this]
      exact W.mul_mem _ _ ha (W.pow_mem hl w)
    choose cc w667389 w656217 using hci
    refine ⟨(∏ i, cc i : O), ?_, ?_⟩
    · exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => w667389 i
    · intro i
      have w857782 : T ((∏ i, cc i : O) • Pi.single j (1 : F)) = (∏ i, cc i : O) • e j := by
        rw [LinearMap.map_smul_of_tower, hT]
        simp [Pi.single_apply]
      show T _ / θ i ^ w ∈ B i
      have w728137 : (∏ i, cc i : O) = cc i * ∏ i' ∈ Finset.univ.erase i, cc i' :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      have : ((∏ i, cc i : O) : F) • Pi.single j (1 : F) =
          (∏ i, cc i : O) • Pi.single j (1 : F) := rfl
      rw [this, w857782, smul_div_assoc, w728137, mul_comm, mul_smul]
      exact (B i).smul_mem (w656217 i) _
  let g : Λ →ₗ[O] (Fin N → O) :=
    { toFun := fun x j => ⟨c * (x : Fin N → F) j, hbound x x.2 j⟩
      map_add' := by intro x y; funext j; apply Subtype.ext; simp [mul_add]
      map_smul' := by
        intro o x; funext j; apply Subtype.ext
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
        change c * ((o : F) * _) = (o : F) * (c * _)
        ring }
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext; funext j
    have := congrArg (fun f => ((f j : O) : F)) hxy
    simpa [g, hc0] using this
  obtain ⟨n', b⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin N)) (LinearMap.range g)
  let w038407 : Module.Basis (Fin n') O Λ := b.map (LinearEquiv.ofInjective g hg).symm
  let v : Fin n' → Fin N → F := fun k => (w038407 k : Fin N → F)
  have w973153 : ∀ k, v k ∈ Λ := fun k => (w038407 k).2
  have hrep : ∀ x ∈ Λ, ∃ o : Fin n' → O, x = ∑ k, ((o k : O) : F) • v k := by
    intro x hx
    refine ⟨fun k => w038407.repr ⟨x, hx⟩ k, ?_⟩
    have := congrArg Subtype.val (w038407.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  have w772319 : LinearIndependent O v := w038407.linearIndependent.map' Λ.subtype Λ.ker_subtype
  have w498977 : LinearIndependent F v := (LinearIndependent.iff_fractionRing O F).mp w772319
  have w477261 : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [← (Pi.basisFun F (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c', hc', hm⟩ := w491845 j
    obtain ⟨o, ho⟩ := hrep _ hm
    have : Pi.single j (1 : F) = ∑ k, (c'⁻¹ * (o k : F)) • v k := by
      simp_rw [mul_smul, ← Finset.smul_sum, ← ho, smul_smul, inv_mul_cancel₀ hc', one_smul]
    rw [Pi.basisFun_apply, SetLike.mem_coe, this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hnN : n' = N := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk w498977 w477261)
    simpa using this.symm
  subst hnN
  refine ⟨fun k => T (v k), ?_, ?_, ?_⟩
  · exact w498977.map' T (LinearMap.ker_eq_bot.mpr w249976)
  · have w217862 : Submodule.span F (Set.range fun k => T (v k)) = Submodule.span F (Set.range e) := by
      have h1 : Set.range (fun k => T (v k)) = T '' Set.range v := (Set.range_comp T v).symm ▸ rfl
      rw [h1, Submodule.span_image, top_le_iff.mp w477261, Submodule.map_top]
      exact Fintype.range_linearCombination F e
    intro φ
    rw [w064394, w217862]
  · intro a
    have hsum : ∑ j, a j • T (v j) = T (∑ k, a k • v k) := by simp [map_sum, map_smul]
    rw [hsum, ← w267307]
    constructor
    · intro ha
      refine Submodule.sum_mem _ fun k _ => ?_
      have : a k • v k = (⟨a k, ha k⟩ : O) • v k := rfl
      rw [this]
      exact Λ.smul_mem _ (w973153 k)
    · intro hx k
      obtain ⟨o, ho⟩ := hrep _ hx
      have h0 : ∑ k, (a k - (o k : F)) • v k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← ho, sub_self]
      have := Fintype.linearIndependent_iff.mp w498977 _ h0 k
      rw [sub_eq_zero.mp this]
      exact (o k).2

end w439130.w893729.w135607
