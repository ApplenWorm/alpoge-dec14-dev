module
public import P.M54617
public import P.M81903
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.w056416 w439130.v587466 TensorProduct

section w919764

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  (J : Ideal A)

abbrev w975817 (d : ℕ) : Submodule k (A ⧸ J) := (𝒜 d).map (Ideal.Quotient.mkₐ k J).toLinearMap

def w648144 : A →+ DirectSum ℕ fun d => w975817 𝒜 J d :=
  (DirectSum.map fun d => ((Ideal.Quotient.mkₐ k J).toLinearMap.submoduleMap (𝒜 d)).toAddMonoidHom).comp
    (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

variable {𝒜 J}

theorem w911912 (a : A) (d : ℕ) :
    (w648144 𝒜 J a d : A ⧸ J) = Ideal.Quotient.mk J (DirectSum.decompose 𝒜 a d) := by
  rfl

theorem w861507 (w513829 : J.IsHomogeneous 𝒜) {a : A} (ha : a ∈ J) :
    w648144 𝒜 J a = 0 := by
  ext d
  rw [w911912]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (w513829 d ha)

theorem w530403 (w513829 : J.IsHomogeneous 𝒜) {a b : A}
    (h : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b) :
    w648144 𝒜 J a = w648144 𝒜 J b := by
  rw [← sub_eq_zero, ← map_sub]
  exact w861507 w513829 (Ideal.Quotient.eq.mp h)

theorem w434966 (a : A) :
    DirectSum.coeAddMonoidHom (w975817 𝒜 J) (w648144 𝒜 J a) = Ideal.Quotient.mk J a := by
  have key : ∀ x : DirectSum ℕ fun d => 𝒜 d, DirectSum.coeAddMonoidHom (w975817 𝒜 J)
      (DirectSum.map (fun d => ((Ideal.Quotient.mkₐ k J).toLinearMap.submoduleMap (𝒜 d)).toAddMonoidHom) x) =
      Ideal.Quotient.mk J (DirectSum.coeAddMonoidHom 𝒜 x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | of d y => rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  change DirectSum.coeAddMonoidHom _ (DirectSum.map _ (DirectSum.decompose 𝒜 a)) = _
  rw [key]
  congr 1
  exact (DirectSum.decompose 𝒜).symm_apply_apply a

variable (𝒜 J) in
abbrev w912082 (w513829 : J.IsHomogeneous 𝒜) : DirectSum.Decomposition (w975817 𝒜 J) where
  decompose' y := w648144 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective y)
  left_inv y := by
    rw [w434966]
    exact Function.surjInv_eq _ y
  right_inv z := by
    have w062960 : ∀ a : A, w648144 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk J a)) = w648144 𝒜 J a :=
      fun a => w530403 w513829 (Function.surjInv_eq _ _)
    induction z using DirectSum.induction_on with
    | zero =>
      beta_reduce
      rw [map_zero, ← map_zero (Ideal.Quotient.mk J), w062960, map_zero]
    | of d y =>
      obtain ⟨y, hy⟩ := y
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      rw [DirectSum.coeAddMonoidHom_of]
      change w648144 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk J x)) = _
      rw [w062960, w648144, AddMonoidHom.comp_apply]
      change DirectSum.map _ (DirectSum.decompose 𝒜 x) = _
      rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.map_of]
      rfl
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom (w975817 𝒜 J) x)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom (w975817 𝒜 J) y)
      beta_reduce at hx hy ⊢
      rw [map_add, ← ha, ← hb, ← map_add, w062960, map_add, ← w062960 a, ← w062960 b, ha, hb, hx, hy]

variable (𝒜 J) in
abbrev w248514 (w513829 : J.IsHomogeneous 𝒜) : GradedAlgebra (w975817 𝒜 J) :=
  { w912082 𝒜 J w513829 with
    one_mem := by
      rw [← map_one (Ideal.Quotient.mkₐ k J)]
      exact Submodule.mem_map_of_mem SetLike.GradedOne.one_mem
    mul_mem := by
      rintro i j - - ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      change Ideal.Quotient.mk J x * Ideal.Quotient.mk J y ∈ _
      rw [← map_mul]
      exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k J).toLinearMap) (SetLike.GradedMul.mul_mem hx hy) }

end w919764

section Helpers

theorem w500832 {Q L : Type} [CommRing Q] [Field L] [Algebra Q L]
    (hs : ∀ x : L, ∃ a b : Q, algebraMap Q L b ≠ 0 ∧ x * algebraMap Q L b = algebraMap Q L a)
    (hk : ∀ z : Q, algebraMap Q L z = 0 → ∃ s : Q, algebraMap Q L s ≠ 0 ∧ s * z = 0) :
    IsLocalization ((nonZeroDivisors L).comap (algebraMap Q L)) L := by
  refine (isLocalization_iff _ _).mpr ⟨fun s => ?_, fun x => ?_, fun {x y} h => ?_⟩
  · exact Ne.isUnit (mem_nonZeroDivisors_iff_ne_zero.mp (Submonoid.mem_comap.mp s.2))
  · obtain ⟨a, b, hb, h⟩ := hs x
    exact ⟨(a, ⟨b, Submonoid.mem_comap.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hb)⟩), h⟩
  · obtain ⟨s, hs0, hs⟩ := hk (x - y) (by rw [map_sub, h, sub_self])
    refine ⟨⟨s, Submonoid.mem_comap.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hs0)⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub]
    exact hs

theorem w620403 {A : Type} [CommRing A] [IsDomain A] {a b u v : A} (ha : a ≠ 0)
    (hb : IsSMulRegular (QuotSMulTop a A) b) (w573381 : v ≠ 0) {m n : ℕ} (h₁ : v ∣ a ^ m * u)
    (h₂ : v ∣ b ^ n * u) : v ∣ u := by
  have step : ∀ x y : A, b * x = a * y → a ∣ x := by
    intro x y h
    have h0 : (Submodule.Quotient.mk x : QuotSMulTop a A) = 0 := by
      apply hb
      change b • Submodule.Quotient.mk x = b • (0 : QuotSMulTop a A)
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, h]
      exact Submodule.smul_mem_pointwise_smul y a ⊤ Submodule.mem_top
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h0
    exact ⟨z, hz.symm⟩
  have w044603 : ∀ (m : ℕ) (x y : A), b * x = a ^ m * y → a ^ m ∣ x := by
    intro m
    induction m with
    | zero => intro x y _; exact ⟨x, by rw [pow_zero, one_mul]⟩
    | succ m ih =>
      intro x y h
      obtain ⟨x', rfl⟩ := step x (a ^ m * y) (by rw [h, pow_succ']; ring)
      have h' : b * x' = a ^ m * y := mul_left_cancel₀ ha (by rw [pow_succ'] at h; linear_combination h)
      obtain ⟨t, rfl⟩ := ih x' y h'
      exact ⟨t, by ring⟩
  have w189861 : ∀ (n : ℕ) (x y : A), b ^ n * x = a ^ m * y → a ^ m ∣ x := by
    intro n
    induction n with
    | zero => intro x y h; exact ⟨y, by rw [pow_zero, one_mul] at h; exact h⟩
    | succ n ih =>
      intro x y h
      obtain ⟨t, ht⟩ := ih (b * x) y (by rw [← h]; ring)
      exact w044603 m x t ht
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  have h : b ^ n * w₁ = a ^ m * w₂ := mul_left_cancel₀ w573381 (by linear_combination (-b ^ n) * hw₁ + a ^ m * hw₂)
  obtain ⟨t, rfl⟩ := w189861 n w₁ w₂ h
  exact ⟨t, mul_left_cancel₀ (pow_ne_zero m ha) (by linear_combination hw₁)⟩

theorem w574431 {R K : Type} [CommRing R] [Field K] [Algebra R K] {h : R}
    (hh : algebraMap R K h ≠ 0) {x : K} (hx : x ∈ v108557 K h) :
    ∃ (m : ℕ) (r : R), algebraMap R K h ^ m * x = algebraMap R K r := by
  unfold v108557 at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hh, map_one]⟩
  | algebraMap r => exact ⟨0, r, by rw [pow_zero, one_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, r, hr⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    exact ⟨m + n, r * h ^ n + s * h ^ m, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hr, ← hs]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, r, hr⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    exact ⟨m + n, r * s, by rw [map_mul, ← hr, ← hs]; ring⟩

theorem w533735 {k R B : Type} [CommRing k] [CommRing R] [CommRing B] (f : R →+* B)
    (h : R) (hB : ∀ b : B, ∃ (m : ℕ) (r : R), f h ^ m * b = f r) (S : Subring (k ⊗[ℤ] B))
    (hS : ∀ a r, a ⊗ₜ[ℤ] f r ∈ S) (z : k ⊗[ℤ] B) : ∃ m : ℕ, ((1 : k) ⊗ₜ[ℤ] f h) ^ m * z ∈ S := by
  have w462571 : ∀ m : ℕ, ((1 : k) ⊗ₜ[ℤ] f h) ^ m ∈ S := fun m => S.pow_mem (hS 1 h) m
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨m, r, hr⟩ := hB b
    refine ⟨m, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hr]
    exact hS a r
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have e : ((1 : k) ⊗ₜ[ℤ] f h) ^ (m + n) * (x + y) =
        ((1 : k) ⊗ₜ[ℤ] f h) ^ n * (((1 : k) ⊗ₜ[ℤ] f h) ^ m * x) +
          ((1 : k) ⊗ₜ[ℤ] f h) ^ m * (((1 : k) ⊗ₜ[ℤ] f h) ^ n * y) := by ring
    rw [e]
    exact S.add_mem (S.mul_mem (w462571 n) hm) (S.mul_mem (w462571 m) hn)

theorem w473530 {R K ι : Type} [CommRing R] [Field K] [Algebra R K] [hR : Algebra.FiniteType ℤ R]
    [Finite ι] (h : R) (y : ι → K) (c : ι) : Algebra.FiniteType ℤ (w667821 (v108557 K h) y c) := by
  have h₁ : Algebra.FiniteType R (v108557 K h) := by
    constructor
    rw [Subalgebra.fg_top]
    exact ⟨{(algebraMap R K h)⁻¹}, by simp [v108557]⟩
  have h₂ : Algebra.FiniteType ℤ (v108557 K h) := Algebra.FiniteType.trans (S := R) inferInstance h₁
  exact Algebra.FiniteType.trans (S := v108557 K h) h₂ inferInstance

theorem w815537 {R K ι : Type} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] [hR : Algebra.FiniteType ℤ R] [Finite ι] (h : R) {y : ι → K} (hy : ∀ a, y a ≠ 0) (a c : ι) :
    ∃ N : ℕ, 0 < N ∧ ∀ (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] v108557 K h) L] [Algebra (v108557 K h) L]
      (S : Submonoid (k ⊗[ℤ] v108557 K h)) [IsLocalization S L], (N : k) ≠ 0 →
      (∀ b : v108557 K h, algebraMap (v108557 K h) L b = algebraMap (k ⊗[ℤ] v108557 K h) L (1 ⊗ₜ b)) →
        (1 : L) ⊗ₜ[v108557 K h] (⟨y a / y c, w834210 y a c⟩ : w667821 (v108557 K h) y c) ∈
          nonZeroDivisors (L ⊗[v108557 K h] w667821 (v108557 K h) y c) :=
  haveI := w473530 h y c
  w370361 fun e =>
    div_ne_zero (hy a) (hy c) (congrArg Subtype.val e)

theorem w330188 {k : Type} [Field k] {q : Polynomial k} (hq : q.Separable) {ω : k}
    (hω : q.IsRoot ω) : (q /ₘ (Polynomial.X - Polynomial.C ω)).eval ω ≠ 0 := by
  intro h
  have h₁ := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω
  have h₂ := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr h)
  refine Polynomial.not_isUnit_X_sub_C ω (hq.squarefree _ ⟨(q /ₘ (Polynomial.X - Polynomial.C ω)) /ₘ
    (Polynomial.X - Polynomial.C ω), ?_⟩)
  calc q = (Polynomial.X - Polynomial.C ω) * (q /ₘ (Polynomial.X - Polynomial.C ω)) := h₁.symm
    _ = (Polynomial.X - Polynomial.C ω) * ((Polynomial.X - Polynomial.C ω) *
        ((q /ₘ (Polynomial.X - Polynomial.C ω)) /ₘ (Polynomial.X - Polynomial.C ω))) := by rw [h₂]
    _ = _ := by ring

end Helpers

theorem w183140 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {w : σ → ℕ}
    {d : ℕ} {G : MvPolynomial σ R} (hG : G.IsWeightedHomogeneous w d) :
    (MvPolynomial.map f G).IsWeightedHomogeneous w d := by
  intro e he
  rw [coeff_map] at he
  exact hG fun h => he (by rw [h, map_zero])

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k)

def w267278 : 𝒞.w708171 →+* MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω :=
  Ideal.Quotient.lift 𝒞.I ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k))) fun _ hG =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

theorem w942866 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    𝒞.w267278 u ω (𝒞.w353766 G) = Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := rfl

theorem w604583 (N : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    𝒞.w267278 u ω (𝒞.w353766 (C (N : ℤ) * G)) =
      algebraMap k _ (N : k) * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  rw [w942866, map_mul, map_mul, map_C, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
    map_natCast]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
theorem w220516 {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hu : u.IsWeightedHomogeneous 𝒞.v668546 0) :
    (𝒞.w542244 u ω).IsHomogeneous (weightedHomogeneousSubmodule k 𝒞.v668546) := by
  classical
  set H : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) := {G | G ∈ 𝒞.I ∧ ∃ d, G.IsWeightedHomogeneous 𝒞.v668546 d}
  have w428092 : 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) =
      Ideal.span (MvPolynomial.map (Int.castRingHom k) '' H) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.image_mono fun G hG => hG.1))
    rintro _ ⟨G, hG, rfl⟩
    rw [← DirectSum.sum_support_decompose (weightedHomogeneousSubmodule ℤ 𝒞.v668546) G, map_sum]
    refine Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨_, ⟨?_, i, ?_⟩, rfl⟩
    · change ((weightedDecomposition ℤ 𝒞.v668546).decompose' G i : MvPolynomial _ ℤ) ∈ 𝒞.I
      rw [weightedDecomposition.decompose'_apply]
      exact 𝒞.w582376 G hG i
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (DirectSum.decompose _ G i).2
  have hS : 𝒞.w542244 u ω = Ideal.span (MvPolynomial.map (Int.castRingHom k) '' H ∪
      {MvPolynomial.map (Int.castRingHom k) u - C ω}) := by
    rw [Ideal.span_union, ← w428092]
    rfl
  rw [hS]
  apply Ideal.homogeneous_span
  rintro x (⟨G, ⟨-, d, hG⟩, rfl⟩ | hx)
  · exact ⟨d, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (w183140 _ hG)⟩
  · rw [Set.mem_singleton_iff.mp hx]
    refine ⟨0, Submodule.sub_mem _ ?_ ?_⟩
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (w183140 _ hu)
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_C _ _)

end Cone

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {ω : k}

theorem w935515 [(𝒞.w542244 u ω).IsPrime] {Φ : Polynomial ℤ} (hΦ : Polynomial.aeval u Φ ∈ 𝒞.I)
    (hsep : (Φ.map (Int.castRingHom k)).Separable) (hω : (Φ.map (Int.castRingHom k)).IsRoot ω) :
    ∃ e : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k, Ideal.Quotient.mk (𝒞.w542244 u ω) e ≠ 0 ∧
      ∀ G ∈ 𝒞.w542244 u ω, e * G ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) := by
  set q := Φ.map (Int.castRingHom k)
  set v := MvPolynomial.map (Int.castRingHom k) u
  set Ψ := q /ₘ (Polynomial.X - Polynomial.C ω)
  refine ⟨Polynomial.aeval v Ψ, fun h => ?_, fun G hG => ?_⟩
  · have w573381 : Ideal.Quotient.mk (𝒞.w542244 u ω) v = algebraMap k _ ω := by
      rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have e : Ideal.Quotient.mk (𝒞.w542244 u ω) (Polynomial.aeval v Ψ) =
        Polynomial.aeval (Ideal.Quotient.mk (𝒞.w542244 u ω) v) Ψ :=
      (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k (𝒞.w542244 u ω)) v Ψ).symm
    rw [e, w573381, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval] at h
    exact w330188 hsep hω ((map_eq_zero_iff _ (algebraMap k _).injective).mp h)
  · have key : Polynomial.aeval v Ψ * (v - C ω) ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) := by
      have h₁ : Polynomial.aeval v Ψ * (v - C ω) = Polynomial.aeval v q := by
        conv_rhs => rw [← Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω]
        rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_comm]
      have h₂ : Polynomial.aeval v q = MvPolynomial.map (Int.castRingHom k) (Polynomial.aeval u Φ) := by
        show Polynomial.aeval v (Φ.map (Int.castRingHom k)) = _
        rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, algebraMap_int_eq]
        exact Polynomial.aeval_algHom_apply (MvPolynomial.map (Int.castRingHom k)).toIntAlgHom u Φ
      rw [h₁, h₂]
      exact Ideal.mem_map_of_mem _ hΦ
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hG
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_add, show Polynomial.aeval v Ψ * (c * (v - C ω)) = c * (Polynomial.aeval v Ψ * (v - C ω)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ key)

theorem w459497 [(𝒞.w542244 u ω).IsPrime] {e : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k}
    (he : Ideal.Quotient.mk (𝒞.w542244 u ω) e ≠ 0)
    (w225853 : ∀ G ∈ 𝒞.w542244 u ω, e * G ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)))
    {B : Type} [CommRing B] [Algebra 𝒞.w708171 B] (h : 𝒞.w708171)
    (hB : ∀ b : B, ∃ (m : ℕ) (r : 𝒞.w708171),
      algebraMap 𝒞.w708171 B h ^ m * b = algebraMap 𝒞.w708171 B r)
    (hh : 𝒞.w267278 u ω h ≠ 0) (L : Type) [Field L]
    [Algebra (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω) L]
    [IsFractionRing (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω) L] [Algebra B L]
    (hL : ∀ r, algebraMap B L (algebraMap 𝒞.w708171 B r) =
      algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω) L (𝒞.w267278 u ω r)) :
    ∃ (_ : Algebra (k ⊗[ℤ] B) L) (S : Submonoid (k ⊗[ℤ] B)), IsLocalization S L ∧
      ∀ b : B, algebraMap B L b = algebraMap (k ⊗[ℤ] B) L (1 ⊗ₜ b) := by
  let φ : k ⊗[ℤ] B →ₐ[ℤ] L := Algebra.TensorProduct.productMap
    ((algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω) L).comp (algebraMap k _)).toIntAlgHom
    (algebraMap B L).toIntAlgHom
  have hφ : ∀ a b, φ (a ⊗ₜ b) = algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω) L
      (algebraMap k _ a) * algebraMap B L b := fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  let μ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] k ⊗[ℤ] B :=
    aeval fun v => (1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.w708171 B (𝒞.w353766 (X v))
  have hμ : ∀ G, μ (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.w708171 B (𝒞.w353766 G) := by
    intro G
    have : μ.toRingHom.comp (MvPolynomial.map (Int.castRingHom k)) =
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := k) (B := B)).toRingHom.comp
          ((algebraMap 𝒞.w708171 B).comp (Ideal.Quotient.mk 𝒞.I)) := by
      apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · intro v
        simp [μ]
    exact RingHom.congr_fun this G
  have w208592 : ∀ G, φ (μ G) = algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω) L
      (Ideal.Quotient.mk _ G) := by
    intro G
    have : φ.toRingHom.comp μ.toRingHom =
        (algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω) L).comp (Ideal.Quotient.mk _) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change φ (μ (C a)) = _
        rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, hφ, map_one, mul_one, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
          Ideal.Quotient.mk_algebraMap]
      · intro v
        change φ (μ (X v)) = _
        rw [MvPolynomial.aeval_X, hφ, map_one, map_one, one_mul, hL, w942866, MvPolynomial.map_X]
        rfl
    exact RingHom.congr_fun this G
  have hrange : ∀ a r, a ⊗ₜ[ℤ] algebraMap 𝒞.w708171 B r ∈ μ.range.toSubring := by
    intro a r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨C a * MvPolynomial.map (Int.castRingHom k) G, ?_⟩
    change μ (C a * _) = _
    rw [map_mul, hμ, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have w590971 : 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ≤ RingHom.ker μ :=
    Ideal.map_le_iff_le_comap.mpr fun G hG => by
      have w736210 : 𝒞.w353766 G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hG
      rw [Ideal.mem_comap, RingHom.mem_ker, hμ, w736210, map_zero,
        TensorProduct.tmul_zero]
  have hinj := IsFractionRing.injective (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω) L
  let _ : Algebra (k ⊗[ℤ] B) L := φ.toRingHom.toAlgebra
  refine ⟨inferInstance, _, w500832 (fun x => ?_) (fun z hz => ?_), fun b => ?_⟩
  · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω)) x
    obtain ⟨ga, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨gb, hgb⟩ := Ideal.Quotient.mk_surjective (q : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω)
    refine ⟨μ ga, μ gb, ?_, ?_⟩
    · change φ (μ gb) ≠ 0
      rw [w208592, hgb]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
    · change x * φ (μ gb) = φ (μ ga)
      rw [w208592, w208592, hgb]
      exact hpq
  · change φ z = 0 at hz
    obtain ⟨m, hm⟩ := w533735 (algebraMap 𝒞.w708171 B) h hB μ.range.toSubring hrange z
    obtain ⟨g, hg⟩ := hm
    replace hg : μ g = _ := hg
    have hg0 : Ideal.Quotient.mk (𝒞.w542244 u ω) g = 0 := by
      apply hinj
      rw [map_zero, ← w208592, hg, map_mul, hz, mul_zero]
    refine ⟨μ e * ((1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.w708171 B h) ^ m, ?_, ?_⟩
    · change φ (μ e * _) ≠ 0
      rw [map_mul, map_pow, w208592, hφ, map_one, map_one, one_mul, hL]
      exact mul_ne_zero ((map_ne_zero_iff _ hinj).mpr he) (pow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr hh))
    · rw [mul_assoc, ← hg, ← map_mul]
      exact RingHom.mem_ker.mp (w590971 (w225853 g (Ideal.Quotient.eq_zero_iff_mem.mp hg0)))
  · change algebraMap B L b = φ (1 ⊗ₜ b)
    rw [hφ, map_one, map_one, one_mul]

end Cone

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {ω : k}

theorem w649704 {d : ℕ} {c : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.w542244 u ω}
    (hc : c ∈ w975817 (weightedHomogeneousSubmodule k 𝒞.v668546) (𝒞.w542244 u ω) d) :
    ∃ G, G.IsWeightedHomogeneous 𝒞.v668546 d ∧ Ideal.Quotient.mkₐ k (𝒞.w542244 u ω) G = c := by
  obtain ⟨G, hG, w568790⟩ := Submodule.mem_map.mp hc
  exact ⟨G, hG, w568790⟩

end Cone

variable {g M : ℕ}

namespace w651927

variable (T : w651927 g M)

theorem w826864 {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) {F : w558219 T.cone.w708171 (w660187 g) g}
    (hF : T.w505523 N F) : ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.v760493 k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.w542244 T.root ω ∧
        (∀ G, ρ.red (T.cone.w353766 G) = π (map (Int.castRingHom k) G)) ∧
        ∀ d, ∀ c ∈ ρ.grade d, ∃ G, G.IsWeightedHomogeneous T.cone.v668546 d ∧ π G = c := by
  classical
  have key := fun (i : F.Open) (a c : F.w069212) =>
    w815537 (K := w660187 g) (F.den i) F.w867504 a c
      (hR := by convert (inferInstance : Algebra.FiniteType ℤ T.cone.w708171); exact Subsingleton.elim _ _)
  choose n w143865 hn using key
  refine ⟨N * F.w757149 * ∏ i, ∏ a, ∏ c, n i a c, fun p hp hpp k _ _ ω hω => ?_⟩
  have hpos : 0 < N * F.w757149 * ∏ i, ∏ a, ∏ c, n i a c :=
    Nat.mul_pos (Nat.mul_pos hN hF.w837574) (Finset.prod_pos fun i _ => Finset.prod_pos fun a _ =>
      Finset.prod_pos fun c _ => w143865 i a c)
  have hcast : ((N * F.w757149 * ∏ i, ∏ a, ∏ c, n i a c : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [Nat.cast_mul, Nat.cast_prod, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    not_or, not_exists] at hcast
  obtain ⟨⟨w624311, w373821⟩, hnk⟩ := hcast
  have w740497 : ¬p ∣ T.N₀ := fun h => w624311 ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp w740497 k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.w054517 p hp w740497).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have w432456 : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, w225853⟩ := T.cone.w935515 T.w892132 hsep w432456
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.v668546) := weightedGradedAlgebra k T.cone.v668546
  have w513829 := T.cone.w220516 ω T.w950674
  have hden : ∀ i, T.cone.w267278 T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, w651927.v796865, Cone.w604583]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr w624311)
      fun h => hch _ (T.w825449 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.w542244 T.root ω
    red := T.cone.w267278 T.root ω
    grade := w975817 (weightedHomogeneousSubmodule k T.cone.v668546) (T.cone.w542244 T.root ω)
    w582376 := w248514 _ _ w513829
    w195292 := ?adjoin
    w851562 := ?w812501
    w396136 := w373821
    w738438 := hden
    w384605 := ?jacobian
    w044104 := ?w044104
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun G => rfl, fun d c hc => T.cone.w649704 hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.w353766 (X v), by
        rw [Cone.w942866, MvPolynomial.map_X]⟩)
  case w812501 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.w057380 hF.w465943 hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (w183140 _ hG))
  case jacobian =>
    intro f
    rw [hF.w295366, Cone.w942866]
    exact fun h => hW _ (hF.w945849 f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case w044104 =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.w542244 T.root ω)
        (N : k)) := (IsUnit.mk0 _ w624311).map _
    obtain ⟨a, ha⟩ := hxy (hF.w131944.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.w131944.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, w651927.v796865, Cone.w604583, mul_pow,
      mul_assoc] at ha hb
    have w870564 := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have w801027 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp w870564.2).1
    exact w620403 (fun h => hch T.k₁ (T.w825449 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) w801027 hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : v108557 (w660187 g) (F.den i), ∃ (m : ℕ) (r : T.cone.w708171),
        algebraMap T.cone.w708171 _ (F.den i) ^ m * b = algebraMap T.cone.w708171 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := w574431
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.w459497 he w225853 (F.den i) hB (hden i) L hL
    exact hn i a c k L S (hnk i a c) hcomp

end w651927

end w439130.w611278
