import Mathlib
import P.M35656
set_option autoImplicit false
noncomputable section
namespace w581521.w260135
open LieAlgebra LieSubalgebra

theorem w456600 {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (hf : f.IsSemisimple) (n : ℕ) (y : V) (hy : (f ^ n) y = 0) : f y = 0 := by
  have hp' : ∀ v ∈ LinearMap.ker (f ^ n), f v ∈ LinearMap.ker (f ^ n) := by
    intro v w573381
    simp only [LinearMap.mem_ker] at w573381 ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, w573381, map_zero]
  have hp : LinearMap.ker (f ^ n) ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; exact fun v w573381 => hp' v w573381
  have key : ∀ (m : ℕ) (v : LinearMap.ker (f ^ n)), (((f.restrict hp') ^ m) v : V) = (f ^ m) v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, ← Module.End.mul_apply,
        ← pow_succ']
  have h0 : f.restrict hp' = 0 := by
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple _ (hf.restrict hp)
    refine ⟨n, ?_⟩
    ext v
    rw [key]
    simp
  have := congrArg (fun g : Module.End ℂ (LinearMap.ker (f ^ n)) => ((g ⟨y, hy⟩ : LinearMap.ker (f ^ n)) : V)) h0
  simpa [LinearMap.restrict_coe_apply] using this

theorem w706011 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    (x : 𝔤) (hx : (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple) :
    ∃ K : LieSubalgebra ℂ 𝔤, K.IsCartanSubalgebra ∧ x ∈ K := by
  have hC : ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun y hy => by
    obtain ⟨n, hn⟩ := (mem_engel_iff ℂ x y).mp hy
    simpa using w456600 _ hx n y hn
  obtain ⟨c, hc⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ (engel ℂ x)
  have hxK : x ∈ (engel ℂ c).map (engel ℂ x).incl := by
    rw [mem_map]
    refine ⟨⟨x, self_mem_engel ℂ x⟩, (mem_engel_iff ℂ c _).mpr ⟨1, ?_⟩, rfl⟩
    apply Subtype.ext
    have h1 : ⁅x, (c : 𝔤)⁆ = 0 := hC c c.2
    simp only [pow_one, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    rw [← lie_skew, h1, neg_zero]
  refine ⟨(engel ℂ c).map (engel ℂ x).incl, ⟨?_, ?_⟩, hxK⟩
  · have e := LieSubalgebra.equivMapOfInjective (engel ℂ x).incl (engel ℂ c)
      (fun a b h => Subtype.ext h)
    exact e.nilpotent_iff_equiv_nilpotent.mp hc.nilpotent
  · apply le_antisymm _ (LieSubalgebra.le_normalizer _)
    intro n hn
    rw [mem_normalizer_iff] at hn
    have h1 := hn x hxK
    rw [mem_map] at h1
    obtain ⟨z, -, hz⟩ := h1
    have w929843 : n ∈ engel ℂ x := by
      rw [mem_engel_iff]
      refine ⟨2, ?_⟩
      have h2 : ⁅x, ⁅n, x⁆⁆ = 0 := by rw [← hz]; exact hC z z.2
      rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew x n, lie_neg, h2, neg_zero]
    have hnN : (⟨n, w929843⟩ : engel ℂ x) ∈ (engel ℂ c).normalizer := by
      rw [mem_normalizer_iff]
      intro y hy
      have h3 := hn y (by rw [mem_map]; exact ⟨y, hy, rfl⟩)
      rw [mem_map] at h3
      obtain ⟨w, hw, hw'⟩ := h3
      have : w = ⁅(⟨n, w929843⟩ : engel ℂ x), y⁆ := Subtype.ext hw'
      rw [← this]; exact hw
    rw [hc.self_normalizing] at hnN
    rw [mem_map]
    exact ⟨_, hnN, rfl⟩


section Aut
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def w708263 (e : 𝔤) : Module.End ℂ 𝔤 :=
  ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤), (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j

theorem w271307 (f : Module.End ℂ 𝔤) (hf : IsNilpotent f) :
    f ^ Module.finrank ℂ 𝔤 = 0 := by
  obtain ⟨m, hm⟩ := hf
  have h := Module.End.ker_pow_le_ker_pow_finrank f m
  rw [hm, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

local instance w709076 : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℂ)

def w002871 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  LieDerivation.exp (LieDerivation.ad ℂ 𝔤 e)
    (by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; exact he)

theorem w196399 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    w002871 e he y = w708263 e y := by
  unfold w002871
  rw [LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply,
    IsNilpotent.exp_eq_sum (w271307 _ he), w708263, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  show (algebraMap ℚ ℂ ((j.factorial : ℚ)⁻¹)) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y) =
    ((j.factorial : ℂ)⁻¹) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y)
  simp

def w527958 : (w : List 𝔤) → (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) → 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  | [], _ => LieEquiv.refl
  | e :: w, h => (w527958 w fun a ha => h a (List.mem_cons_of_mem e ha)).trans
      (w002871 e (h e List.mem_cons_self))

theorem w236618 (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    w527958 w h y = (w.map w708263).prod y := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [w527958, LieEquiv.trans_apply, List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [w196399, ih]

omit [FiniteDimensional ℂ 𝔤] in
theorem w364798 (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (y z : 𝔤) (hz : z ∈ LieSubalgebra.engel ℂ y) :
    σ z ∈ LieSubalgebra.engel ℂ (σ y) := by
  rw [LieSubalgebra.mem_engel_iff] at hz ⊢
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  have key : ∀ m (v : 𝔤), (LieAlgebra.ad ℂ 𝔤 (σ y) ^ m) (σ v) = σ ((LieAlgebra.ad ℂ 𝔤 y ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieEquiv.map_lie]
  rw [key, hn, map_zero]

theorem w661980 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (w713276 : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e))) (x : 𝔤) :
    (w002871 e he).symm x = w002871 (-e) w713276 x := by
  show IsNilpotent.exp (-(LieDerivation.ad ℂ 𝔤 e).toLinearMap) x =
    IsNilpotent.exp (LieDerivation.ad ℂ 𝔤 (-e)).toLinearMap x
  rw [map_neg]; rfl

end Aut

def w494434 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (y : 𝔤),
  (LieSubalgebra.engel ℂ y).IsCartanSubalgebra →
  ∃ w : List 𝔤, (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map w708263).prod y ∈ H

def w390235 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (K : LieSubalgebra ℂ 𝔤) [K.IsCartanSubalgebra],
  ∃ y ∈ K, LieSubalgebra.engel ℂ y = K

theorem w908412 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] :
    ∀ a ∈ H, ∀ b ∈ H, ⁅a, b⁆ = 0 := fun a ha b hb =>
  congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)

theorem w418750 (hc : w494434) (hg : w390235) : w102575 := by
  intro 𝔤 _ _ _ _ H _ x hx
  obtain ⟨K, hK, hxK⟩ := w706011 x hx
  haveI := hK
  obtain ⟨y, w275887, w681325⟩ := hg 𝔤 K
  obtain ⟨w, hw, hwy⟩ := hc 𝔤 H y (w681325 ▸ hK)
  set σ := w527958 w hw
  have w180603 : σ y ∈ H := by rw [w236618]; exact hwy
  have hHK : ∀ h ∈ H, σ.symm h ∈ K := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ y) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact w908412 H _ w180603 _ hh⟩
    have h2 := w364798 σ.symm (σ y) h h1
    rw [LieEquiv.symm_apply_apply, w681325] at h2
    exact h2
  have w562863 : ∀ k ∈ K, σ k ∈ H := by
    intro k hk
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅k, σ.symm h⁆ = 0 := w908412 K _ hk _ (hHK h hh)
    have h4 : ⁅σ k, h⁆ = σ ⁅k, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]
    exact H.zero_mem
  refine ⟨w, hw, ?_⟩
  change (w.map w708263).prod x ∈ H
  rw [← w236618 w hw]
  exact w562863 x hxK

theorem w446611 : w390235 := by
  intro 𝔤 _ _ _ _ K _
  classical
  have hex : ∃ w253539 : K, ∀ χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero}, (χ.1 : K → ℂ) w253539 ≠ 0 := by
    obtain ⟨w253539, hy0⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero} => (χ.1.toLinear : Module.Dual ℂ K))
      (fun χ => by
        by_contra hc
        push Not at hc
        exact χ.2 (by ext x; exact hc x))
    exact ⟨w253539, fun χ => hy0 χ⟩
  obtain ⟨w253539, hy0⟩ := hex
  refine ⟨(w253539 : 𝔤), w253539.2, ?_⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ (w253539 : 𝔤) z).mp hz
    have hT : LieModule.toEnd ℂ K 𝔤 w253539 = LieAlgebra.ad ℂ 𝔤 (w253539 : 𝔤) := by
      ext v; simp
    have w333658 : z ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) w253539 := by
      rw [LieModule.mem_genWeightSpaceOf]
      exact ⟨n, by simpa [hT] using hn⟩
    have htop : z ∈ ⨆ χ : K → ℂ, LieModule.genWeightSpace 𝔤 χ := by
      rw [LieModule.iSup_genWeightSpace_eq_top]; exact LieSubmodule.mem_top z
    rw [iSup_split_single _ (0 : K → ℂ)] at htop
    have hB : (⨆ (χ : K → ℂ) (_ : χ ≠ 0), LieModule.genWeightSpace 𝔤 χ) ≤
        ⨆ (μ : ℂ) (_ : μ ≠ 0), LieModule.genWeightSpaceOf 𝔤 μ w253539 := by
      refine iSup₂_le fun χ hχ => ?_
      by_cases hb : LieModule.genWeightSpace 𝔤 χ = ⊥
      · rw [hb]; exact bot_le
      · have w713276 : χ w253539 ≠ 0 := hy0 ⟨⟨χ, hb⟩, fun h => hχ h⟩
        exact (LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 w253539 χ).trans
          (le_iSup₂_of_le (χ w253539) w713276 le_rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup _ _ z).mp htop
    have ha0 : a ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) w253539 := by
      have := LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 w253539 (0 : K → ℂ) ha
      simpa using this
    have w055743 : b ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) w253539 := by
      have : b = z - a := by rw [← hab]; abel
      rw [this]; exact sub_mem w333658 ha0
    have hdis := (LieModule.iSupIndep_genWeightSpaceOf ℂ K 𝔤 w253539) (0 : ℂ)
    have hb' : b = 0 := by
      have := hdis.le_bot ((LieSubmodule.mem_inf _ _ b).mpr ⟨w055743, hB hb⟩)
      simpa using this
    have hza : z = a := by rw [← hab, hb', add_zero]
    rw [hza]
    have h0 := LieAlgebra.rootSpace_zero_eq ℂ 𝔤 K
    have : a ∈ LieAlgebra.rootSpace K (0 : K → ℂ) := ha
    rw [h0] at this
    exact this
  · intro h hh
    rw [LieSubalgebra.mem_engel_iff]
    exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact w908412 K _ w253539.2 _ hh⟩

theorem w852721 (hc : w494434) : w102575 := w418750 hc w446611

section Analytic
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def w235609 : 𝔤 ≃ₗ[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) := (Module.finBasis ℂ 𝔤).equivFun

def w106798 (A : Module.End ℂ 𝔤) :
    (Fin (Module.finrank ℂ 𝔤) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((w235609.toLinearMap ∘ₗ A) ∘ₗ (w235609 (𝔤 := 𝔤)).symm.toLinearMap)

theorem w588330 (A : Module.End ℂ 𝔤) (v : Fin (Module.finrank ℂ 𝔤) → ℂ) :
    w106798 A v = w235609 (A (w235609.symm v)) := rfl

theorem w585902 (A B : Module.End ℂ 𝔤) : w106798 (A * B) = w106798 A * w106798 B := by
  ext1 v; simp [w588330]

theorem w207833 : w106798 (1 : Module.End ℂ 𝔤) = 1 := by
  ext1 v; simp [w588330]

theorem w265312 (l : List (Module.End ℂ 𝔤)) : w106798 l.prod = (l.map w106798).prod := by
  induction l with
  | nil => simp [w207833]
  | cons a l ih => simp [w585902, ih]

theorem w053097 (s : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Module.End ℂ 𝔤) :
    w106798 (∑ j ∈ s, c j • A j) = ∑ j ∈ s, c j • w106798 (A j) := by
  ext1 v; simp [w588330, map_sum, map_smul]

end Analytic

theorem w582934 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (N : ℕ) (hN : 2 ≤ N)
    (A : ℕ → W) :
    HasStrictDerivAt (fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
      (A 1) 0 := by
  have h := HasStrictDerivAt.sum (u := Finset.range N) (x := (0 : ℂ))
    (A := fun j c => (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
    (fun j _ => ((hasStrictDerivAt_pow j (0 : ℂ)).mul_const ((j.factorial : ℂ)⁻¹)).smul_const (A j))
  have hf : (∑ i ∈ Finset.range N, fun c : ℂ => (c ^ i * (i.factorial : ℂ)⁻¹) • A i) =
      fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j := by
    funext c; simp [Finset.sum_apply]
  rw [hf] at h
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | _ | j
    · simp
    · exact absurd rfl hj
    · simp
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem w973710 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] {ι : Type*} (l : List ι) (f : ι → P → 𝔸) (f' : ι → P →L[ℂ] 𝔸) (x : P)
    (h1 : ∀ i, f i x = 1) (hd : ∀ i, HasStrictFDerivAt (f i) (f' i) x) :
    HasStrictFDerivAt (fun p => (l.map fun i => f i p).prod) (l.map f').sum x := by
  induction l with
  | nil => simpa using hasStrictFDerivAt_const (1 : 𝔸) x
  | cons i l ih =>
    have hg : (l.map fun i => f i x).prod = 1 := by
      rw [List.prod_eq_one]; intro a ha; obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; exact h1 j
    have h := (hd i).mul' ih
    rw [h1 i, hg, one_smul] at h
    have hf : (fun p => ((i :: l).map fun i => f i p).prod) =
        (f i * fun p => (l.map fun i => f i p).prod) := by
      funext p; simp
    rw [hf]
    refine h.congr_fderiv ?_
    rw [List.map_cons, List.sum_cons, add_comm]
    congr 1
    ext1 v; simp

section w096896
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem w605402 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    w708263 (c • e) = ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤 + 1 + 1),
      (c ^ j * (j.factorial : ℂ)⁻¹) • LieAlgebra.ad ℂ 𝔤 e ^ j := by
  unfold w708263
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 := w271307 _ he
  have h1 : LieAlgebra.ad ℂ 𝔤 e ^ (Module.finrank ℂ 𝔤 + 1) = 0 := by rw [pow_succ, h0, zero_mul]
  rw [h0, h1, smul_zero, smul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_pow, smul_smul, mul_comm]

omit [FiniteDimensional ℂ 𝔤] in
theorem w666701 (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    IsNilpotent (LieAlgebra.ad ℂ 𝔤 (c • e)) := by
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by rw [map_smul, smul_pow, hk, smul_zero]⟩

theorem w549647 (A : Module.End ℂ 𝔤) (z : 𝔤) : w235609 (A z) = w106798 A (w235609 z) := by
  rw [w588330, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem w552126 [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra]
    (h0 : 𝔤) (w767044 : h0 ∈ H) (hreg : LieSubalgebra.engel ℂ h0 = H) :
    w235609 '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ H, v = (w.map w708263).prod z} ∈ nhds (w235609 h0) := by
  classical
  let ι := {χ : LieModule.Weight ℂ H 𝔤 // χ.IsNonZero}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ x ∈ LieAlgebra.rootSpace H (i.1 : H → ℂ), x ≠ 0 :=
    fun i => i.1.exists_ne_zero
  choose e w193654 w931477 using hex
  have hχ : ∀ i : ι, (i.1 : H → ℂ) ≠ 0 := fun i h => i.2 h
  have hnil : ∀ i, IsNilpotent (LieAlgebra.ad ℂ 𝔤 (e i)) := fun i =>
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace (H := H) (hχ i) (w193654 i)
  have w751357 : ∀ i : ι, ⁅e i, h0⁆ = -((i.1 : H → ℂ) ⟨h0, w767044⟩) • e i := fun i => by
    have h := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (w193654 i) ⟨h0, w767044⟩
    change ⁅h0, e i⁆ = _ at h
    rw [← lie_skew, h, neg_smul]
  have w107972 : ∀ i : ι, (i.1 : H → ℂ) ⟨h0, w767044⟩ ≠ 0 := by
    intro i hi
    have h1 : e i ∈ LieSubalgebra.engel ℂ h0 := by
      rw [LieSubalgebra.mem_engel_iff]
      refine ⟨1, ?_⟩
      rw [pow_one, LieAlgebra.ad_apply, ← lie_skew, w751357 i, hi, neg_zero, zero_smul, neg_zero]
    rw [hreg] at h1
    have h2 : e i ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H]; exact h1
    have hd : Disjoint (LieModule.genWeightSpace 𝔤 (i.1 : H → ℂ))
        (LieModule.genWeightSpace 𝔤 (0 : H → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ H 𝔤).pairwiseDisjoint (hχ i)
    have := hd.le_bot ((LieSubmodule.mem_inf _ _ _).mpr ⟨w193654 i, h2⟩)
    exact w931477 i (by simpa using this)
  let n := Module.finrank ℂ 𝔤
  let l := (Finset.univ : Finset ι).toList
  let b := Module.finBasis ℂ H
  let m := Module.finrank ℂ H
  obtain ⟨w168537, w799057⟩ : ∃ w168537 : ι → ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), w168537 = fun i c =>
      ∑ j ∈ Finset.range (n + 1 + 1), (c ^ j * (j.factorial : ℂ)⁻¹) •
        w106798 (LieAlgebra.ad ℂ 𝔤 (e i) ^ j) := ⟨_, rfl⟩
  have hfexp : ∀ i c, w168537 i c = w106798 (w708263 (c • e i)) := fun i c => by
    rw [w799057, w605402 (e i) (hnil i) c, w053097]
  have w392992 : ∀ i, w168537 i 0 = 1 := fun i => by
    rw [w799057]
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp [w207833]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; simp at h
  let w084172 : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    (w235609.toLinearMap ∘ₗ H.toSubmodule.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let F : (ι → ℂ) × (Fin m → ℂ) → (Fin n → ℂ) := fun p =>
    (l.map fun i => w168537 i (p.1 i)).prod (w235609 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
  have w102701 : ∀ p, F p ∈ w235609 '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w,
      IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧ ∃ z ∈ H, v = (w.map w708263).prod z} := by
    intro p
    refine ⟨((l.map fun i => p.1 i • e i).map w708263).prod (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)),
      ⟨l.map fun i => p.1 i • e i, ?_, _, H.add_mem w767044 (b.equivFun.symm p.2).2, rfl⟩, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact w666701 _ (hnil i) _
    · rw [w549647, w265312, List.map_map, List.map_map]
      simp only [F, hfexp, Function.comp_def]
  obtain ⟨f', hf'⟩ : ∃ f' : ι → ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      f' = fun i =>
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (w106798 (LieAlgebra.ad ℂ 𝔤 (e i) ^ 1))).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) :=
    ⟨_, rfl⟩
  have w110546 : ∀ i, HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => w168537 i (p.1 i)) (f' i) 0 := by
    intro i
    have hg := w582934 (W := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (n + 1 + 1) (by omega)
      (fun j => w106798 (LieAlgebra.ad ℂ 𝔤 (e i) ^ j))
    have hf : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => p.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) 0 :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt
    rw [w799057, hf']
    exact HasStrictFDerivAt.comp (0 : (ι → ℂ) × (Fin m → ℂ)) (hasStrictDerivAt_iff_hasStrictFDerivAt.mp hg) hf
  have w728137 : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => w168537 i (p.1 i)).prod)
      (l.map f').sum 0 :=
    w973710 l (fun i p => w168537 i (p.1 i)) f' (0 : (ι → ℂ) × (Fin m → ℂ)) (fun i => w392992 i) w110546
  have hu : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) =>
      w235609 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
      (w084172.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) 0 := by
    have : (fun p : (ι → ℂ) × (Fin m → ℂ) => w235609 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))) =
        fun p => w235609 h0 + (w084172.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) p := by
      funext p; rw [map_add]; rfl
    rw [this]
    exact ((w084172.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt).const_add _
  have hF := w728137.clm_apply hu
  have hc0 : ∀ i, w168537 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i) = 1 := fun i => w392992 i
  let G' : ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] (Fin n → ℂ) :=
    w084172.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ)) +
      (∑ k, (ContinuousLinearMap.proj k).smulRight (w235609 ⁅e k, h0⁆)).comp
        (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))
  have w513717 : ∀ t s, G' (t, s) = w084172 s + ∑ k, t k • w235609 ⁅e k, h0⁆ := fun t s => by
    simp [G']
  have heq : ((fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => w168537 i (p.1 i)).prod) 0).comp
      (w084172.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) +
      ((l.map f').sum).flip (w235609 (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤)))
      = G' := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨t, s⟩ := p
    rw [w513717]
    simp only [hc0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, l, Finset.sum_map_toList, hf']
    simp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w588330, LinearEquiv.symm_apply_apply, LieAlgebra.ad_apply]
  have w392273 := hF.congr_fderiv heq
  have hH : ∀ z ∈ H, w235609 z ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun z hz =>
    ⟨(0, b.equivFun ⟨z, hz⟩), by
      change G' (0, b.equivFun ⟨z, hz⟩) = w235609 z
      rw [w513717]; simp [w084172]⟩
  have hE : ∀ i, w235609 (e i) ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun i => by
    refine ⟨(Pi.single i (-((i.1 : H → ℂ) ⟨h0, w767044⟩))⁻¹, 0), ?_⟩
    change G' (Pi.single i (-((i.1 : H → ℂ) ⟨h0, w767044⟩))⁻¹, 0) = w235609 (e i)
    rw [w513717]
    simp only [map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, w751357 i, map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (w107972 i)),
        one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := w235609.surjective v
    let w743646 : Submodule ℂ 𝔤 := (LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))).comap (w235609 : 𝔤 ≃ₗ[ℂ] _).toLinearMap
    suffices g ∈ w743646 from this
    have hle : ∀ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤) ≤ w743646 := by
      intro χ x hx
      by_cases hz : χ.IsZero
      · have w918091 : (χ : H → ℂ) = 0 := hz
        have hx' : x ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by rw [← w918091]; exact hx
        rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H] at hx'
        exact hH x hx'
      · let i : ι := ⟨χ, hz⟩
        have hfr := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ hz
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e i, w193654 i⟩ : LieAlgebra.rootSpace H χ)
          (fun h => w931477 i (congrArg Subtype.val h))).mp hfr ⟨x, hx⟩
        have hxc : x = c • e i := (congrArg Subtype.val hc).symm
        show w235609 x ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))
        rw [hxc, map_smul]
        exact Submodule.smul_mem _ c (hE i)
    have htop : (⨆ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤)) = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' ℂ H 𝔤)
    have : (⊤ : Submodule ℂ 𝔤) ≤ w743646 := htop ▸ iSup_le hle
    exact this Submodule.mem_top
  have w428092 := w392273.map_nhds_eq_of_surj hsurj
  have hmem := Filter.image_mem_map (m := fun p : (ι → ℂ) × (Fin m → ℂ) =>
    (l.map fun i => w168537 i (p.1 i)).prod (w235609 (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))))
    (Filter.univ_mem (f := nhds (0 : (ι → ℂ) × (Fin m → ℂ))))
  rw [w428092] at hmem
  have w829029 : (l.map fun i => w168537 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i)).prod
      (w235609 (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤))) = w235609 h0 := by
    simp [w392992]
  rw [w829029] at hmem
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨p, -, rfl⟩
  exact w102701 p
end w096896

section Core
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem w565849 (w₁ w₂ : List 𝔤) (h : ∀ e ∈ w₁ ++ w₂, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (x : 𝔤) : w527958 (w₁ ++ w₂) h x = w527958 w₁ (fun e he => h e (List.mem_append_left _ he))
      (w527958 w₂ (fun e he => h e (List.mem_append_right _ he)) x) := by
  rw [w236618, w236618, w236618, List.map_append, List.prod_append,
    Module.End.mul_apply]

def w845730 (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) : Prop :=
  ∃ (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)), ∀ x, σ x = w527958 w h x

theorem w017370 {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : w845730 σ) (h : ∀ x, τ x = σ x) : w845730 τ := by
  obtain ⟨w, hw, e⟩ := hσ
  exact ⟨w, hw, fun x => (h x).trans (e x)⟩

theorem w725048 {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : w845730 σ) (hτ : w845730 τ) : w845730 (σ.trans τ) := by
  obtain ⟨w₁, h₁, e₁⟩ := hσ
  obtain ⟨w₂, h₂, e₂⟩ := hτ
  refine ⟨w₂ ++ w₁, fun e he => (List.mem_append.mp he).elim (h₂ e) (h₁ e), fun x => ?_⟩
  rw [w565849, LieEquiv.trans_apply, e₁, e₂]

theorem w930965 (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) :
    w845730 (w527958 w h).symm := by
  induction w with
  | nil => exact ⟨[], fun e he => by simp at he, fun x => rfl⟩
  | cons e w ih =>
    have he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e) := h e List.mem_cons_self
    have w713276 : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e)) := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by rw [map_neg, neg_pow, hk, mul_zero]⟩
    have h1 : w845730 (w002871 e he).symm :=
      ⟨[-e], fun a ha => by rw [List.mem_singleton.mp ha]; exact w713276, fun x => by
        rw [w661980 e he w713276]; rfl⟩
    exact w017370 (w725048 h1 (ih _)) fun x => rfl

theorem w200900 {σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : w845730 σ) : w845730 σ.symm := by
  obtain ⟨w, h, e⟩ := hσ
  have : σ = w527958 w h := LieEquiv.ext e
  subst this
  exact w930965 w h

def w354681 (L : LieSubalgebra ℂ 𝔤) : Set 𝔤 := {v | ∃ σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤, w845730 σ ∧ σ v ∈ L}

theorem w286636 [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra]
    (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (v : 𝔤) (w573381 : σ v ∈ L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra)
    (x : 𝔤) : x ∈ LieSubalgebra.engel ℂ v ↔ σ x ∈ L := by
  have w649543 : ∀ h ∈ L, σ.symm h ∈ LieSubalgebra.engel ℂ v := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ v) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact w908412 L _ w573381 _ hh⟩
    have h2 := w364798 σ.symm (σ v) h h1
    rwa [LieEquiv.symm_apply_apply] at h2
  constructor
  · intro hx
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := L), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅x, σ.symm h⁆ = 0 := by
      haveI := hc
      exact w908412 (LieSubalgebra.engel ℂ v) _ hx _ (w649543 h hh)
    have h4 : ⁅σ x, h⁆ = σ ⁅x, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]; exact L.zero_mem
  · intro hx
    have := w649543 _ hx
    rwa [LieEquiv.symm_apply_apply] at this

theorem w243601 (x : 𝔤) (hx : LieAlgebra.IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  have h : (Module.finrank ℂ 𝔤 : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set w213904 : {LieSubalgebra.engel ℂ z | z ∈ LieSubalgebra.engel ℂ x} :=
    ⟨LieSubalgebra.engel ℂ x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot w213904 from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin h (LieSubalgebra.engel ℂ x) w213904 le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices Module.finrank ℂ (LieSubalgebra.engel ℂ x) ≤ Module.finrank ℂ (LieSubalgebra.engel ℂ y) by
    suffices LieSubalgebra.engel ℂ y = LieSubalgebra.engel ℂ x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  apply LieAlgebra.rank_le_finrank_engel

theorem w797584 [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra] (v : 𝔤)
    (w573381 : v ∈ w354681 L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra) :
    w235609 '' w354681 L ∈ nhds (w235609 v) := by
  obtain ⟨σ, hσ, w346909⟩ := w573381
  have hz : LieSubalgebra.engel ℂ (σ v) = L := by
    ext x
    constructor
    · intro hx
      have h1 := w364798 σ.symm (σ v) x hx
      rw [LieEquiv.symm_apply_apply] at h1
      have := (w286636 L σ v w346909 hc _).mp h1
      rwa [LieEquiv.apply_symm_apply] at this
    · intro hx
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact w908412 L _ w346909 _ hx⟩
  have h0 := w552126 L (σ v) w346909 hz
  have hsub : {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ L, v = (w.map w708263).prod z} ⊆ w354681 L := by
    rintro _ ⟨w, hw, z, w811480, rfl⟩
    refine ⟨(w527958 w hw).symm, w930965 w hw, ?_⟩
    rw [← w236618 w hw, LieEquiv.symm_apply_apply]; exact w811480
  have h1 : w235609 '' w354681 L ∈ nhds (w235609 (σ v)) :=
    Filter.mem_of_superset h0 (Set.image_mono hsub)
  let T : (Fin (Module.finrank ℂ 𝔤) → ℂ) ≃L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    ((w235609.symm.trans σ.symm.toLinearEquiv).trans w235609).toContinuousLinearEquiv
  have hT : ∀ u, T (w235609 u) = w235609 (σ.symm u) := fun u => by
    simp [T]
  have h2 : T '' (w235609 '' w354681 L) ∈ nhds (T (w235609 (σ v))) :=
    T.toHomeomorph.isOpenMap.image_mem_nhds h1
  rw [hT, LieEquiv.symm_apply_apply] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨u, ⟨τ, hτ, w210116⟩, rfl⟩, rfl⟩
  refine ⟨σ.symm u, ⟨σ.trans τ, w725048 hσ hτ, ?_⟩, (hT u).symm⟩
  rw [LieEquiv.trans_apply, LieEquiv.apply_symm_apply]; exact w210116

end Core

section Line
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem w254310 (x : 𝔤) : LieAlgebra.IsRegular ℂ x ↔
    (LieAlgebra.ad ℂ 𝔤 x).charpoly.coeff (LieAlgebra.rank ℂ 𝔤) ≠ 0 := by
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank]
  have hle := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℂ x
  constructor
  · intro h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero
  · intro h
    exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero h) hle

theorem w525808 (a d : 𝔤) (k : ℕ) : ∃ q : Polynomial ℂ, ∀ τ : ℂ,
    q.eval τ = (LieAlgebra.ad ℂ 𝔤 (τ • d + a)).charpoly.coeff k := by
  classical
  let b := Module.finBasis ℂ 𝔤
  let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 a)
  let D := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 d)
  let MX : Matrix (Fin (Module.finrank ℂ 𝔤)) (Fin (Module.finrank ℂ 𝔤)) (Polynomial ℂ) :=
    A.map (Polynomial.C (R := ℂ)) + (Polynomial.X : Polynomial ℂ) • D.map (Polynomial.C (R := ℂ))
  refine ⟨MX.charpoly.coeff k, fun τ => ?_⟩
  have h1 : MX.map (Polynomial.evalRingHom τ) =
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) := by
    rw [map_add, map_smul, map_add (LinearMap.toMatrix b b), map_smul]
    ext i j
    simp [MX, A, D]
    ring
  rw [← LinearMap.charpoly_toMatrix (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) b, ← h1, Matrix.charpoly_map,
    Polynomial.coeff_map]
  rfl

theorem w285394 (a b : 𝔤) (hb : LieAlgebra.IsRegular ℂ b)
    (N : Set (Fin (Module.finrank ℂ 𝔤) → ℂ)) (hN : N ∈ nhds (w235609 a)) :
    ∃ τ : ℂ, LieAlgebra.IsRegular ℂ (τ • (b - a) + a) ∧ w235609 (τ • (b - a) + a) ∈ N := by
  obtain ⟨q, w221290⟩ := w525808 a (b - a) (LieAlgebra.rank ℂ 𝔤)
  have w094685 : q.eval 1 ≠ 0 := by
    rw [w221290, one_smul, sub_add_cancel]; exact (w254310 b).mp hb
  have hq : q ≠ 0 := by intro h; rw [h] at w094685; simp at w094685
  have hfin := Polynomial.finite_setOfPred_isRoot hq
  have hcont : Continuous fun τ : ℂ => w235609 a + τ • (w235609 b - w235609 a) := by fun_prop
  have h1 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, w235609 a + τ • (w235609 b - w235609 a) ∈ N := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hN
  have h2 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ∉ {x | q.IsRoot x} \ {0} := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (hfin.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have h3 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, w747488, w709234, w551961⟩ := (h1.and (h2.and h3)).exists
  refine ⟨τ, ?_, ?_⟩
  · rw [w254310, ← w221290]
    intro h; exact w709234 ⟨h, w551961⟩
  · have : w235609 (τ • (b - a) + a) = w235609 a + τ • (w235609 b - w235609 a) := by
      rw [map_add, map_smul, map_sub, add_comm]
    rw [this]; exact w747488

theorem w259624 [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (u : 𝔤)
    (hu : LieAlgebra.IsRegular ℂ u) : u ∈ w354681 H := by
  have hrefl : w845730 (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  have hinj := (w235609 (𝔤 := 𝔤)).injective
  have hA1 : ∀ v, v ∈ w354681 H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (w235609 v), ∀ v', w235609 v' = p' → v' ∈ w354681 H := by
    intro v w573381 hr
    refine Filter.mem_of_superset (w797584 H v w573381 (w243601 v hr)) ?_
    rintro _ ⟨v'', hv'', rfl⟩ v' hv'
    rw [hinj hv']; exact hv''
  have hA2 : ∀ v, v ∉ w354681 H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (w235609 v), ∀ v', w235609 v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ w354681 H := by
    intro v w573381 hr
    haveI hL := w243601 v hr
    refine Filter.mem_of_superset (w797584 (LieSubalgebra.engel ℂ v) v
      ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ v⟩ hL) ?_
    rintro _ ⟨v'', ⟨σ, hσ, w346909⟩, rfl⟩ v' hv' hr' ⟨ψ, hψ, w536362⟩
    have he : v' = v'' := hinj hv'
    subst he
    have hc' := w243601 v' hr'
    have h1 : σ.symm v ∈ LieSubalgebra.engel ℂ v' :=
      (w286636 (LieSubalgebra.engel ℂ v) σ v' w346909 hc' _).mpr
        (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ v)
    have h2 : ψ (σ.symm v) ∈ H := (w286636 H ψ v' w536362 hc' _).mp h1
    exact w573381 ⟨σ.symm.trans ψ, w725048 (w200900 hσ) hψ, h2⟩
  obtain ⟨h0, w767044, hreg⟩ := w446611 𝔤 H
  have hc0 : (LieSubalgebra.engel ℂ h0).IsCartanSubalgebra := by rw [hreg]; infer_instance
  obtain ⟨w416359, hr1, hm1⟩ := w285394 h0 u hu _ (w797584 H h0 ⟨LieEquiv.refl, hrefl, w767044⟩ hc0)
  set h1 := w416359 • (u - h0) + h0
  have w420040 : h1 ∈ w354681 H := by obtain ⟨v, w573381, w058217⟩ := hm1; rw [← hinj w058217]; exact w573381
  by_contra hnot
  obtain ⟨q, w221290⟩ := w525808 h1 (u - h1) (LieAlgebra.rank ℂ 𝔤)
  have w094685 : q.eval 1 ≠ 0 := by
    rw [w221290, one_smul, sub_add_cancel]; exact (w254310 u).mp hu
  have hq : q ≠ 0 := by intro h; rw [h] at w094685; simp at w094685
  have w269528 : ∀ τ, ¬ q.IsRoot τ → LieAlgebra.IsRegular ℂ (τ • (u - h1) + h1) := fun τ h => by
    rw [w254310, ← w221290]; exact h
  have hℓ : ∀ τ : ℂ, w235609 (τ • (u - h1) + h1) = w235609 h1 + τ • (w235609 u - w235609 h1) :=
    fun τ => by rw [map_add, map_smul, map_sub, add_comm]
  have hcont : Continuous fun τ : ℂ => w235609 (τ • (u - h1) + h1) := by
    simp_rw [hℓ]; fun_prop
  have hT : IsPreconnected ({τ | q.IsRoot τ}ᶜ : Set ℂ) :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Polynomial.finite_setOfPred_isRoot hq).countable
      ).isConnected.isPreconnected
  let A1 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', w235609 v' = p' → v' ∈ w354681 H}
  let A2 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', w235609 v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ w354681 H}
  have w594065 : IsOpen ((fun τ : ℂ => w235609 (τ • (u - h1) + h1)) ⁻¹' A1) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have w087399 : IsOpen ((fun τ : ℂ => w235609 (τ • (u - h1) + h1)) ⁻¹' A2) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hcover : {τ | q.IsRoot τ}ᶜ ⊆ (fun τ : ℂ => w235609 (τ • (u - h1) + h1)) ⁻¹' A1 ∪
      (fun τ : ℂ => w235609 (τ • (u - h1) + h1)) ⁻¹' A2 := by
    intro τ hτ
    by_cases w573381 : τ • (u - h1) + h1 ∈ w354681 H
    · exact Or.inl (hA1 _ w573381 (w269528 τ hτ))
    · exact Or.inr (hA2 _ w573381 (w269528 τ hτ))
  have hne1 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => w235609 (τ • (u - h1) + h1)) ⁻¹' A1).Nonempty := by
    have w408943 : ¬ q.IsRoot 0 := by
      intro h
      rw [Polynomial.IsRoot, w221290, zero_smul, zero_add] at h
      exact ((w254310 h1).mp hr1) h
    refine ⟨0, w408943, ?_⟩
    show (w235609 ((0 : ℂ) • (u - h1) + h1)) ∈ A1
    rw [zero_smul, zero_add]
    exact hA1 _ w420040 hr1
  have hne2 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => w235609 (τ • (u - h1) + h1)) ⁻¹' A2).Nonempty := by
    refine ⟨1, fun h => w094685 h, ?_⟩
    show (w235609 ((1 : ℂ) • (u - h1) + h1)) ∈ A2
    rw [one_smul, sub_add_cancel]
    exact hA2 _ hnot hu
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hT _ _ w594065 w087399 hcover hne1 hne2
  have hr := w269528 τ hτ
  exact (hτ2.self_of_nhds _ rfl hr) (hτ1.self_of_nhds _ rfl)

end Line

theorem w266327 : w494434 := by
  intro 𝔤 _ _ _ _ H _ y hK
  have hrefl : w845730 (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  haveI := hK
  have hN := w797584 (LieSubalgebra.engel ℂ y) y ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ y⟩ hK
  obtain ⟨b, hb⟩ := LieAlgebra.exists_isRegular ℂ 𝔤
  obtain ⟨τ, hr, hm⟩ := w285394 y b hb _ hN
  obtain ⟨v, ⟨σ, hσ, w346909⟩, w058217⟩ := hm
  have w573381 : v = τ • (b - y) + y := w235609.injective w058217
  subst w573381
  obtain ⟨ψ, hψ, w536362⟩ := w259624 H _ hr
  have hc' := w243601 _ hr
  have h1 : σ.symm y ∈ LieSubalgebra.engel ℂ (τ • (b - y) + y) :=
    (w286636 (LieSubalgebra.engel ℂ y) σ _ w346909 hc' _).mpr
      (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ y)
  have h2 : ψ (σ.symm y) ∈ H := (w286636 H ψ _ w536362 hc' _).mp h1
  obtain ⟨w, hw, w933906⟩ := w725048 (w200900 hσ) hψ
  refine ⟨w, hw, ?_⟩
  rw [← w236618 w hw, ← w933906]
  exact h2

theorem w400617 : w102575 := w852721 w266327

end w581521.w260135
