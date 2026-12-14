module
public import P.M58367
public import P.M86014

@[expose] public section

noncomputable section

namespace w439130.v587466

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem w229840 {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) (x : A)
    (hx : x * x - x ∈ I.map (algebraMap B A)) :
    ∃ x' : A, x' - x ∈ I.map (algebraMap B A) ∧ x' * x' - x' ∈ (I ^ n).map (algebraMap B A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, by simp, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  have hle : (I ^ n).map (algebraMap B A) ≤ I.map (algebraMap B A) :=
    Ideal.map_mono (Ideal.pow_le_self hn.ne')
  have w441061 : ∀ z ∈ RingHom.ker (Ideal.Quotient.factor hle), IsNilpotent z := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow hz n
  obtain ⟨e', w681963, w311748⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ w441061
    (Ideal.Quotient.mk (I.map (algebraMap B A)) x) ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.factor_mk _ _⟩
    (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x', ?_, ?_⟩
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at w311748
  · rwa [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at w681963

theorem w096970 {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) {x x' : A}
    (hx : x * x - x ∈ (I ^ n).map (algebraMap B A)) (hx' : x' * x' - x' ∈ (I ^ n).map (algebraMap B A))
    (h : x - x' ∈ I.map (algebraMap B A)) : x - x' ∈ (I ^ n).map (algebraMap B A) := by
  rw [← Ideal.Quotient.eq]
  refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ ?_ ⟨n, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx'
  · rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow h n

theorem w210236 {y : ι → K} (𝔪 : Ideal B) (n : ℕ) (e : ι → K) (he : ∀ c, e c ∈ w667821 B y c)
    (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (w667821 B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (w667821 B y c ⊔ w667821 B y c').toSubmodule) :
    ∃ e' : ι → K, (∀ c, e' c ∈ w667821 B y c) ∧ (∀ c, e' c - e c ∈ 𝔪 • (w667821 B y c).toSubmodule) ∧
      (∀ c, e' c * e' c - e' c ∈ 𝔪 ^ n • (w667821 B y c).toSubmodule) ∧
      ∀ c c', e' c - e' c' ∈ 𝔪 ^ n • (w667821 B y c ⊔ w667821 B y c').toSubmodule := by
  have key : ∀ c, ∃ x : w667821 B y c, ((x : K) - e c ∈ 𝔪 • (w667821 B y c).toSubmodule) ∧
      (x : K) * x - x ∈ 𝔪 ^ n • (w667821 B y c).toSubmodule := by
    intro c
    obtain ⟨x, h1, h2⟩ := w229840 𝔪 n (⟨e c, he c⟩ : w667821 B y c)
      ((w825296 _ _ _).mp (hi c))
    exact ⟨x, (w825296 _ _ (x - ⟨e c, he c⟩)).mpr h1,
      (w825296 _ _ (x * x - x)).mpr h2⟩
  choose x hx1 hx2 using key
  refine ⟨fun c => x c, fun c => (x c).2, hx1, hx2, fun c c' => ?_⟩
  have mono : ∀ (I : Ideal B) {D D' : Subalgebra B K}, D ≤ D' →
      I • D.toSubmodule ≤ I • D'.toSubmodule := fun I _ _ h => Submodule.smul_mono le_rfl fun _ hz => h hz
  have hl : w667821 B y c ≤ w667821 B y c ⊔ w667821 B y c' := le_sup_left
  have hr : w667821 B y c' ≤ w667821 B y c ⊔ w667821 B y c' := le_sup_right
  let u : ↥(w667821 B y c ⊔ w667821 B y c') := ⟨x c, hl (x c).2⟩
  let u' : ↥(w667821 B y c ⊔ w667821 B y c') := ⟨x c', hr (x c').2⟩
  have h3 : (x c : K) - x c' = ((x c : K) - e c) - ((x c' : K) - e c') + (e c - e c') := by ring
  have h4 : (u : K) - u' ∈ 𝔪 • (w667821 B y c ⊔ w667821 B y c').toSubmodule := by
    show (x c : K) - x c' ∈ _
    rw [h3]
    exact add_mem (sub_mem (mono _ hl (hx1 c)) (mono _ hr (hx1 c'))) (hc c c')
  exact (w825296 _ _ (u - u')).mpr (w096970 𝔪 n
    ((w825296 _ _ (u * u - u)).mp (mono _ hl (hx2 c)))
    ((w825296 _ _ (u' * u' - u')).mp (mono _ hr (hx2 c')))
    ((w825296 _ _ (u - u')).mp h4))

theorem w129193 {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ w189907 B y m) :
    s ∈ Algebra.adjoin B (Set.range y) := by
  obtain ⟨G, -, rfl⟩ := w771575.mp hs
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, rfl⟩

theorem w794034 {y : ι → K} {m : ℕ} (I : Ideal B) {s : K} (hs : s ∈ I • w189907 B y m) (c : ι) :
    s / y c ^ m ∈ I • (w667821 B y c).toSubmodule := by
  refine Submodule.smul_induction_on hs (fun r hr t ht => ?_) (fun a b ha hb => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (w603308 ht c)
  · rw [add_div]
    exact add_mem ha hb

theorem w512478 (A : Subalgebra B K) (I : Ideal B) {t x : K} (ht : t ∈ A)
    (hx : x ∈ I • A.toSubmodule) : t * x ∈ I • A.toSubmodule := by
  have hxA : x ∈ A := Submodule.smul_le_right hx
  exact (w825296 A I (⟨t, ht⟩ * ⟨x, hxA⟩)).mpr
    (Ideal.mul_mem_left _ _ ((w825296 A I ⟨x, hxA⟩).mp hx))

theorem w801518 {A L : Type*} [CommRing A] [CommRing L] [Algebra B A] [Algebra B L]
    (φ : A →ₐ[B] L) (I : Ideal B) {x : A} (hx : x ∈ I.map (algebraMap B A)) :
    φ x ∈ I.map (algebraMap B L) := by
  have := Ideal.mem_map_of_mem (φ : A →+* L) hx
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this

theorem w445830 {A : Type*} [CommRing A] [Algebra B A] {I : Ideal B}
    (hI : ∀ r ∈ I, algebraMap B A r = 0) {z : A} (hz : z ∈ I.map (algebraMap B A)) : z = 0 := by
  have hle : I.map (algebraMap B A) ≤ ⊥ := Ideal.map_le_iff_le_comap.mpr fun r hr => by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hI r hr
  exact Ideal.mem_bot.mp (hle hz)

theorem w706951 [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B)
    [𝔪.IsMaximal] {m : ℕ} (hs : ∀ n, w623963 B y (𝔪 ^ n) m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : w667821 B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, w834210 y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    (e : ι → K) (he : ∀ c, e c ∈ w667821 B y c) (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (w667821 B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (w667821 B y c ⊔ w667821 B y c').toSubmodule) (he₀ : ψ ⟨e c₀, he c₀⟩ = 0) (c : ι) :
    e c ∈ 𝔪 • (w667821 B y c).toSubmodule := by
  classical
  let w617383 := Algebra.adjoin B (Set.range y)
  have : Nontrivial B := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  have : Algebra.FiniteType B w617383 :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing w617383 := Algebra.FiniteType.isNoetherianRing B w617383
  let G : Submodule B w617383 := (w189907 B y m).comap w617383.val.toLinearMap
  have w309902 : G.map w617383.val.toLinearMap = w189907 B y m :=
    le_antisymm (Submodule.map_comap_le _ _) fun t ht => ⟨⟨t, w129193 ht⟩, ht, rfl⟩
  have w742162 : G.FG := Submodule.fg_of_fg_map_injective w617383.val.toLinearMap Subtype.val_injective
    (w309902 ▸ w956448 y m)
  obtain ⟨ν, Q, w146387, w376242, w853793⟩ := w439130.w056416.w110160 s G w742162
  have : Module.Finite B (w617383 ⧸ Q) := w439130.w056416.w704646 s w146387
  let φ : G →ₗ[B] w617383 ⧸ Q := (Ideal.Quotient.mkₐ B Q).toLinearMap ∘ₗ G.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (w853793 _ x.2 (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨n₀, hn₀⟩ := w439130.w056416.w427294 φ hφ 𝔪
  obtain ⟨n, hn⟩ : ∃ n, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : n ≠ 0 := by omega
  obtain ⟨e', w083123, w772279, w966682, w317062⟩ := w210236 𝔪 n e he hi hc
  obtain ⟨b, hb, hbt⟩ := hs n (fun c' => e' c' * (y c / y c') ^ m)
    (fun c' => Subalgebra.mul_mem _ (w083123 c') (Subalgebra.pow_mem _ (w834210 y c c') m))
    (fun c₁ c₂ => by
      have h1 := hy c₁
      have h2 := hy c₂
      have hk : (y c₂ / y c₁) ^ m * (y c / y c₂) ^ m = (y c / y c₁) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
      have heq : e' c₁ * (y c / y c₁) ^ m - (y c₂ / y c₁) ^ m * (e' c₂ * (y c / y c₂) ^ m) =
          (y c / y c₁) ^ m * (e' c₁ - e' c₂) := by
        linear_combination (-e' c₂) * hk
      rw [heq]
      exact w512478 _ _
        ((le_sup_left : w667821 B y c₁ ≤ _) (Subalgebra.pow_mem _ (w834210 y c c₁) m)) (w317062 c₁ c₂))
  let w164460 : Ideal w617383 := Q ⊔ (𝔪 ^ n).map (algebraMap B w617383)
  have w355344 : ∀ a ∈ w164460, ((Ideal.Quotient.mkₐ B 𝔪).comp s) a = 0 := by
    intro a ha
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    have hsx : s x ∈ 𝔪 := by
      have := w801518 s (𝔪 ^ n) hx
      rw [Algebra.algebraMap_self, Ideal.map_id] at this
      exact Ideal.pow_le_self hn1 this
    rw [AlgHom.comp_apply, map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (by rw [RingHom.mem_ker.mp (w376242 hq)]; exact Ideal.zero_mem _) hsx
  let σ : w617383 ⧸ w164460 →ₐ[B] B ⧸ 𝔪 := Ideal.Quotient.liftₐ w164460 ((Ideal.Quotient.mkₐ B 𝔪).comp s) w355344
  have hσ : ∀ a, σ (Ideal.Quotient.mk w164460 a) = Ideal.Quotient.mk 𝔪 (s a) := fun a => rfl
  have hnil : ∀ z, σ z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem] at hz
    have ha : a ∈ RingHom.ker s ⊔ 𝔪.map (algebraMap B w617383) := by
      have : a = (a - algebraMap B w617383 (s a)) + algebraMap B w617383 (s a) := by ring
      rw [this]
      refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hz)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine ⟨ν + n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine (sup_le_sup w146387 (Ideal.map_pow _ _ _).ge) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ha _))
  have w262360 : ∀ z ∈ (𝔪 ^ n).map (algebraMap B (w617383 ⧸ w164460)), z = 0 := fun z hz =>
    w445830 (fun r hr => by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)) hz
  let y₀ : w617383 := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  have w872660 : IsUnit (w617383.val y₀) := (hy c₀).isUnit
  have w713276 : Ideal.Quotient.mk 𝔪 (s y₀) ≠ 0 := fun h => h₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have w066542 : IsUnit (Ideal.Quotient.mkₐ B w164460 y₀) := by
    obtain ⟨v, w573381⟩ := Ideal.Quotient.exists_inv w713276
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : IsNilpotent (1 - Ideal.Quotient.mk w164460 y₀ * algebraMap B (w617383 ⧸ w164460) w) := by
      refine hnil _ ?_
      rw [map_sub, map_one, map_mul, hσ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, w573381, sub_self]
    have h2 : IsUnit (Ideal.Quotient.mk w164460 y₀ * algebraMap B (w617383 ⧸ w164460) w) := by
      have := h1.isUnit_sub_one.neg
      rwa [neg_sub, sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  let S := Localization.Away y₀
  let w413455 : S →ₐ[B] K := IsLocalization.Away.liftAlgHom y₀ w872660
  have w878108 : ∀ a : w617383, w413455 (algebraMap w617383 S a) = a := fun a => IsLocalization.Away.lift_eq y₀ w872660 a
  have hfK : Function.Injective w413455 := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers y₀) (w413455 : S →+* K)).mpr
      fun a a' => ⟨fun h => by rw [h], fun h => ?_⟩
    change w413455 (algebraMap w617383 S a) = w413455 (algebraMap w617383 S a') at h
    rw [w878108, w878108] at h
    rw [Subtype.ext h]
  have w889304 : w413455 (IsLocalization.Away.invSelf y₀) = (y c₀)⁻¹ := by
    have := congrArg w413455 (IsLocalization.Away.mul_invSelf (S := S) y₀)
    rw [map_mul, map_one, w878108] at this
    exact eq_inv_of_mul_eq_one_right this
  have hle : w667821 B y c₀ ≤ w413455.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap w617383 S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀, ?_⟩
    change w413455 (algebraMap w617383 S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀) =
      y a / y c₀
    rw [map_mul, w878108, w889304, div_eq_mul_inv])
  let w644929 : S →ₐ[B] w617383 ⧸ w164460 := IsLocalization.Away.liftAlgHom y₀ w066542
  have w761910 : ∀ a : w617383, w644929 (algebraMap w617383 S a) = Ideal.Quotient.mk w164460 a := fun a =>
    IsLocalization.Away.lift_eq y₀ w066542 a
  let ρ : w667821 B y c₀ →ₐ[B] w617383 ⧸ w164460 :=
    w644929.comp ((AlgEquiv.ofInjective w413455 hfK).symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hρ : ∀ (t : w667821 B y c₀) (a : w617383) (k : ℕ), (t : K) * y c₀ ^ k = a →
      ρ t * Ideal.Quotient.mk w164460 y₀ ^ k = Ideal.Quotient.mk w164460 a := by
    intro t a k h
    have hfz : w413455 ((AlgEquiv.ofInjective w413455 hfK).symm (Subalgebra.inclusion hle t)) = t := by
      have := congrArg Subtype.val
        ((AlgEquiv.ofInjective w413455 hfK).apply_symm_apply (Subalgebra.inclusion hle t))
      rwa [AlgEquiv.ofInjective_apply] at this
    have h2 : (AlgEquiv.ofInjective w413455 hfK).symm (Subalgebra.inclusion hle t) * algebraMap w617383 S y₀ ^ k =
        algebraMap w617383 S a := hfK (by rw [map_mul, map_pow, w878108, w878108, hfz]; exact h)
    have h3 := congrArg w644929 h2
    rw [map_mul, map_pow, w761910, w761910] at h3
    exact h3
  have hP2 : ∀ t : w667821 B y c₀, σ (ρ t) = ψ t := by
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := hρ ⟨y a / y c₀, w834210 y a c₀⟩ ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ 1
        (by rw [pow_one]; exact div_mul_cancel₀ _ (hy c₀))
      have h2 := congrArg σ h1
      rw [map_mul, map_pow, pow_one, hσ, hσ] at h2
      exact mul_right_cancel₀ w713276 (h2.trans (hψ a).symm)
    | algebraMap r =>
      show σ (ρ (algebraMap B _ r)) = ψ (algebraMap B _ r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add x x' hx hx' ihx w318286 =>
      show σ (ρ (⟨x, hx⟩ + ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ + ⟨x', hx'⟩)
      rw [map_add, map_add, map_add, ihx, w318286]
    | mul x x' hx hx' ihx w318286 =>
      show σ (ρ (⟨x, hx⟩ * ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ * ⟨x', hx'⟩)
      rw [map_mul, map_mul, map_mul, ihx, w318286]
  let E : w667821 B y c₀ := ⟨e' c₀, w083123 c₀⟩
  have hE : ρ E = 0 := by
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ (hnil _ ?_)
    · rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact w262360 _ (w801518 ρ _ ((w825296 _ _ (E * E - E)).mp (w966682 c₀)))
    · have h1 : ψ E = ψ ⟨e c₀, he c₀⟩ + ψ (E - ⟨e c₀, he c₀⟩) := by
        rw [← map_add]
        congr 1
        abel
      rw [hP2, h1, he₀, zero_add]
      exact w445830 (fun r hr => by
          rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hr)
        (w801518 ψ 𝔪 ((w825296 _ _ (E - ⟨e c₀, he c₀⟩)).mp (w772279 c₀)))
  have w977654 : b ∈ w617383 := w129193 hb
  let T : w667821 B y c₀ := ⟨b / y c₀ ^ m, w603308 hb c₀⟩
  let w687485 : w667821 B y c₀ := E * ⟨(y c / y c₀) ^ m, Subalgebra.pow_mem _ (w834210 y c c₀) m⟩
  have hT : ρ T = 0 := by
    have h1 : T - w687485 ∈ (𝔪 ^ n).map (algebraMap B (w667821 B y c₀)) :=
      (w825296 _ _ (T - w687485)).mp (hbt c₀)
    have h2 := w262360 _ (w801518 ρ _ h1)
    rwa [map_sub, map_mul, hE, zero_mul, sub_zero] at h2
  have hbL : Ideal.Quotient.mk w164460 ⟨b, w977654⟩ = 0 := by
    rw [← hρ T ⟨b, w977654⟩ m (div_mul_cancel₀ _ (pow_ne_zero _ (hy c₀))), hT, zero_mul]
  have w701762 : (⟨b, w977654⟩ : w617383) ∈ w164460 := Ideal.Quotient.eq_zero_iff_mem.mp hbL
  have hbG : (⟨b, w977654⟩ : w617383) ∈ G := hb
  have w316684 : φ ⟨⟨b, w977654⟩, hbG⟩ ∈ 𝔪 ^ n₀ • (⊤ : Submodule B (w617383 ⧸ Q)) := by
    obtain ⟨q, hq, x, hx, w255491⟩ := Submodule.mem_sup.mp w701762
    have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule B w617383) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h1 : φ ⟨⟨b, w977654⟩, hbG⟩ = (Ideal.Quotient.mkₐ B Q).toLinearMap x := by
      change Ideal.Quotient.mk Q (⟨b, w977654⟩ : w617383) = Ideal.Quotient.mk Q x
      rw [← w255491, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
    rw [h1]
    have h2 := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B Q).toLinearMap) hx'
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top h2
  have w367314 : b ∈ 𝔪 • w189907 B y m := by
    have h1 := Submodule.mem_map_of_mem (f := w617383.val.toLinearMap ∘ₗ G.subtype) (hn₀ _ w316684)
    rw [Submodule.map_smul''] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htc : e' c * (y c / y c) ^ m = e' c := by rw [div_self (hy c), one_pow, mul_one]
  have hbc : b / y c ^ m - e' c ∈ 𝔪 • (w667821 B y c).toSubmodule := by
    have h1 := hbt c
    simp only [htc] at h1
    exact Submodule.smul_mono (Ideal.pow_le_self hn1) le_rfl h1
  have heq : e c = b / y c ^ m - (b / y c ^ m - e' c) - (e' c - e c) := by ring
  rw [heq]
  exact sub_mem (sub_mem (w794034 𝔪 w367314 c) hbc) (w772279 c)

end w439130.v587466
