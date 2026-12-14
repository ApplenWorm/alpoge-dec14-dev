module
public import P.M75891
public import P.M90359
public import P.M99019
public import P.M16539

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual

open NumberField IsDedekindDomain w681870
open scoped NNReal

namespace w897831

section w461013

variable {F : Type} [Field F] [Algebra w687479 F] {g : ℕ}

def w849446 (v : Valuation F ℝ≥0) (T : Fin g → F) (f : F) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D w687479 F f = ∑ i, a i • KaehlerDifferential.D w687479 F (T i)

theorem w721422 (v : Valuation F ℝ≥0) (T : Fin g → F) (c : w687479) :
    w849446 v T (algebraMap w687479 F c) :=
  ⟨0, fun _ => by simp, by simp⟩

variable {v : Valuation F ℝ≥0} {T : Fin g → F} {x y : F}

theorem w849446.add (hx : w849446 v T x) (hy : w849446 v T y) : w849446 v T (x + y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a + b, fun i => (Valuation.map_add _ _ _).trans (max_le (ha i) (hb i)), ?_⟩
  rw [map_add, hxa, hyb, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem w849446.mul (hx : w849446 v T x) (hy : w849446 v T y) (hx1 : v x ≤ 1) (hy1 : v y ≤ 1) :
    w849446 v T (x * y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨fun i => x * b i + y * a i, fun i => (Valuation.map_add _ _ _).trans (max_le ?_ ?_), ?_⟩
  · rw [map_mul]; exact mul_le_one' hx1 (hb i)
  · rw [map_mul]; exact mul_le_one' hy1 (ha i)
  · rw [Derivation.leibniz, hxa, hyb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

theorem w849446.v308409 (hx : w849446 v T x) (h1 : v x = 1) : w849446 v T x⁻¹ := by
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨fun i => -x⁻¹ ^ 2 * a i, fun i => ?_, ?_⟩
  · rw [map_mul, Valuation.map_neg, map_pow, map_inv₀, h1, inv_one, one_pow, one_mul]
    exact ha i
  · rw [Derivation.leibniz_inv, hxa, Finset.smul_sum]
    simp only [smul_smul]

theorem w624053 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {a : L →+* w687479}
    {ψ : K →+* F} (w005232 : w475692 a ψ) {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K}
    {T : Fin g → K} (hch : w449565 w O T) (w573381 : ∀ z ∈ O, v (ψ z) ≤ 1) {z : K} (hz : z ∈ O) :
    w849446 v (ψ ∘ T) (ψ z) := by
  obtain ⟨c, hc, hD⟩ := hch.span z hz
  letI : Algebra L w687479 := a.toAlgebra
  letI : Algebra K F := ψ.toAlgebra
  letI : Algebra L F := (ψ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L w687479 F := IsScalarTower.of_algebraMap_eq fun y => RingHom.congr_fun w005232.1 y
  exact ⟨fun i => ψ (c i), fun i => w573381 _ (hc i),
    w901816.w114710 (L₄ := w687479) (w241775 := F) T z c hD⟩

end w461013

section Constants

theorem w304577 (s : w267866) {L : Type} [Field L] [NumberField L] (a : L →+* w687479) (r : 𝓞 L) :
    s.v (a r) ≤ 1 := by
  have hint : IsIntegral ℤ (a r) := (RingOfIntegers.isIntegral_coe r).map a.toIntAlgHom
  exact (Valuation.integer.integers s.v).mem_of_integral (hint.tower_top (A := s.v.integer))

theorem w406803 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem w516749 {s : w267866} {L : Type} [Field L] [NumberField L] {a : L →+* w687479}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.w652623 a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [w406803 _ ((map_ne_zero a).2 hc), w406803 _ hc, ← map_inv₀, hw]

theorem w965236 (s : w267866) {L : Type} [Field L] [NumberField L] (a : L →+* w687479) :
    ∃ w : HeightOneSpectrum (𝓞 L), s.w652623 a w := by
  classical
  let f : 𝓞 L →+* w687479 := a.comp (algebraMap (𝓞 L) L)
  have hle : ∀ r, s.v (f r) ≤ 1 := w304577 s a
  let P : Ideal (𝓞 L) :=
    { carrier := {r | s.v (f r) < 1}
      add_mem' := fun {x y} (hx : s.v (f x) < 1) (hy : s.v (f y) < 1) => show s.v (f (x + y)) < 1 by
        rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := show s.v (f 0) < 1 by simp
      smul_mem' := fun c x (hx : s.v (f x) < 1) => show s.v (f (c * x)) < 1 by
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (hle c)).trans_lt hx }
  have hmem : ∀ r, r ∈ P ↔ s.v (f r) < 1 := fun _ => Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 := (hmem 1).1 (h ▸ Submodule.mem_top)
      simp at h1
    · by_contra w713276
      simp only [not_or, hmem, not_lt] at w713276
      have h2 := (hmem _).1 hxy
      rw [map_mul, map_mul, le_antisymm (hle x) w713276.1, le_antisymm (hle y) w713276.2, one_mul] at h2
      exact lt_irrefl _ h2
  have hp : (s.p : w687479) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
  have w713276 : P ≠ ⊥ := by
    intro h
    have hpP : (s.p : 𝓞 L) ∈ P := (hmem _).2 (by rw [map_natCast]; exact s.lt)
    rw [h, Ideal.mem_bot] at hpP
    have := congrArg f hpP
    rw [map_natCast, map_zero] at this
    exact hp this
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, w713276⟩
  refine ⟨w, fun c => ?_⟩
  have key := w398652.w968185 L w (s.v.comap a).valuationSubring (fun r => hle r)
    (fun r hr x hx h1 => by
      have h2 : s.v (a ((r : L) * x)) < 1 := by
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le ((hmem r).1 hr) hx
      rw [h1, map_one, map_one] at h2
      exact lt_irrefl _ h2) c
  exact key

theorem w319734 {s : w267866} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* w687479} {a' : L' →+* w687479} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.w652623 a w) (hw' : s.w652623 a' w') :
    w886516 w w' := fun c => by
  rw [← w516749 hw', ← w516749 hw, ← RingHom.comp_apply, hb]

theorem w224607 {L : Type} [Field L] [NumberField L] (a : L →+* w687479) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L w687479) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L w687479 := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ w687479) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end Constants

end w897831

open w897831 in
theorem w410246 (hA : w644333) (hB : w571840) : w881443 := by
  intro _ w106705 _ w098618 w397415 L K F _ _ _ _ _ _ a ψ w005232 g s w O T w221939 hch w156263
  classical
  obtain ⟨wK, hwK, w171531⟩ := hA L K w O (s.v.comap a) hch.smooth hch.above fun c => w221939 c
  obtain ⟨v, hvc, w110916⟩ := w106705 L w687479 K F a (algebraMap L K) (algebraMap w687479 F) ψ s.v wK w005232
    (w224607 a) fun x => (w171531 x).symm
  have w772319 : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => by rw [w110916]; exact hwK x
  obtain ⟨hfin, w974735⟩ := w397415 L K F a ψ w005232
  have w523915 : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : w687479), (S : Set F) ⊆ K₁ ∧
      algebraMap w687479 F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → w849446 v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* w687479 := algebraMap L₁ w687479
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, w264725⟩ := w974735 L₁ b a' hab
    obtain ⟨ψ', w754823, w943461, hrange⟩ := w264725 K' hK'
    obtain ⟨w', hw'⟩ := w965236 s a'
    letI : Algebra L L₁ := b.toAlgebra
    have w448920 : w886516 w w' := w319734 hab w221939 hw'
    have w118537 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, w943461]
    have w263956 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, w754823.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, w483853, w762077⟩ := hB L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' w448920
      (fun x => by rw [Valuation.comap_apply, w118537]; exact w772319 x)
      (fun c => by rw [Valuation.comap_apply, w263956]; exact hw' c)
    rw [Valuation.comap_apply, w263956] at hr1
    simp only [Valuation.comap_apply, w263956] at w483853
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := w483853 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [w263956, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | w143865
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n w143865] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ w849446 v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, w943461]
        exact ⟨(w772319 o).2 ho, w624053 w005232 hch (fun z hz => (w772319 z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, w754823.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), w721422 v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have w033726 : Set.range a' = (L₁ : Set w687479) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, w033726]
      exact hS
    · rw [← RingHom.comp_apply, w754823.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact w483853 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, w500833⟩ := w762077 y hx1
      simp only [Valuation.comap_apply] at hvt
      have w846707 : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have w157548 : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← w500833, map_mul, mul_inv_cancel_right₀ w846707]
      rw [w157548]
      exact (hA z hz).2.mul ((hA t ht).2.v308409 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨v, ⟨hvc, fun S => ?_⟩, ⟨((w098618 L K F a ψ w005232 g 1 T).1).1 w156263, fun i => (w772319 _).2 (hch.mem i),
    fun f hf => ?_⟩, fun x => (w772319 x).symm⟩
  · obtain ⟨K₁, π, hS, hπ, w452736, w237831, w483853, -⟩ := w523915 S
    exact ⟨K₁, π, hS, hπ, w452736, w237831, w483853⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := w523915 {f}
    exact hfr f (hS (by simp)) hf

public theorem w551094 : w881443 := w410246 w897831.w287241 w897831.w571840.w418113

end w439130.w611278.Dual
