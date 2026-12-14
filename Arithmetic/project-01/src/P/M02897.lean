module

public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

variable {p : ℕ} {A K V : Type} [CommRing A] [CommRing K] [CommRing V]

private theorem w625388 {T : Type} [SetLike T K] [SubringClass T K] (s : T) {a b : K}
    (ha : a ∈ s) (hb : b ∈ s) : v978183 p a b ∈ s :=
  sum_mem fun _ _ => mul_mem (mul_mem (pow_mem ha _) (pow_mem hb _)) (natCast_mem _ _)

private theorem w020940 {π : A →+* K} {ε : K} {δ : A → K} (h : w221475 p π ε δ) (a : A) :
    δ (-a) = ε * v978183 p (π a) (π (-a)) - δ a := by
  have := h.map_add a (-a)
  rw [add_neg_cancel, h.v558892] at this
  linear_combination -this

private theorem w049282 {first : V →+* K} {second : V → K} {ε : K}
    (hV : w221475 p first ε second) (hbij : Function.Bijective fun v => (first v, second v))
    {π : A →+* K} {δ : A → K} (hδ : w221475 p π ε δ) :
    ∃ ξ : A →+* V, ∀ a, first (ξ a) = π a ∧ second (ξ a) = δ a := by
  choose f hf using fun a => hbij.2 (π a, δ a)
  simp only [Prod.ext_iff] at hf
  have w494901 {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  refine ⟨{
      toFun := f
      map_one' := w494901 ?_ ?_
      map_mul' a b := w494901 ?_ ?_
      map_zero' := w494901 ?_ ?_
      map_add' a b := w494901 ?_ ?_ }, hf⟩ <;>
  simp only [hf, map_one, map_mul, map_zero, map_add, hV.v117787, hV.map_mul, hV.v558892,
    hV.map_add, hδ.v117787, hδ.map_mul, hδ.v558892, hδ.map_add]

theorem w141531 : w408024 := by
  intro w375851 w418798 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 Γ φ t z δ ϖ hφ w694793
  have hp : p.Prime := Fact.out
  obtain ⟨δ₀, hlift, heq⟩ := w694793
  obtain ⟨V, _, first, second, hV, hbij⟩ := w375851 p K 1
  have w494901 {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  set K₀ := (algebraMap R K).range
  obtain ⟨τ₀, w242663⟩ := hbij.2 (algebraMap R K t, algebraMap R K z)
  obtain ⟨τ₁, hτ₁⟩ := hbij.2
    (algebraMap R K ↑t⁻¹, algebraMap R K (-((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z)))
  simp only [Prod.ext_iff] at w242663 hτ₁
  have w084885 : τ₀ * τ₁ = 1 := by
    have ht : (t : R) ^ p * (↑t⁻¹ : R) ^ p = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    refine w494901 ?_ ?_
    · rw [map_mul, w242663.1, hτ₁.1, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [hV.map_mul, w242663.1, w242663.2, hτ₁.1, hτ₁.2, hV.v117787, ← map_pow, ← map_pow, ← map_mul,
        ← map_mul, ← map_add]
      rw [show (t : R) ^ p * -((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z) + (↑t⁻¹ : R) ^ p * z = 0 by
        linear_combination (-((↑t⁻¹ : R) ^ p * z)) * ht, map_zero]
  let τ : Vˣ := ⟨τ₀, τ₁, w084885, by rwa [mul_comm]⟩
  have w623877 (d : ℤ) : first ((τ ^ d : Vˣ) : V) = algebraMap R K ((t ^ d : Rˣ) : R) := by
    have h₁ : Units.map (first : V →* K) τ = Units.map (algebraMap R K : R →* K) t :=
      Units.ext w242663.1
    have := congrArg (fun u : Kˣ => ((u ^ d : Kˣ) : K)) h₁
    simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] using this
  have hτ : (τ : V) = τ₀ := rfl
  have hτ' : ((τ⁻¹ : Vˣ) : V) = τ₁ := rfl
  have hK {x : R} : algebraMap R K x ∈ K₀ := ⟨x, rfl⟩
  have w522194 (d : ℤ) : second ((τ ^ d : Vˣ) : V) ∈ K₀ := by
    have hmul {v w : V} (w573381 : first v ∈ K₀) (hv' : second v ∈ K₀) (hw : first w ∈ K₀)
        (hw' : second w ∈ K₀) : second (v * w) ∈ K₀ := by
      rw [hV.map_mul]
      exact add_mem (mul_mem (pow_mem w573381 _) hw') (mul_mem (pow_mem hw _) hv')
    induction d using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, hV.v117787]; exact zero_mem _
    | succ i hi =>
      rw [zpow_add_one, Units.val_mul]
      exact hmul (by rw [w623877]; exact hK) hi (by rw [hτ, w242663.1]; exact hK)
        (by rw [hτ, w242663.2]; exact hK)
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul]
      exact hmul (by rw [w623877]; exact hK) hi (by rw [hτ', hτ₁.1]; exact hK)
        (by rw [hτ', hτ₁.2]; exact hK)
  obtain ⟨ξ, hξ⟩ := w049282 hV hbij (π := 𝒟.red) (δ := δ₀)
    (by simpa only [map_one] using hlift.w710936)
  obtain ⟨w005195, w474137⟩ := Γ.twist V ξ τ
  have hhom (d : ℤ) (v : S) (w573381 : v ∈ Γ.degree d) : first (w005195 v) = φ.onFun (𝒟.red v) ∧
      second (w005195 v) = algebraMap R K ((t ^ d : Rˣ) : R) ^ p * δ₀ v +
        𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := by
    rw [w474137 d v w573381, map_mul, hV.map_mul, w623877, (hξ v).1, (hξ v).2, hφ d v w573381,
      Algebra.smul_def]
    exact ⟨rfl, rfl⟩
  have hρ : ∀ v, first (w005195 v) = φ.onFun (𝒟.red v) := DFunLike.congr_fun
    (AddMonoidHom.eq_of_eqOn_dense (f := (first.comp w005195).toAddMonoidHom)
      (g := (φ.onFun.comp 𝒟.red).toAddMonoidHom) Γ.w526588 fun v w573381 =>
        (hhom _ v (Set.mem_iUnion.1 w573381).choose_spec).1)
  set η : S → K := fun v => second (w005195 v)
  have w237852 (d : ℤ) (v : S) (w573381 : v ∈ Γ.degree d) : η v = algebraMap R K ((t ^ d : Rˣ) : R) ^ p *
      δ₀ v + 𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := (hhom d v w573381).2
  have hη : w221475 p (φ.onFun.comp 𝒟.red) 1 η := by
    rw [show φ.onFun.comp 𝒟.red = first.comp w005195 from RingHom.ext fun v => (hρ v).symm]
    exact hV.comp w005195
  have hK₀ (b : B) : φ.onFun (𝒟.red (algebraMap B S b)) ∈ K₀ :=
    ⟨φ.w830426 (𝒟.base b), by rw [𝒟.w539188, φ.w333324]⟩
  have hbase (b : B) : η (algebraMap B S b) ∈ K₀ := by
    have hb : b ∈ AddSubgroup.closure (⋃ d, Γ.w187836 d) := Γ.w606037 ▸ trivial
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      rw [w237852 d _ (Γ.algebraMap_mem d x hx), hlift.map_algebraMap, 𝒟.w539188]
      exact add_mem (mul_mem (pow_mem hK _) hK) (mul_mem (pow_mem hK _) (w522194 d))
    | zero => rw [map_zero, hη.v558892]; exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, hη.map_add]
      exact sub_mem (add_mem hx hy) (mul_mem (one_mem _) (w625388 _ (hK₀ x) (hK₀ y)))
    | neg x _ hx =>
      rw [map_neg, w020940 hη]
      exact sub_mem (mul_mem (one_mem _) (w625388 _ (hK₀ x) (map_neg (algebraMap B S) x ▸
        hK₀ (-x)))) hx
  choose δ' w472162 using hbase
  refine ⟨δ', ⟨fun a b => 𝒟.injective ?_, fun a b => 𝒟.injective ?_⟩, fun b hb => 𝒟.injective ?_,
    η, by rw [map_one]; exact hη, fun b => (w472162 b).symm, ?_, ?_⟩
  · simp only [w472162, map_add, hη.map_add, map_sub, map_mul, map_one, RingHom.comp_apply,
      w339130, 𝒟.w539188, φ.w333324]
  · simp only [w472162, map_mul, hη.map_mul, map_add, map_pow, RingHom.comp_apply,
      𝒟.w539188, φ.w333324]
  · rw [w472162, w237852 1 _ (Γ.algebraMap_mem 1 b hb), zpow_one, zpow_one, hτ, w242663.2,
      hlift.map_algebraMap, 𝒟.w539188]
    simp only [map_add, map_mul, map_pow]
    ring
  · intro c v w573381
    have w770969 (x : S) (hx : x ∈ 𝒟.w360106 c) : φ.onFun (𝒟.red x) ∈ 𝒟.w667821 c :=
      φ.w934828 c _ (𝒟.w851562 c x hx)
    suffices ∀ x ∈ AddSubgroup.closure ((⋃ d, Γ.degree d) ∩ 𝒟.w360106 c),
        x ∈ 𝒟.w360106 c ∧ 𝒟.pole c ^ n * η x ∈ 𝒟.w667821 c from
      (this v (Γ.w821762 c v w573381)).2
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hx.1
      obtain ⟨r, hr⟩ := w522194 d
      refine ⟨hx.2, ?_⟩
      rw [w237852 d x hd, ← hr]
      rw [mul_add, mul_left_comm]
      exact add_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _)
        (hlift.w321705 c x hx.2)) (mul_mem (pow_mem (𝒟.w020495 c) _)
          (mul_mem (pow_mem (𝒟.w851562 c x hx.2) _) (Subalgebra.algebraMap_mem _ _)))
    | zero => exact ⟨zero_mem _, by rw [hη.v558892, mul_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, ?_⟩
      rw [hη.map_add, mul_sub, mul_add]
      exact sub_mem (add_mem hx.2 hy.2) (mul_mem (pow_mem (𝒟.w020495 c) _)
        (mul_mem (one_mem _) (w625388 _ (w770969 x hx.1) (w770969 y hy.1))))
    | neg x _ hx =>
      refine ⟨neg_mem hx.1, ?_⟩
      rw [w020940 hη, mul_sub]
      exact sub_mem (mul_mem (pow_mem (𝒟.w020495 c) _)
        (mul_mem (one_mem _) (w625388 _ (w770969 x hx.1) (w770969 _ (neg_mem hx.1))))) hx.2
  · intro v b
    set D := 𝒟.field b
    let F : S →+ K := AddMonoidHom.mk' (fun v => φ.onFun (𝒟.red v) ^ (p - 1) *
        D (φ.onFun (𝒟.red v)) + D (η v) - ∑ a, 𝒟.field a (φ.onFun (𝒟.red v)) ^ p *
          (ϖ a : Fin g → K) b) fun v w => by
      simp only [map_add, hη.map_add, map_sub, one_mul, RingHom.comp_apply,
        w418798 p hp R K, add_pow_char, add_mul, Finset.sum_add_distrib]
      ring
    have hF : F = 0 := AddMonoidHom.eq_of_eqOn_dense Γ.w526588 fun v w573381 => by
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 w573381
      obtain ⟨r, hr⟩ := w522194 d
      have e := heq v b
      rw [map_one, one_mul] at e
      have w058356 (f : Derivation R K K) (c : R) (x : K) :
          f (algebraMap R K c * x) = algebraMap R K c * f x := by
        rw [f.leibniz, f.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
      have w238492 : D (𝒟.red v ^ p * algebraMap R K r) = 0 := by
        rw [D.leibniz, D.map_algebraMap, D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero,
          zero_mul, smul_zero, smul_zero, zero_add]
      have hu : algebraMap R K ((t ^ d : Rˣ) : R) ^ (p - 1) * algebraMap R K ((t ^ d : Rˣ) : R) =
          algebraMap R K ((t ^ d : Rˣ) : R) ^ p := pow_sub_one_mul hp.ne_zero _
      simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, w237852 d v hd, ← hr,
        hφ d v hd, Algebra.smul_def]
      rw [map_add, w238492, add_zero, ← map_pow, w058356, w058356, map_pow]
      simp only [w058356, mul_pow, mul_assoc, ← Finset.mul_sum]
      linear_combination algebraMap R K ((t ^ d : Rˣ) : R) ^ p * e +
        𝒟.red v ^ (p - 1) * D (𝒟.red v) * hu
    have := DFunLike.congr_fun hF v
    simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, sub_eq_zero] at this
    rw [map_one, one_mul]
    exact this

end w439130.w611278.v160468
