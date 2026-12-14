module
public import P.M88093
public import P.M13299
public import P.M11482
public import P.M64649
public import P.M98977
public import P.M60395
public import P.M47446

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open WeierstrassCurve.Affine
open scoped MatrixGroups Classical

private noncomputable def w413657 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by rw [inv_mul_cancel_left₀ hc]; exact l.2)⟩
  invFun l := ⟨c⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma w614523 {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (n : ℕ) : L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (w413657 L L' hc h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((c * l : ℂ) ^ n)⁻¹ = (c ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma w412197 {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (w413657 L L' hc h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (c * z - c * l) ^ 2 - 1 / (c * l) ^ 2 = (c ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma w591230 {V : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ}
    {σ : ℍ} (p : ℕ) (hΛ : w266749 V Λ) (hc : c ≠ 0)
    (w481434 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (w177084 σ).lattice, z = c * ω) (u : Fin 2 → ZMod p) :
    w709496 0 p u σ = V.c₄ * V.c₆ / V.Δ * (w204964 V Λ (c * w030968 p u σ) + V.b₂ / 12) := by
  have h : ∀ z, z ∈ Λ.lattice ↔ c⁻¹ * z ∈ (w177084 σ).lattice := fun z => by
    rw [w481434]
    refine ⟨?_, fun hz => ⟨_, hz, (mul_inv_cancel_left₀ hc z).symm⟩⟩
    rintro ⟨ω, hω, rfl⟩
    rwa [inv_mul_cancel_left₀ hc]
  have hg₂ : Λ.g₂ = (c ^ 4)⁻¹ * (w177084 σ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, w614523 hc h]
    ring
  have hg₃ : Λ.g₃ = (c ^ 6)⁻¹ * (w177084 σ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, w614523 hc h]
    ring
  have h₄ : V.c₄ = (c ^ 4)⁻¹ * w235363 σ := by
    have h₁ := hΛ.1
    rw [hg₂] at h₁
    rw [w235363]
    linear_combination (-12 : ℂ) * h₁
  have h₆ : V.c₆ = (c ^ 6)⁻¹ * w325411 σ := by
    have h₁ := hΛ.2
    rw [hg₃] at h₁
    rw [w325411]
    linear_combination (-216 : ℂ) * h₁
  have hΔ : V.Δ = (c ^ 12)⁻¹ * w062041 σ := by
    have hr := V.c_relation
    rw [h₄, h₆] at hr
    rw [w062041]
    linear_combination (1 / 1728 : ℂ) * hr
  have hx : w204964 V Λ (c * w030968 p u σ) + V.b₂ / 12 = (c ^ 2)⁻¹ * w102959 p u σ := by
    rw [w204964, sub_add_cancel, w412197 hc h, w102959]
  have hk : (c ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  rw [h₄, h₆, hΔ, hx]
  rw [show (c ^ 4)⁻¹ * w235363 σ * ((c ^ 6)⁻¹ * w325411 σ) / ((c ^ 12)⁻¹ * w062041 σ) *
      ((c ^ 2)⁻¹ * w102959 p u σ) =
      (c ^ 12)⁻¹ * (w235363 σ * w325411 σ * w102959 p u σ) / ((c ^ 12)⁻¹ * w062041 σ) by ring,
    mul_div_mul_left _ _ hk]
  rfl

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem w992053 (f : Frame W p L) (hj : w420111 W ≠ 0) (hj' : w420111 W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (τ : ℂ ≃+* ℂ) (hτ : ∀ x, τ (f.ι x) = f.ι (s x))
    {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ : ℂ} (w424689 : w266749 (W.map (f.ι.comp a)) Λ₁) (hc₁ : c₁ ≠ 0)
    (w714516 : ∀ z, z ∈ Λ₁.lattice ↔ ∃ ω ∈ (w177084 (f.τ a)).lattice, z = c₁ * ω)
    (w760597 : w266749 (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂) (hc₂ : c₂ ≠ 0)
    (w037732 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (w177084 (f.τ ((s : L →+* L).comp a))).lattice, z = c₂ * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp ((s : L →+* L).comp a))) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      w565881 (τ : ℂ →+* ℂ) h (w778996 (W.map (f.ι.comp a)) Λ₁ (c₁ * w030968 p v (f.τ a))) =
        w778996 (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂
          (c₂ * w030968 p ((ε • f.S s a) *ᵥ v) (f.τ ((s : L →+* L).comp a))) := by
  set b := (s : L →+* L).comp a
  set w989068 := W.map (f.ι.comp a)
  set w103826 := W.map (f.ι.comp b) with w703229
  have hF := w532041
  obtain ⟨e₁, he₁, w265461⟩ := w446935 (f.τ a) p w424689 hc₁ w714516
  obtain ⟨e₂, he₂, w690639⟩ := w446935 (f.τ b) p w760597 hc₂ w037732
  have hΔ : W.Δ ≠ 0 := fun h₀ => hj (by simp [w420111, h₀])
  have h₄ : W.c₄ ≠ 0 := fun h₀ => hj (by simp [w420111, h₀])
  have h₆ : W.c₆ ≠ 0 := fun h₀ => hj' (by
    rw [w420111, div_eq_iff hΔ]
    linear_combination (-1 : F) * W.c_relation + W.c₆ * h₀)
  have hK : w103826.c₄ * w103826.c₆ / w103826.Δ ≠ 0 := by
    rw [w703229, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
    exact div_ne_zero (mul_ne_zero ((map_ne_zero _).2 h₄) ((map_ne_zero _).2 h₆))
      ((map_ne_zero _).2 hΔ)
  have w557112 : (f.S s a).det ≠ 0 := by
    intro h₀
    have h₁ := f.det s a
    rw [h₀, ZMod.val_zero, pow_zero] at h₁
    exact f.root.ne_one (Fact.out : p.Prime).one_lt (s.injective (h₁.trans (map_one s).symm))
  have hX : ∀ v, (τ : ℂ →+* ℂ) (w204964 w989068 Λ₁ (c₁ * w030968 p v (f.τ a))) =
      w204964 w103826 Λ₂ (c₂ * w030968 p (f.S s a *ᵥ v) (f.τ b)) := by
    intro v
    have key : τ (w709496 0 p v (f.τ a)) = w709496 0 p (f.S s a *ᵥ v) (f.τ b) := by
      rw [← f.w766872, hτ, f.w929870, f.w766872]
    rw [w591230 p w424689 hc₁ w714516 v,
      w591230 p w760597 hc₂ w037732 (f.S s a *ᵥ v)] at key
    have hc₄ : τ w989068.c₄ = w103826.c₄ := by rw [← h]; exact (WeierstrassCurve.map_c₄ w989068 (τ : ℂ →+* ℂ)).symm
    have w857313 : τ w989068.c₆ = w103826.c₆ := by rw [← h]; exact (WeierstrassCurve.map_c₆ w989068 (τ : ℂ →+* ℂ)).symm
    have hd : τ w989068.Δ = w103826.Δ := by rw [← h]; exact (WeierstrassCurve.map_Δ w989068 (τ : ℂ →+* ℂ)).symm
    have hb₂ : τ w989068.b₂ = w103826.b₂ := by rw [← h]; exact (WeierstrassCurve.map_b₂ w989068 (τ : ℂ →+* ℂ)).symm
    simp only [map_mul, map_div₀, map_add, map_ofNat, hc₄, w857313, hd, hb₂] at key
    exact add_right_cancel (mul_left_cancel₀ hK key)
  have w527694 : ∀ v, w496457 e₁ e₂ (w565881 (τ : ℂ →+* ℂ) h) *ᵥ v = f.S s a *ᵥ v ∨
      w496457 e₁ e₂ (w565881 (τ : ℂ →+* ℂ) h) *ᵥ v = -(f.S s a *ᵥ v) := by
    intro v
    by_cases w573381 : v = 0
    · left
      simp [w573381]
    refine Or.imp (fun e => he₂.1 e) (fun e => he₂.1 e) ?_
    rw [w374017 he₂, map_neg, w265461, w690639]
    have hza : c₁ * w030968 p v (f.τ a) ∉ Λ₁.lattice := by
      rw [← w827381 hF w424689, ← w265461]
      exact fun h₀ => w573381 (he₁.1 (h₀.trans (map_zero e₁).symm))
    have hzb : c₂ * w030968 p (f.S s a *ᵥ v) (f.τ b) ∉ Λ₂.lattice := by
      rw [← w827381 hF w760597, ← w690639]
      exact fun h₀ => w573381 (eq_zero_of_mulVec_eq_zero w557112 (he₂.1 (h₀.trans (map_zero e₂).symm)))
    obtain ⟨hna, hPa⟩ := w251174 hF w424689 hza
    obtain ⟨hnb, hPb⟩ := w251174 hF w760597 hzb
    obtain ⟨h', w428092⟩ := w038762 (τ : ℂ →+* ℂ) h hna
    rw [hPa, hPb, w428092, Point.neg_some]
    rcases Y_eq_of_X_eq h'.1 hnb.1 (hX v) with hy | hy
    · left
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
    · right
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
  obtain ⟨U, hU, hMU⟩ := w253973 p {1, -1} (w496457 e₁ e₂
      (w565881 (τ : ℂ →+* ℂ) h)) (f.S s a) (by omega) (Finset.card_le_two.trans (by norm_num))
    fun v => (w527694 v).elim (fun e => ⟨1, by simp, by simpa using e⟩)
      (fun e => ⟨-1, by simp, by simpa [neg_mulVec] using e⟩)
  have hε : ∀ ε : ZMod p, U = ε • 1 → ∀ v,
      w565881 (τ : ℂ →+* ℂ) h (w778996 w989068 Λ₁ (c₁ * w030968 p v (f.τ a))) =
        w778996 w103826 Λ₂ (c₂ * w030968 p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    intro ε hεU v
    rw [← w265461, ← w690639, ← w374017 he₂, hMU, hεU, smul_mul_assoc, one_mul]
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, Or.inl rfl, hε 1 (by rw [hU, one_smul])⟩
  · exact ⟨-1, Or.inr rfl, hε (-1) (by rw [Finset.mem_singleton.1 hU, neg_one_smul])⟩

end w387988.v622112
