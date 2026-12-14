module
public import P.M45737

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

private theorem w423700 {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R)
    [p.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime p)] (s' t' : R) (ht' : t' ≠ 0) :
    ∃ s t : R, t ≠ 0 ∧ s * t' = t * s' ∧
      IsRelPrime (algebraMap R (Localization.AtPrime p) s)
        (algebraMap R (Localization.AtPrime p) t) := by
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.injective (S := Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hy : algebraMap R (Localization.AtPrime p) t' ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap R (Localization.AtPrime p))]
    exact hinj.ne ht'
  obtain ⟨t₀, s₀, d, hrel, hdt, hds⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hy
      (algebraMap R (Localization.AtPrime p) s')
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj p.primeCompl s₀
  obtain ⟨⟨c, v⟩, w573381⟩ := IsLocalization.surj p.primeCompl t₀
  dsimp only at hu w573381
  have hw : IsUnit (algebraMap R (Localization.AtPrime p) u *
      algebraMap R (Localization.AtPrime p) v) :=
    (IsLocalization.map_units (Localization.AtPrime p) u).mul
      (IsLocalization.map_units (Localization.AtPrime p) v)
  have hs : algebraMap R (Localization.AtPrime p) (a * v) =
      s₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← hu]
    ring
  have ht : algebraMap R (Localization.AtPrime p) (c * u) =
      t₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← w573381]
    ring
  refine ⟨a * v, c * u, ?_, ?_, ?_⟩
  · intro h0
    apply hy
    rw [← hdt]
    have h1 : t₀ * (algebraMap R (Localization.AtPrime p) u *
        algebraMap R (Localization.AtPrime p) v) = 0 := by
      rw [← ht, h0, map_zero]
    rw [hw.mul_left_eq_zero] at h1
    rw [h1, mul_zero]
  · apply hinj
    simp only [map_mul]
    rw [← hu, ← w573381, ← hdt, ← hds]
    ring
  · rw [hs, ht]
    exact (isRelPrime_mul_unit_right hw).mpr hrel.symm

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F]

private theorem w664276 {hM : 0 < M}
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {b : w935068 g M}
    (hb : w944897 hM ρ b ≠ 0) : ρ (X (w450659 hM)) ≠ 0 := by
  intro h0
  apply hb
  apply Subtype.ext
  show ρ (X b) / ρ (X (w450659 hM)) = 0
  rw [h0, div_zero]

private theorem w751083 {hM : 0 < M}
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {b : w935068 g M}
    (hb : w944897 hM ρ b ≠ 0) : w944897 hM ρ (w450659 hM) = 1 := by
  apply Subtype.ext
  show ρ (X (w450659 hM)) / ρ (X (w450659 hM)) = 1
  exact div_self (w664276 hb)

private theorem w113762 (hM : 0 < M)
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) :
    w508860 hM ρ = IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (w450659 hM))) :=
  rfl

private theorem w648771 {hM : 0 < M}
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {b : w935068 g M}
    (hb : w944897 hM ρ b ≠ 0) (r : w508860 hM ρ) :
    ∃ s t : w837537 hM ρ b, t ≠ 0 ∧ r * t = s := by
  have w965683 := w751083 hb
  obtain ⟨x, hx⟩ := r
  have hK := w113762 hM ρ
  have hx' : x ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (w450659 hM))) := hK ▸ hx
  suffices h : ∀ (y : F) (hy : y ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (w450659 hM)))), ∃ s t : w837537 hM ρ b,
      t ≠ 0 ∧ (⟨y, hK.ge hy⟩ : w508860 hM ρ) * t = s from h x hx'
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨⟨w944897 hM ρ c / w944897 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩,
      ⟨w944897 hM ρ (w450659 hM) / w944897 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨w450659 hM, rfl⟩)⟩, ?_, ?_⟩
    · intro h
      have h' : w944897 hM ρ (w450659 hM) / w944897 hM ρ b = 0 :=
        congrArg Subtype.val h
      rw [w965683, one_div, inv_eq_zero] at h'
      exact hb h'
    · show w944897 hM ρ c *
          (w944897 hM ρ (w450659 hM) / w944897 hM ρ b) =
        w944897 hM ρ c / w944897 hM ρ b
      rw [w965683, mul_one_div]
  | algebraMap a =>
    refine ⟨algebraMap L _ a, 1, one_ne_zero, ?_⟩
    rw [OneMemClass.coe_one, mul_one]
    rfl
  | add x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have hsum : (⟨x + y, hK.ge (add_mem hx hy)⟩ : w508860 hM ρ) =
        ⟨x, hK.ge hx⟩ + ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [hsum, ← e₁, ← e₂]
    ring
  | inv x hx ih =>
    obtain ⟨s, t, ht, e⟩ := ih
    have hinv : (⟨x⁻¹, hK.ge (inv_mem hx)⟩ : w508860 hM ρ) = (⟨x, hK.ge hx⟩)⁻¹ :=
      rfl
    by_cases hX : (⟨x, hK.ge hx⟩ : w508860 hM ρ) = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hinv, hX, inv_zero, zero_mul, ZeroMemClass.coe_zero]
    · refine ⟨t, s, ?_, ?_⟩
      · intro hs
        rw [hs, ZeroMemClass.coe_zero] at e
        rcases mul_eq_zero.mp e with h | h
        · exact hX h
        · exact ht (ZeroMemClass.coe_eq_zero.mp h)
      · rw [hinv, ← e, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * s₂, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have w728137 : (⟨x * y, hK.ge (mul_mem hx hy)⟩ : w508860 hM ρ) =
        ⟨x, hK.ge hx⟩ * ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul]
    rw [w728137, ← e₁, ← e₂]
    ring

theorem w622923 : w264472 := by
  intro h g
  obtain ⟨M₀, w140021, w706140⟩ := h g
  refine ⟨M₀, w140021, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ hφ w688553 w511358 w557215 r hr
  obtain ⟨hfac, hcop⟩ := w706140 M hM hdvd
  have hb : w944897 hM ρ b ≠ 0 := by
    intro h0
    have h1 := w557215 b
    rw [div_self w511358] at h1
    have h2 : (⟨w944897 hM ρ b / w944897 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : w837537 hM ρ b) = 0 :=
      Subtype.ext (show w944897 hM ρ b / w944897 hM ρ b = 0 by
        rw [h0, div_zero])
    rw [h2, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s', t', ht', e'⟩ := w648771 hb r
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have := hfac τ hτ L i y hy F ρ hρ b φ hφ
  obtain ⟨s, t, ht, w596958, hrel⟩ := w423700 (RingHom.ker φ) s' t' ht'
  have w858620 : (t : w508860 hM ρ) ≠ 0 := fun h0 => ht (ZeroMemClass.coe_eq_zero.mp h0)
  have w382521 : (t' : w508860 hM ρ) ≠ 0 :=
    fun h0 => ht' (ZeroMemClass.coe_eq_zero.mp h0)
  have w098450 : r * t = s := by
    apply mul_right_cancel₀ w382521
    have h3 := congrArg (fun a : w837537 hM ρ b => (a : w508860 hM ρ)) w596958
    simp only [MulMemClass.coe_mul] at h3
    rw [h3, ← e']
    ring
  refine ⟨s, t, hcop τ hτ L i y hy F ρ hρ b φ hφ z₀ w688553 w511358 w557215 s t ht hrel ?_, w098450⟩
  obtain ⟨H, U, hU, hz, hH, hae⟩ := hr
  refine ⟨H, U, hU, hz, hH, ?_⟩
  have hst : (s : w508860 hM ρ) / (t : w508860 hM ρ) = r := by
    rw [div_eq_iff w858620, w098450]
  rw [hst]
  exact hae

end w439130.w611278
