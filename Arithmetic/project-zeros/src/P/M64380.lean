import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431
import P.M05516

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma w158333 {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) {ξ : L} (hξ : ξ ^ n = 1) :
    ∃ c : K, algebraMap K L c = ξ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hξ
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

private lemma w232949 {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (σ : Gal(L/K)) {α β : L} (hα : α ≠ 0)
    (hβ : β ≠ 0) (h : α ^ n = β ^ n) : σ α / α = σ β / β := by
  have h1 : (β / α) ^ n = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hβ)]
  obtain ⟨c, hc⟩ := w158333 hn hζ h1
  have hc0 : algebraMap K L c ≠ 0 := by rw [hc]; exact div_ne_zero hβ hα
  have hb : β = α * algebraMap K L c := by rw [hc]; field_simp
  rw [hb, map_mul, AlgEquiv.commutes]
  field_simp

private lemma w729778 {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (σ τ : Gal(L/K)) {α : L} (hα : α ≠ 0)
    {u : K} (hu : α ^ n = algebraMap K L u) :
    σ (τ α) / α = (σ α / α) * (τ α / α) := by
  have h1 : (τ α / α) ^ n = 1 := by
    rw [div_pow, ← map_pow, hu, AlgEquiv.commutes, div_self]
    rw [← hu]; exact pow_ne_zero _ hα
  obtain ⟨c, hc⟩ := w158333 hn hζ h1
  have ht : τ α = α * algebraMap K L c := by rw [hc]; field_simp
  rw [ht, map_mul, AlgEquiv.commutes]
  field_simp

private lemma w162372 {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ)
    (G : Set Kˣ) (hG : ∀ u ∈ G, ∃ α : L, α ^ n = algebraMap K L u) (b : Kˣ)
    (hb : b ∈ Subgroup.closure G) : ∃ α : L, α ^ n = algebraMap K L b := by
  induction hb using Subgroup.closure_induction with
  | mem x hx => exact hG x hx
  | one => exact ⟨1, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a * c, by rw [mul_pow, ha, hc, Units.val_mul, map_mul]⟩
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a⁻¹, by rw [inv_pow, ha, Units.val_inv_eq_inv_val, map_inv₀]⟩

theorem w458938 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {G : Finset Kˣ} (h : w777038 K n L (G : Set Kˣ)) :
    Nat.card (Subgroup.closure (G : Set Kˣ) ⧸
      (w223195 K n).subgroupOf (Subgroup.closure (G : Set Kˣ))) ≤ Module.finrank K L := by
  set B := Subgroup.closure (G : Set Kˣ) with w332491
  have w432456 : ∀ b : B, ∃ α : L, α ^ n = algebraMap K L (b : Kˣ) := fun b =>
    w162372 n (G : Set Kˣ) h.1 b b.2
  let w022064 : B → L := fun b => Classical.choose (w432456 b)
  have w098450 : ∀ b : B, w022064 b ^ n = algebraMap K L (b : Kˣ) := fun b => Classical.choose_spec (w432456 b)
  have w877074 : ∀ b : B, w022064 b ≠ 0 := by
    intro b hb
    have := w098450 b
    rw [hb, zero_pow hn.ne'] at this
    exact (b : Kˣ).ne_zero ((algebraMap K L).injective (by rw [← this, map_zero]))
  let w248082 : B → (Gal(L/K) →* Lˣ) := fun b =>
    { toFun := fun σ => Units.mk0 (σ (w022064 b) / w022064 b)
        (div_ne_zero ((map_ne_zero σ).mpr (w877074 b)) (w877074 b))
      map_one' := by
        ext
        simp [div_self (w877074 b)]
      map_mul' := fun σ τ => by
        ext
        simp only [Units.val_mk0, Units.val_mul, AlgEquiv.mul_apply]
        exact w729778 hn hζ σ τ (w877074 b) (w098450 b) }
  have w120671 : ∀ b σ, ((w248082 b σ : Lˣ) : L) = σ (w022064 b) / w022064 b := fun _ _ => rfl
  let Φ : B →* (Gal(L/K) →* Lˣ) :=
    { toFun := w248082
      map_one' := by
        ext σ
        rw [w120671, w232949 hn hζ σ (w877074 1) one_ne_zero (by rw [w098450 1]; simp)]
        simp
      map_mul' := fun a b => by
        ext σ
        rw [MonoidHom.mul_apply, Units.val_mul, w120671, w120671, w120671,
          w232949 hn hζ σ (w877074 (a * b)) (mul_ne_zero (w877074 a) (w877074 b))
            (by rw [w098450, mul_pow, w098450, w098450]; simp), map_mul]
        field_simp }
  have w441061 : Φ.ker = (w223195 K n).subgroupOf B := by
    ext b
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro hb
      have hfix : ∀ σ : Gal(L/K), σ (w022064 b) = w022064 b := by
        intro σ
        have := congrArg (fun f : Gal(L/K) →* Lˣ => ((f σ : Lˣ) : L)) hb
        simp only [MonoidHom.one_apply, Units.val_one] at this
        exact (div_eq_one_iff_eq (w877074 b)).mp this
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr hfix)
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact w877074 b (by rw [← hx, map_zero])
      refine ⟨Units.mk0 x hx0, ?_⟩
      ext
      apply (algebraMap K L).injective
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hx]
      exact w098450 b
    · rintro ⟨x, hx⟩
      ext σ
      show ((w248082 b σ : Lˣ) : L) = ((1 : Lˣ) : L)
      have hx' : ((b : Kˣ) : K) = (x : K) ^ n := by
        rw [← hx]; simp
      rw [w120671, w232949 hn hζ σ (w877074 b)
        ((map_ne_zero (algebraMap K L)).mpr x.ne_zero) (by rw [w098450, hx', map_pow]),
        AlgEquiv.commutes, div_self ((map_ne_zero (algebraMap K L)).mpr x.ne_zero)]
      simp
  have hab := w338026 hn hζ h
  let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab.1 }
  have : NeZero n := ⟨hn.ne'⟩
  have hE : HasEnoughRootsOfUnity L n :=
    ⟨⟨algebraMap K L ζ, hζ.map_of_injective (algebraMap K L).injective⟩, inferInstance⟩
  have : HasEnoughRootsOfUnity L (Monoid.exponent Gal(L/K)) :=
    HasEnoughRootsOfUnity.of_dvd L (Monoid.exponent_dvd_of_forall_pow_eq_one hab.2)
  have hcard : Nat.card (Gal(L/K) →* Lˣ) = Module.finrank K L := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, IsGalois.card_aut_eq_finrank]
  have : Finite (Gal(L/K) →* Lˣ) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]
    exact Module.finrank_pos.ne'
  rw [← w441061, ← hcard]
  exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective Φ)

end

end v648205.w538264.w107924
