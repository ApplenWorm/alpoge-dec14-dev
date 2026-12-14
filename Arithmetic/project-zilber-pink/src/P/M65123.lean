module
public import P.M44901
public import P.M90321
public import P.M41975
public import P.M59972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

theorem w742430 (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  haveI : Countable (𝓞 L) := (NumberField.RingOfIntegers.basis L).equivFun.injective.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (𝓞 L)
  exact ⟨⟨fun x => (f x : ℤ), fun a b h => hf (Nat.cast_injective h)⟩⟩

def w041822 (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (w742430 L)

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w962793 (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

def w116540 (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

def w451229 (Y N' : ℕ) : Finset v642603 := w883580.w000129 Y (w.w116540 Y N')

structure w874671 (ω : v052466) (Y : ℕ) (ζ : ℝ) where
  m₀ : ℕ
  H : 𝓞 L
  𝔞 : Ideal (𝓞 L)
  u : Nat.Primes → 𝓞 L
  w373998 : 0 < m₀
  w037656 : (m₀ : ℝ) ≤ w.w809109
  absNorm_eq : Ideal.absNorm 𝔞 = Y
  dvd : ∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x
  emb : ∀ φ : L →+* ℂ, w.w962793 Y ≤ w.w809109 * ‖φ (H : L)‖ ∧ ‖φ (H : L)‖ ≤ w.w809109 * w.w962793 Y
  unit : ∀ P ∈ ω.S, w.w293067 P 1 H ≠ 0
  w342745 : ∀ P ∈ ω.S, NumberField.house (u P : L) ≤ ζ * w.w962793 Y
  w231350 : ∀ P ∈ ω.S, w.w293067 P 1 (H + (m₀ : 𝓞 L) * u P) = 0
  w898751 : ∀ P ∈ ω.S, w.w293067 P 2 (H + (m₀ : 𝓞 L) * u P) ≠ 0

theorem w183439.w226612 {ω : v052466} {Y : ℕ} {ζ : ℝ} (h : w.w183439 ω Y ζ) :
    Nonempty (w.w874671 ω Y ζ) := by
  classical
  obtain ⟨-, -, m₀, H, 𝔞, h0, hm, hN, hdvd, w246726, hP⟩ := h
  refine ⟨⟨m₀, H, 𝔞, fun P => if hP' : P ∈ ω.S then (hP P hP').2.choose else 0, h0, hm, hN, hdvd, w246726,
    fun P hP' => (hP P hP').1, ?_, ?_, ?_⟩⟩
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.2

def w183439.v319415 {ω : v052466} {Y : ℕ} {ζ : ℝ} (h : w.w183439 ω Y ζ) : w.w874671 ω Y ζ :=
  Classical.choice (w183439.w226612 w h)

namespace w874671
variable {w} {ω : v052466} {Y : ℕ} {ζ : ℝ} (T : w.w874671 ω Y ζ)

theorem w605991 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.w116540 Y N') ≃ w778835 w.D (Y * N'), ∀ a a' x x',
      w136914 (w.v072991 β) (ψ (a, x)) - w136914 (w.v072991 β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set b := w.v072991 β
  let f : w778835 w.D (Y * N') → 𝓞 L ⧸ T.𝔞 := fun x => Ideal.Quotient.mk T.𝔞 (w136914 b x)
  have hqa : Ideal.span {(((Y * N' : ℕ)) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    have h := Ideal.absNorm_mem T.𝔞
    rw [T.absNorm_eq] at h
    exact T.𝔞.mul_mem_right _ h
  have w245098 : ∀ s t : 𝓞 L, w909024 b (Y * N') s = w909024 b (Y * N') t →
      Ideal.Quotient.mk T.𝔞 s = Ideal.Quotient.mk T.𝔞 t := by
    intro s t h
    rw [Ideal.Quotient.eq]
    apply hqa
    rw [← w830384 b, ← w011221, map_sub, w011221, w011221, h, sub_self]
  have w081924 : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    rw [← map_add]
    apply w245098
    rw [w575385, w147857, w147857, w147857]
  have hsurj : ∀ c, ∃ x, f x = c := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨w909024 b (Y * N') t, w245098 _ _ (w147857 b _)⟩
  let s : 𝓞 L ⧸ T.𝔞 → w778835 w.D (Y * N') := fun c => (hsurj c).choose
  have hs : ∀ c, f (s c) = c := fun c => (hsurj c).choose_spec
  have hsub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← w081924, sub_add_cancel]
  have h0 : f 0 = 0 := by
    have h := hsub 0 0
    rwa [sub_self, sub_self] at h
  let K := {x : w778835 w.D (Y * N') // f x = 0}
  have hG : ∀ (c : 𝓞 L ⧸ T.𝔞) (k : K), f (s c + k.1) = c := by
    intro c k
    rw [w081924, hs, k.2, add_zero]
  let G : (𝓞 L ⧸ T.𝔞) × K ≃ w778835 w.D (Y * N') :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun x => (f x, ⟨x - s (f x), by rw [hsub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨c, k⟩
        refine Prod.ext (hG c k) (Subtype.ext ?_)
        show s c + k.1 - s (f (s c + k.1)) = k.1
        rw [hG c k, add_sub_cancel_left]
      right_inv := by
        intro x
        show s (f x) + (x - s (f x)) = x
        rw [add_sub_cancel] }
  have w076396 : Nat.card (𝓞 L ⧸ T.𝔞) = Y := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, T.absNorm_eq]
  haveI : Finite (𝓞 L ⧸ T.𝔞) := Nat.finite_of_card_ne_zero (by rw [w076396]; exact NeZero.ne Y)
  haveI : Finite K := Subtype.finite
  haveI : Nonempty K := ⟨⟨0, h0⟩⟩
  have w570746 : Nat.card (w778835 w.D (Y * N')) = (Y * N') ^ Fintype.card w.D := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hK : Nat.card K = w.w116540 Y N' := by
    have h := Nat.card_congr G
    rw [Nat.card_prod, w076396, w570746] at h
    unfold w116540
    rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))]
  haveI : NeZero (w.w116540 Y N') := ⟨by rw [← hK]; exact Nat.card_pos.ne'⟩
  haveI := Fintype.ofFinite (𝓞 L ⧸ T.𝔞)
  haveI := Fintype.ofFinite K
  let w679729 : 𝓞 L ⧸ T.𝔞 ≃ ZMod Y :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, w076396, Nat.card_zmod])
  let w717726 : K ≃ ZMod (w.w116540 Y N') :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hK, Nat.card_zmod])
  refine ⟨(w679729.prodCongr w717726).symm.trans G, ?_⟩
  intro a a' x x'
  rw [← Ideal.Quotient.eq]
  change f (s (w679729.symm a) + (w717726.symm x).1) = f (s (w679729.symm a') + (w717726.symm x').1) ↔ a = a'
  rw [hG, hG, Equiv.apply_eq_iff_eq]

def v034202 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.w116540 Y N') ≃ w778835 w.D (Y * N') :=
  (T.w605991 β N').choose

def w365126 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : w131897 → w778835 w.D (Y * N') :=
  fun o => T.v034202 β N' (v724479 Y 0 o, v724479 (w.w116540 Y N') 1 o)

def w246095 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : w131897 → w778835 w.D (Y * N') :=
  fun o => T.v034202 β N' (v724479 Y 0 o, v724479 (w.w116540 Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : w131897 → 𝓞 L := w.w623945 β (T.w365126 β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : w131897 → 𝓞 L := w.w623945 β (T.w246095 β N')

open Classical in
def w249891 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : w131897 → 𝓞 L := fun o =>
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def v272779 (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

def w174256 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : w131897 → 𝓞 L := fun o =>
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.w249891 β N' o

def v080436 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : w131897 → ℤ := fun o =>
  w041822 L (T.w174256 β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → w131897 → 𝓞 L :=
  ![T.U β N', fun o => T.U' β N' o - T.U β N' o]

end w874671

end w178017

end w883580.Field.v690086
