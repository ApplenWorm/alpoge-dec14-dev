module
public import P.M27128
public import P.M07334
public import P.M48425
public import P.M63130
public import P.M32419

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w370106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w883494 (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  calc NumberField.house (a + -b) ≤ NumberField.house a + NumberField.house (-b) := NumberField.house_add_le _ _
    _ = NumberField.house a + NumberField.house b := by
        rw [show NumberField.house (-b) = NumberField.house b by simp [NumberField.house]]

theorem w054041 {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ}
    (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
  have := congrArg (ZMod.castHom hd (ZMod m)) h
  simpa [map_add, map_intCast, map_natCast] using this

theorem w039682 (w : w178017 L) (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') :
    NumberField.house ((w.w418732 β j : 𝓞 L) : L) ≤ w.w809109 * Fintype.card w.D * ((H' + 1 : ℕ) : ℝ) := by
  have hx : w.w418732 β j = w136914 (w.v072991 β) (fun c => (((j c : ℕ) + 1 : ℕ) : ZMod (H' + 1))) := by
    unfold w178017.w418732 w136914
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : (j c : ℕ) + 1 < H' + 1 := by have := (j c).isLt; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hx]
  exact w.w155936 β _

end w370106

namespace w178017.w874671
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)

theorem w051222 (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc1 : 100 ≤ w.w809109) (hd : (Fintype.card w.D : ℝ) ≤ w.w809109) (hζ : ζ ≤ S⁻¹ ^ 300) (w837062 : 1 ≤ w.w481891 Y S)
    (j : w.D → Fin (w.w481891 Y S)) :
    NumberField.house ((w.w418732 β j : 𝓞 L) : L) ≤ 3 * w.w809109 ^ 2 * w.w481891 Y S ∧
      NumberField.house ((w.w418732 β j - T.u P : 𝓞 L) : L) ≤ 3 * w.w809109 ^ 2 * w.w481891 Y S := by
  have hr : 0 ≤ w.w962793 Y := by unfold w178017.w962793; positivity
  have hfl : w.w962793 Y * S⁻¹ ^ 200 < (w.w481891 Y S : ℝ) + 1 := by
    unfold w178017.w481891; exact Nat.lt_floor_add_one _
  have w119855 : (1 : ℝ) ≤ w.w481891 Y S := by exact_mod_cast w837062
  have w943294 : 0 ≤ S⁻¹ := inv_nonneg.mpr (by linarith)
  have w024988 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w729437 : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one w943294 w024988 (by norm_num)
  have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.w481891 Y S := by
    calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.w962793 Y := T.w342745 P hP
      _ ≤ S⁻¹ ^ 300 * w.w962793 Y := mul_le_mul_of_nonneg_right hζ hr
      _ ≤ S⁻¹ ^ 200 * w.w962793 Y := mul_le_mul_of_nonneg_right w729437 hr
      _ ≤ (w.w481891 Y S : ℝ) + 1 := by rw [mul_comm]; exact hfl.le
      _ ≤ 2 * w.w481891 Y S := by linarith
  have w513829 := w370106.w039682 w β j
  push_cast at w513829
  have hc0 : 0 ≤ w.w809109 := by linarith
  have hcd : w.w809109 * Fintype.card w.D ≤ w.w809109 * w.w809109 := mul_le_mul_of_nonneg_left hd hc0
  have hJ2 : NumberField.house ((w.w418732 β j : 𝓞 L) : L) ≤ 2 * w.w809109 ^ 2 * w.w481891 Y S := by
    calc NumberField.house ((w.w418732 β j : 𝓞 L) : L) ≤ w.w809109 * Fintype.card w.D * ((w.w481891 Y S : ℝ) + 1) := w513829
      _ ≤ (w.w809109 * w.w809109) * (2 * w.w481891 Y S) :=
          mul_le_mul hcd (by linarith) (by linarith) (by positivity)
      _ = 2 * w.w809109 ^ 2 * w.w481891 Y S := by ring
  have w009678 : 2 ≤ w.w809109 ^ 2 := by nlinarith
  have w702812 : 2 * (w.w481891 Y S : ℝ) ≤ w.w809109 ^ 2 * w.w481891 Y S :=
    mul_le_mul_of_nonneg_right w009678 (by linarith)
  have w937059 : 0 ≤ w.w809109 ^ 2 * (w.w481891 Y S : ℝ) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsub : ((w.w418732 β j - T.u P : 𝓞 L) : L) = ((w.w418732 β j : 𝓞 L) : L) - ((T.u P : 𝓞 L) : L) := by push_cast; rfl
  rw [hsub]
  have := w370106.w883494 ((w.w418732 β j : 𝓞 L) : L) ((T.u P : 𝓞 L) : L)
  linarith

theorem w995412 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (w498202 : Y < (P : ℕ))
    (w768970 : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.w809109 ^ 10 ≤ S)
    (hc1 : 100 ≤ w.w809109) (hd : (Fintype.card w.D : ℝ) ≤ w.w809109) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w.w098394 P n (w692662.w099884 P n N') E (T.V β N'))
    (hτ : w.w617201 S P n Y N' ≤ 1) (w837062 : 1 ≤ w.w481891 Y S) (h3 : 3 * w.w809109 ^ 2 * w.w481891 Y S ≤ w.w962793 Y)
    (w767865 : (2 * w.w809109 ^ 3 * w.w481891 Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.w481891 Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (w254702 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.w116540 Y N')) ≤ S) :
    v893965.v113175 (w.core P).W' n (E 0) (T.w311448 P n (E 1)) (w.w451229 Y N') (T.w440205 β P n (w.w481891 Y S) k)
      (w.w094184 S P n Y N') (w.w190365 Y S) (1 / (w.w481891 Y S : ℝ)) S
      (w.w716396 β (H' := w.w481891 Y S)) (w.w967804 β (H' := w.w481891 Y S)) (T.w900871 β P (H' := w.w481891 Y S))
      (T.v276258 P n) (T.v080436 β N') := by
  have h0 : 0 < w.w481891 Y S := w837062
  have hdP : (P : ℕ) ∣ (P : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have w049608 : (P : ℕ) ^ n ∣ (P : ℕ) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  have w107963 := fun (u : 𝓞 L) (hu : NumberField.house (u : L) ≤ 3 * w.w809109 ^ 2 * w.w481891 Y S) =>
    T.w759001 β hIn hP hn hY hN w498202 w768970 hQ hS hc hζ hE hτ hu
  have w721173 : ∀ u : 𝓞 L, ((T.v276258 P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.v276258 P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.w669466 hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have w255594 : ∀ u : 𝓞 L, ((T.v276258 P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.v276258 P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := w370106.w054041 hdP (w721173 u)
    rwa [ZMod.natCast_self, add_zero] at e
  have w272087 : ∀ u : 𝓞 L, ((T.v276258 P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.v276258 P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := w370106.w054041 w049608 (w721173 u)
    push_cast
    exact e
  have w542442 : ∀ j : w.D → Fin (w.w481891 Y S), Nonempty (w739071 (w.core P).W' n
      (T.v276258 P n (false, w.w418732 β j - T.u P)) (E 0) (T.w311448 P n (E 1)) (w.w451229 Y N')
      (T.v080436 β N' (false, w.w418732 β j - T.u P)) (T.v080436 β N' (true, w.w418732 β j)) (w.w094184 S P n Y N')) := by
    intro j
    have e := w107963 _ (T.w051222 β hP hS hc1 hd hζ w837062 j).2
    rwa [sub_add_cancel] at e
  refine
    { w825256 := ⟨(false, fun _ => ⟨0, h0⟩)⟩
      w688945 := ⟨fun _ => ⟨0, h0⟩⟩
      w118672 := ?_, edge := ?_, w076362 := ?_, law := ?_, atom := ?_, off := ?_, w266978 := ?_, w060783 := ?_ }
  · intro j
    have e := w255594 (w.w418732 β j + T.u P)
    rw [add_sub_cancel_right] at e
    exact e
  · intro j
    exact w107963 _ (T.w051222 β hP hS hc1 hd hζ w837062 j).1
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.v276258 P n (false, w.w418732 β j), T.v080436 β N' (true, w.w418732 β j + T.u P), rfl,
        Or.inl (w107963 _ (T.w051222 β hP hS hc1 hd hζ w837062 j).1)⟩
    | true =>
      exact ⟨T.v276258 P n (false, w.w418732 β j - T.u P), T.v080436 β N' (false, w.w418732 β j - T.u P),
        (w255594 (w.w418732 β j)).symm, Or.inr (w542442 j)⟩
  · intro f C hf
    exact T.w018557 β hIn hP hS hc hζ w837062 f C hf
  · intro c
    exact T.w034677 β hIn hP hn w837062 (by linarith) w767865 c
  · intro θ
    exact (T.w555492 β P n (w.w481891 Y S) k hk).2 θ
  · intro l
    exact (T.w682595 (w.core P).W' β hY hN l).trans w254702
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.v276258 P n (false, w.w418732 β j), T.v080436 β N' (true, w.w418732 β j + T.u P),
        Or.inl ⟨rfl, w107963 _ (T.w051222 β hP hS hc1 hd hζ w837062 j).1⟩⟩
    | true =>
      exact ⟨T.v276258 P n (false, w.w418732 β j - T.u P), T.v080436 β N' (false, w.w418732 β j - T.u P),
        Or.inr ⟨(w272087 (w.w418732 β j)).symm, w542442 j⟩⟩

end w178017.w874671

end w883580.Field.v690086
