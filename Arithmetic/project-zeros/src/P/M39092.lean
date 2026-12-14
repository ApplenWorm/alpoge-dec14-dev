import Mathlib
import P.M98769
import P.M74996
import P.M49573
import P.M18300
import P.M68975

namespace v648205

namespace w507089

namespace w413431

variable {A : Type*} [AddCommGroup A]

private lemma w198996 (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite

theorem w237291 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (w417213 : AddMonoid.End H) (w242735 : ∀ h : H, (w417213 h : A) = σ h) :
    (w878995 w417213 n ↔ w878995 σ n) ∧ w020314 w417213 n = w020314 σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (w417213 ⟨x, hx⟩).2
    rw [w242735] at this
    exact this
  let w508076 : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have w332354 : ∀ a : A, w508076 (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have w732862 : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ w508076 :=
    fun a => (w332354 a).symm
  have w300790 : Function.Semiconj (Subtype.val : H → A) w417213 σ := fun h => w242735 h
  have hQ : w508076 ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(w508076 ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (w732862.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have w691000 : w417213 ^ n = 1 := by
    ext h
    show ((⇑(w417213 ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (w300790.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have w886878 : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (w417213 a) = σ (H.subtype a) := fun a => w242735 a
  have w496416 : ∀ b : A, QuotientAddGroup.mk' H (σ b) = w508076 (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨w049830, hQq⟩ := w513753 w508076 n hQ
  obtain ⟨w307765, w146387⟩ := w049830
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    w225474 w417213 σ w508076 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj w886878 hfσ w496416 w691000 hσ hQ
  have ex := w443331 w417213 σ w508076 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj w886878 hfσ w496416
    w691000 hσ hQ
  have i0 : Finite (v019152 w417213 n) ↔ Finite (v019152 σ n) := by
    constructor
    · intro h
      exact w903576 f₀ f₁ e₀
    · intro h
      exact w903576 f₅ f₀ e₅
  have w674330 : Finite (w881043 w417213 n) ↔ Finite (w881043 σ n) := by
    constructor
    · intro h
      exact w903576 f₃ f₄ e₃
    · intro h
      exact w903576 f₂ f₃ e₂
  have iff : w878995 w417213 n ↔ w878995 σ n := by
    unfold w878995
    rw [i0, w674330]
  refine ⟨iff, ?_⟩
  by_cases hfin : w878995 w417213 n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨w307765, w146387⟩
    rw [heq, hQq, mul_one]
  · have w539228 : ¬ w878995 σ n := fun h => hfin (iff.mpr h)
    unfold w878995 at hfin w539228
    unfold w020314
    by_cases h0 : Finite (v019152 w417213 n)
    · have h1 : ¬ Finite (w881043 w417213 n) := fun h => hfin ⟨h0, h⟩
      have w860464 : ¬ Finite (w881043 σ n) := fun h => h1 (w674330.mpr h)
      rw [(w198996 _).mpr h1, (w198996 _).mpr w860464]
      simp
    · have w918091 : ¬ Finite (v019152 σ n) := fun h => h0 (i0.mpr h)
      rw [(w198996 _).mpr h0, (w198996 _).mpr w918091]
      simp

end w413431

end w507089

end v648205
