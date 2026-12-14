import P.M78879
import P.M99490
import P.M19843

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field.w084354
open w541206 w541206.v476208
open w738162 (w060579)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem w176079 {l : ℕ → ℕ} {g n D e : ℕ} {c : ℤ} (hn : 0 < n) (hc : ∀ m : ℕ, |(l m : ℤ) - m * n| ≤ c)
    (h₁ : ∀ m, m * e + 3 * g ≤ m * D → l m + g + m * e = m * D + 1) (h₂ : D ≤ e → ∀ m, l m ≤ 2 * g + 1) :
    ∀ᶠ m in atTop, l m + g = m * n + 1 := by
  have := Int.self_le_toNat c
  have hD : e < D := lt_of_not_ge fun h => by
    have := (abs_le.1 (hc (c.toNat + 2 * g + 2))).1
    have := h₂ h (c.toNat + 2 * g + 2)
    push_cast at *
    nlinarith
  have H : ∀ m, 3 * g ≤ m → l m + g + m * e = m * D + 1 := fun m hm => h₁ m (by nlinarith)
  obtain rfl : D = e + n := by
    have := abs_le.1 (hc (c.toNat + 3 * g + 2))
    have := H (c.toNat + 3 * g + 2) (by omega)
    zify at *
    refine le_antisymm (le_of_not_gt fun _ => ?_) (le_of_not_gt fun _ => ?_) <;> nlinarith
  filter_upwards [eventually_ge_atTop (3 * g)] with m hm
  have := H m hm
  rw [mul_add] at this
  omega

theorem w032778 [PerfectField k] (c : v174840) (s : v494048) (i : w817281) (h : w060579 g A)
    (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a) (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ : K}
    (hφ : Transcendental k φ) [FiniteDimensional k⟮φ⟯ K] :
    ∀ᶠ m in atTop, finrank k (w146028 k φ m) + g = m * finrank k⟮φ⟯ K + 1 := by
  have := v011826 c h hn
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  obtain ⟨a, b, w277002, hab⟩ := hK φ
  have w425015 : φ ≠ 0 := fun e => hφ (e ▸ isAlgebraic_zero)
  have w747348 : ι b ≠ 0 := (map_ne_zero_iff ι inj).2 w277002
  have a0 : a ≠ 0 := by rintro rfl; simp [w425015, w747348] at hab
  obtain ⟨D, hD⟩ : ∃ D : ℕ, min a.1.order b.1.order = -D :=
    ⟨(-min a.1.order b.1.order).toNat, by have := h.1 _ a.2; omega⟩
  have w648101 : (Ideal.span {a, b} : Ideal A) ≠ ⊥ := by simp [a0]
  let W (m d : ℕ) : Submodule k A := (Ideal.span {a, b} ^ m : Ideal A).restrictScalars k ⊓ v538031 A d
  have hW (m d : ℕ) := i k g d A _ (W m d) h (pow_ne_zero m w648101) fun _ => Iff.rfl
  simp only [w929777 (fun _ => w312253 c h) w648101] at hW
  have hL (m : ℕ) : finrank k (w146028 k φ m) = finrank k (W m (m * D)) := by
    have w221899 := pow_ne_zero m w747348
    have ho : -((m * D : ℕ) : ℤ) = m * min a.1.order b.1.order := by simp [hD]
    rw [(Submodule.equivMapOfInjective (LinearMap.mulRight k (ι b ^ m)) (mul_left_injective₀ w221899) _).finrank_eq,
      (Submodule.equivMapOfInjective ι.toLinearMap inj _).finrank_eq]
    refine congrArg (fun U : Submodule k K => finrank k U) (le_antisymm ?_ ?_)
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨z, hz, hz', e⟩ := w435552 h hι hK a0 w277002 hab hf
      exact ⟨z, ⟨hz, ho.trans_le hz'⟩, e⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      have e := div_mul_cancel₀ (ι z) w221899
      exact ⟨_, w223936 c h hι hK a0 w277002 hab hz (ho.symm.trans_le hz') e.symm, e⟩
  obtain ⟨r, hr⟩ := s k K φ hφ inferInstance
  refine w176079 finrank_pos hr (fun m hm => hL m ▸ hW m _ hm) fun hD m => ?_
  have := hW m _ le_rfl
  have := (w505229 c h (m * finrank k (A ⧸ Ideal.span {a, b}) + 3 * g)).1
  have : finrank k (W m (m * D)) ≤ finrank k (W m (m * finrank k (A ⧸ Ideal.span {a, b}) + 3 * g)) :=
    Submodule.finrank_mono (inf_le_inf_left _ fun f hf =>
      le_trans (by have := Nat.mul_le_mul_left m hD; omega) (w885111.1 hf))
  rw [hL]
  omega

end w439130.w705092.Field.w084354
