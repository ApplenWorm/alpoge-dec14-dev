import Mathlib
import P.M33870
import P.M68879

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem w207854 (hm : m ≠ ⊥) [Finite (w471688 K M m)] (χ : w471688 K M m →* ℂˣ)
    (hχ : χ ≠ 1) : ¬ (w928857 hm χ).v137734 := by
  intro hP
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hχ
  obtain ⟨I, hI, rfl⟩ := w883925 x
  have h := hP I hI.1 hI.2
  change v396254 χ I = 1 at h
  rw [v396254, dif_pos hI] at h
  apply hx
  rw [MonoidHom.one_apply]
  exact Units.val_eq_one.mp h

open scoped Classical in
theorem w182071 (hm : m ≠ ⊥) [Finite (w471688 K M m)] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (hk : 1 ≤ k) :
    ∑ᶠ χ : w471688 K M m →* ℂˣ, (w928857 hm χ).toFun v.asIdeal ^ k =
      if IsCoprime v.asIdeal m ∧ w139705 K M m (v.asIdeal ^ k) ⊤ then
        (Nat.card (w471688 K M m) : ℂ) else 0 := by
  have := w590937 K M m
  have w462571 : ∀ (χ : w471688 K M m →* ℂˣ) (n : ℕ),
      v396254 χ (v.asIdeal ^ n) = v396254 χ v.asIdeal ^ n := by
    intro χ n
    induction n with
    | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, w418709]
    | succ n ih => rw [pow_succ, w726776, ih, pow_succ]
  by_cases hc : IsCoprime v.asIdeal m
  · have w573381 : v.asIdeal ≠ ⊥ := v.ne_bot
    have w182117 : v.asIdeal ^ k ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot] at w573381 ⊢
      exact pow_ne_zero k w573381
    have h : v.asIdeal ^ k ≠ ⊥ ∧ IsCoprime (v.asIdeal ^ k) m := ⟨w182117, hc.pow_left⟩
    have hs : ∀ χ : w471688 K M m →* ℂˣ,
        (w928857 hm χ).toFun v.asIdeal ^ k = (χ (w840589 h) : ℂ) := by
      intro χ
      change v396254 χ v.asIdeal ^ k = _
      rw [← w462571, v396254, dif_pos h]
    rw [finsum_congr hs, w514873]
    have hiff : w840589 (M := M) h = 1 ↔ w139705 K M m (v.asIdeal ^ k) ⊤ := by
      rw [← w533712 (M := M) (m := m), w827259]
    by_cases hr : w139705 K M m (v.asIdeal ^ k) ⊤
    · rw [if_pos (hiff.mpr hr), if_pos ⟨hc, hr⟩]
    · rw [if_neg (fun e => hr (hiff.mp e)), if_neg (fun e => hr e.2)]
  · have h0 : ∀ χ : w471688 K M m →* ℂˣ, (w928857 hm χ).toFun v.asIdeal ^ k = 0 := by
      intro χ
      change v396254 χ v.asIdeal ^ k = 0
      rw [(w181467 χ _ v.ne_bot).mpr hc, zero_pow (by omega)]
    rw [finsum_congr h0, finsum_zero, if_neg (fun e => hc e.1)]

end v043024

end w507089

end v648205
