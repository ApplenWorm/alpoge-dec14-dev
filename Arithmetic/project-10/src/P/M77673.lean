module
public import P.M48907

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w772755

namespace w772755

theorem w908186 {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

theorem w671312 {K L : Type} [Field K] [CharZero K] [Field L] (ι : K →+* L) (wronskian : v452639)
    {r : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (hx : w585074 v x) (y : τ → L) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), ∑ b, y b * ι (v333374 (v ∘ a) (x b)) ≠ 0 := by
  obtain ⟨m, a, w557112⟩ := wronskian K r τ v x hx
  set M : Matrix τ τ K := Matrix.of fun b l => v333374 (v ∘ a b) (x l) with w357003
  have hM : (ι.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero ι).mpr w557112
  have w713276 : Matrix.mulVec (ι.mapMatrix M) y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp w713276
  refine ⟨m b, a b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, w357003, Matrix.of_apply,
    Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end w772755

theorem w205767 : w727071 := by
  intro commuting span wronskian independent small order 𝒮 X Φ r v lam w605702 hΦ w573381 w968821
  by_contra hno
  obtain ⟨v', w559697, w477261, hcomm⟩ := commuting 𝒮 X r v w573381
  have w158404 : ∀ Φ', X.w302273 Φ' → Φ ⊆ Φ' → X.w794445 Φ' v' (-lam) :=
    fun Φ' h₁ h₂ => span 𝒮 X Φ' r v v' (-lam) w573381.1 w477261 (w968821 Φ' h₁ h₂)
  have w670016 : ¬ X.w465757 v' := by
    rintro ⟨b, t, hb, ht, w225853⟩
    refine hno ⟨b, t, hb, ht, fun a k => ?_⟩
    refine w772755.w908186 (s := Set.range v') ?_ ?_
    · rintro d ⟨c, rfl⟩
      exact w225853 c k
    · rw [w477261]
      exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨t, w846707, hind⟩ := independent 𝒮 X r v' w559697 w670016
  obtain ⟨H, hH⟩ := order 𝒮 X (r + 1) t w846707
  obtain ⟨k, y, hy0, w968906, w307406⟩ := small 𝒮 X r v' t (⌈H / lam⌉₊ + 1) w559697 hcomm
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hy0 (funext fun b => (b 0).elim0))
  classical
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.ι (v333374 (v' ∘ a) (v440608 t b)) ≠ 0 :=
    w772755.w671312 X.ι wronskian v' (v440608 t) (hind k) y hy0
  have hm : (Nat.find hex : ℝ) * lam ≤ k * H := hH Φ r k (Nat.find hex) v' lam y hΦ w559697 w158404 w968906
    (fun j hj a => by
      by_contra h
      exact Nat.find_min hex hj ⟨a, h⟩)
    (Nat.find_spec hex)
  have w093010 : (⌈H / lam⌉₊ + 1) * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (w307406 _ (not_le.mp h) a)
  have w222246 : ((⌈H / lam⌉₊ : ℝ) + 1) * k ≤ Nat.find hex := by exact_mod_cast w093010
  have hA : H < ((⌈H / lam⌉₊ : ℝ) + 1) * lam := by
    have h := Nat.le_ceil (H / lam)
    rw [div_le_iff₀ w605702] at h
    nlinarith
  have w942730 : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right w222246 w605702.le, mul_lt_mul_of_pos_left hA w942730]

end w439130.V.w564828.w772755
