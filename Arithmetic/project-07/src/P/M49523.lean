module
public import P.M14613
public import P.M61247
public import P.M58944
public import P.M50243
public import P.M15992

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} (τ : ℂ ≃+* ℂ) {L₁ L₂ : PeriodPair}

private lemma w471538 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma w628625 {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₂ = Q.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, w471538 h]

private lemma w736418 {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₃ = Q.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, w471538 h]

private lemma w600233 {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) (hf : W.map f = W) : f L.g₂ = L.g₂ := by
  have h := congrArg WeierstrassCurve.c₄ hf
  rw [WeierstrassCurve.map_c₄] at h
  rw [hL.1, map_div₀, h, map_ofNat]

private lemma w010091 {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) (hf : W.map f = W) : f L.g₃ = L.g₃ := by
  have h := congrArg WeierstrassCurve.c₆ hf
  rw [WeierstrassCurve.map_c₆] at h
  rw [hL.2, map_div₀, h, map_ofNat]

private lemma w112024 {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : w464293 L L' s) (hs'' : w464293 L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂) :
    L''.g₂ = f L'.g₂ := by
  rw [w110336 hs'', w110336 hs, map_add, map_sum, hg₂,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [he t, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, hg₂]

private lemma w888210 {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : w464293 L L' s) (hs'' : w464293 L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂)
    (hg₃ : f L.g₃ = L.g₃) : L''.g₃ = f L'.g₃ := by
  rw [w143140 hs'', w143140 hs, map_add, map_sum, hg₃,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [he t, map_sub, map_mul, map_pow, map_ofNat, hg₂, hg₃]

private lemma w493709 {f : ℂ →+* ℂ} {W W' : WeierstrassCurve ℂ}
    (h : W.map f = W') {L L₁ : PeriodPair} {t u : ℂ}
    (hu : w778996 (W.map f) L₁ u = w535413 f (w778996 W L t)) :
    w778996 W' L₁ u = w565881 f h (w778996 W L t) := by
  subst h
  exact hu

theorem w356533 (hF : w513139) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : w266749 W₁ L₁)
    (hL₂ : w266749 W₂ L₂) {L' : PeriodPair} {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : w464293 L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ L₂.lattice) ∧
      w464293 L₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        w778996 W₁ L₁ (e t) = w565881 (τ : ℂ →+* ℂ) hτ₁ (w778996 W₁ L₁ t) := by
  have w824907 : w266749 (W₁.map (τ : ℂ →+* ℂ)) L₁ := by rw [hτ₁]; exact hL₁
  obtain ⟨L'', s'', hs'', e, he⟩ := w792205 hF (τ : ℂ →+* ℂ) hL₁ w824907 hs
  have hg₂ := w600233 hL₁ hτ₁
  have hg₃ := w010091 hL₁ hτ₁
  have h₂ := w112024 hs hs'' e (fun t ↦ (he t).1) hg₂
  have h₃ := w888210 hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, w706792, w526101, w946765, -⟩ := w577245 L₂ hβ
  have w119982 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', w706792]
  have w607208 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, w074652, w358239, w377765, -⟩ := w577245 L₂ w607208
  have w931981 : L''.lattice = L₃.lattice := by
    refine w006740 ?_ ?_
    · rw [h₂, w628625 w119982, w526101, map_mul, map_pow,
        w600233 hL₂ hτ₂, w358239]
      rfl
    · rw [h₃, w736418 w119982, w946765, map_mul, map_pow,
        w010091 hL₂ hτ₂, w377765]
      rfl
  refine ⟨L'', s'', fun z ↦ by rw [w931981, w074652], hs'', e, fun t ↦ ?_⟩
  exact w493709 hτ₁ (he t).2

theorem w897825 (hF : w513139) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : w266749 W₁ L₁)
    (hL₂ : w266749 W₂ L₂) {β : ℂ} (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    ∀ ω ∈ L₁.lattice, τ β * ω ∈ L₂.lattice := by
  rcases eq_or_ne β 0 with rfl | w814361
  · intro ω _
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hL', -⟩ := w577245 L₂ w814361
  obtain ⟨s, hs⟩ := w444162 (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', w382636, hs'', -⟩ := w356533 τ hF hτ₁ hτ₂ hL₁ hL₂ w814361 hL' hs
  exact fun ω hω ↦ (w382636 ω).mp (hs''.1 hω)

end w387988
