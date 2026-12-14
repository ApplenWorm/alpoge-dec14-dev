module
public import P.M83014

public section

namespace w387988

open WeierstrassCurve
open scoped DirectSum

private theorem w846664 (A B : ℤ) : 0 < w444119 A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem w894343 (hQ : w101506) {A B : ℤ} (hd : w160820 A B ≠ 0) :
    w633609 (0 : w131508 A B) = 0 := by
  have h := hQ A B hd 0 2
  rw [smul_zero] at h
  norm_num at h
  linarith

private theorem w585931 (hQ : w101506) {A B : ℤ}
    (hd : w160820 A B ≠ 0) {P : w131508 A B} (hP : IsOfFinAddOrder P) :
    w633609 P = 0 := by
  have hk := hP.addOrderOf_pos
  have h := hQ A B hd P (addOrderOf P)
  rw [natCast_zsmul, addOrderOf_nsmul_eq_zero, w894343 hQ hd] at h
  have w713276 : ((addOrderOf P : ℤ) : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  exact (mul_eq_zero.mp h.symm).resolve_left w713276

private theorem w880944 (hQ : w101506) {c : ℝ} (hc : 0 < c)
    (hL : ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
      ∀ P : w131508 A B, ¬ IsOfFinAddOrder P → c * w444119 A B ≤ w633609 P)
    {A B : ℤ} (hd : w160820 A B ≠ 0) (hr : w102580 A B) (P : w131508 A B) :
    0 ≤ w633609 P := by
  by_cases hP : IsOfFinAddOrder P
  · exact (w585931 hQ hd hP).ge
  · exact (mul_pos hc (w846664 A B)).le.trans (hL A B hd hr P hP)

private theorem w494245 {y : ℚ} {k : ℤ} (h : y ^ 2 = k) :
    ∃ m : ℤ, y = m := by
  refine ⟨y.num, ?_⟩
  have hden := congrArg Rat.den h
  rw [Rat.den_pow, Rat.den_intCast] at hden
  have h1 : y.den = 1 := by simpa using hden
  exact ((Rat.den_eq_one_iff y).mp h1).symm

private theorem w635766 {A B : ℤ} {x y : ℚ}
    (h : (w923474 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [w923474] using h1

private theorem w115856 {t : ℝ} {k : ℕ} (hk : k ≠ 0) : t ≤ max (t ^ k) 2 := by
  rcases le_or_gt t 2 with h | h
  · exact h.trans (le_max_right _ _)
  · exact (le_self_pow₀ (by linarith) hk).trans (le_max_left _ _)

private theorem w571956 (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ w444119 A B := by
  unfold w444119
  apply Real.log_le_log (by positivity)
  refine max_le (max_le ?_ ?_) (le_max_right _ _)
  · exact (w115856 (t := |(A : ℝ)|) three_ne_zero).trans
      (max_le_max (le_max_left _ _) le_rfl)
  · have h := w115856 (t := |(B : ℝ)|) two_ne_zero
    rw [sq_abs] at h
    exact h.trans (max_le_max (le_max_right _ _) le_rfl)

private theorem w315253 (hH : w446045) :
    ∃ K : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B,
      w896388 P → P.naiveHeight ≤ K * w444119 A B := by
  obtain ⟨c, hc⟩ := hH
  refine ⟨max c 0, fun A B hd P hP => ?_⟩
  cases P with
  | zero => exact (hP : False).elim
  | some x y h =>
    obtain ⟨n, rfl⟩ := hP
    have heq := w635766 h
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, y = k :=
      w494245 (k := n ^ 3 + A * n + B) (by rw [heq]; push_cast; ring)
    have hk : k ^ 2 = n ^ 3 + A * n + B := by exact_mod_cast heq
    have hb := hc A B n k hd hk (max |(A : ℝ)| |(B : ℝ)|) (le_max_left _ _) (le_max_right _ _)
    have w262360 : 0 ≤ Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) :=
      Real.log_nonneg (le_trans one_le_two (le_max_right _ _))
    have w065034 := w571956 A B
    have w678605 : (Affine.Point.some (n : ℚ) (k : ℚ) h).naiveHeight =
        Real.log (max |(n : ℝ)| 1) := by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some,
        Rat.logHeight₁_eq_log_max]
      simp [Nat.cast_natAbs]
    rw [w678605]
    calc Real.log (max |(n : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hb
      _ ≤ max c 0 * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) w262360
      _ ≤ max c 0 * w444119 A B := mul_le_mul_of_nonneg_left w065034 (le_max_right _ _)

private theorem w619033 {M : Type*} [AddCommGroup M] {τ : ℕ}
    (hτ : ∀ s : Finset M, (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ τ)
    (G : AddSubgroup M) (hG : G.FG) {m : ℕ} (hm : m ≠ 0) (s : Finset M)
    (hsG : ∀ P ∈ s, P ∈ G)
    (hs : ∀ P ∈ s, ∀ Q ∈ s, ∀ R ∈ G, P - Q = m • R → IsOfFinAddOrder (P - Q)) :
    s.card ≤ m ^ Module.finrank ℤ G * τ ^ 2 := by
  classical
  have : AddGroup.FG G := (AddGroup.fg_iff_addSubgroup_fg G).mpr hG
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (⨁ i : ι, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let : Fintype (⨁ i : ι, ZMod (p i ^ e i)) := Fintype.ofFinite _
  have : NeZero m := ⟨hm⟩
  have hn : n ≤ Module.finrank ℤ G := by
    have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
    let g : (Fin n →₀ ℤ) →+ G := f.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
    have hg : Function.Injective g.toIntLinearMap := fun a b hab =>
      (Prod.mk.inj (f.symm.injective hab)).1
    have := LinearMap.finrank_le_finrank_of_injective hg
    simpa [Module.finrank_finsupp_self] using this
  have hT : Fintype.card (⨁ i : ι, ZMod (p i ^ e i)) ≤ τ := by
    let g : (⨁ i : ι, ZMod (p i ^ e i)) →+ M :=
      G.subtype.comp (f.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
    have hg : Function.Injective g := fun a b hab =>
      (Prod.mk.inj (f.symm.injective (Subtype.ext hab))).2
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hg]
    refine hτ _ fun P hP => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hP
    exact g.isOfFinAddOrder (isOfFinAddOrder_of_finite t)
  let key : M → (Fin n → ZMod m) × (⨁ i : ι, ZMod (p i ^ e i)) := fun P =>
    if h : P ∈ G then (fun i => (((f ⟨P, h⟩).1 i : ℤ) : ZMod m), (f ⟨P, h⟩).2) else 0
  have w036682 : ∀ P ∈ s, ∀ Q ∈ s, key P = key Q → IsOfFinAddOrder (P - Q) := by
    intro P hP Q hQ hPQ
    have hPG := hsG P hP
    have w180066 := hsG Q hQ
    simp only [key, hPG, w180066, ↓reduceDIte, Prod.mk.injEq] at hPQ
    obtain ⟨h1, h2⟩ := hPQ
    set x := f ⟨P, hPG⟩ - f ⟨Q, w180066⟩ with hx
    have hdvd : ∀ i, (m : ℤ) ∣ x.1 i := fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hx, Prod.fst_sub, Finsupp.sub_apply,
        Int.cast_sub, congrFun h1 i, sub_self]
    let v : Fin n →₀ ℤ := x.1.mapRange (fun z => z / (m : ℤ)) (by simp)
    have hxv : x = m • ((v, 0) : (Fin n →₀ ℤ) × (⨁ i : ι, ZMod (p i ^ e i))) := by
      refine Prod.ext ?_ ?_
      · ext i
        simp [v, Int.mul_ediv_cancel' (hdvd i)]
      · simp [hx, h2]
    refine hs P hP Q hQ (f.symm (v, 0)) (f.symm (v, 0)).2 ?_
    have h3 : (⟨P, hPG⟩ : G) - ⟨Q, w180066⟩ = m • f.symm (v, 0) := by
      apply f.injective
      rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply, ← hx, hxv]
    exact congrArg Subtype.val h3
  have w423081 : ∀ a ∈ s.image key, (s.filter fun P => key P = a).card ≤ τ := by
    intro a ha
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp ha
    rw [← Finset.card_image_of_injective _ (sub_left_injective (b := P₀))]
    refine hτ _ fun D hD => ?_
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hPs, w248363⟩ := Finset.mem_filter.mp hP
    exact w036682 P hPs P₀ hP₀ w248363
  have hcard := Finset.card_le_mul_card_image s τ w423081
  have w102701 : (s.image key).card ≤ m ^ n * τ := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hT
  calc s.card ≤ τ * (m ^ n * τ) := hcard.trans (Nat.mul_le_mul_left _ w102701)
    _ ≤ τ * (m ^ Module.finrank ℤ G * τ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) hn))
    _ = m ^ Module.finrank ℤ G * τ ^ 2 := by ring

theorem w890111 : w423764 := by
  intro hHL w634877 w691566 w361493 hQ w961347
  obtain ⟨K, hK⟩ := w315253 hHL
  obtain ⟨c, hc, hL⟩ := w634877
  obtain ⟨C, hC⟩ := w691566
  obtain ⟨τ, hτ⟩ := w961347
  obtain ⟨m, hm1, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ 4 * (K + |C|) < (m : ℝ) ^ 2 * c := by
    refine ⟨⌈4 * (K + |C|) / c⌉₊ + 1, by omega, ?_⟩
    have h1 : 4 * (K + |C|) / c < ((⌈4 * (K + |C|) / c⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (4 * (K + |C|) / c)]
    have h2 : (1 : ℝ) ≤ ((⌈4 * (K + |C|) / c⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 _
    rw [div_lt_iff₀ hc] at h1
    have h3 := mul_le_mul_of_nonneg_right (le_self_pow₀ h2 two_ne_zero) hc.le
    linarith
  refine ⟨max m (τ ^ 2), fun A B hd hr G hG s hs => ?_⟩
  have w513829 := w846664 A B
  have w974735 : ∀ P ∈ s, w633609 P ≤ (K + |C|) * w444119 A B := by
    intro P hP
    have h1 := (abs_le.mp (hC A B hd P)).2
    have h2 := hK A B hd P (hs P hP).2
    have h3 : C * w444119 A B ≤ |C| * w444119 A B :=
      mul_le_mul_of_nonneg_right (le_abs_self C) w513829.le
    linarith
  have w537724 :
      ∀ P ∈ s, ∀ Q ∈ s, ∀ R ∈ G, P - Q = m • R → IsOfFinAddOrder (P - Q) := by
    intro P hP Q hQs R _ hPQ
    by_contra hnt
    have hR : ¬ IsOfFinAddOrder R := fun h => hnt (hPQ ▸ h.nsmul)
    have w800715 := hL A B hd hr R hR
    have w540136 := hQ A B hd R m
    rw [natCast_zsmul, ← hPQ] at w540136
    push_cast at w540136
    have w484628 := w361493 A B hd P Q
    have hnn := w880944 hQ hc hL hd hr (P + Q)
    have hP' := w974735 P hP
    have hQ' := w974735 Q hQs
    have h4 : (m : ℝ) ^ 2 * (c * w444119 A B) ≤ (m : ℝ) ^ 2 * w633609 R :=
      mul_le_mul_of_nonneg_left w800715 (by positivity)
    have h5 : 4 * (K + |C|) * w444119 A B < (m : ℝ) ^ 2 * c * w444119 A B :=
      mul_lt_mul_of_pos_right hm w513829
    linarith
  calc s.card ≤ m ^ Module.finrank ℤ G * τ ^ 2 :=
        w619033 (hτ A B hd) G hG (by omega) s (fun P hP => (hs P hP).1) w537724
    _ ≤ max m (τ ^ 2) ^ Module.finrank ℤ G * max m (τ ^ 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (le_max_right _ _)
    _ = max m (τ ^ 2) ^ (1 + Module.finrank ℤ G) := by ring

end w387988
