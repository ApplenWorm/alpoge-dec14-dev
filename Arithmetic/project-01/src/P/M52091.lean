import Mathlib
import P.M83901
import P.M89722

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I

open scoped MatrixGroups

namespace w556020

theorem w424652 (P : (Fin 3 → ℚ) → Prop) (w081924 : ∀ p q, P p → P q → P (p + q))
    (w239453 : ∀ (t : ℚ) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact w081924 _ _ (w081924 _ _ (w239453 _ _ h0) (w239453 _ _ h1)) (w239453 _ _ h2)

theorem w646787 (p : Fin 3 → ℚ) : w059037 p 0 = 0 := by
  ext j; fin_cases j <;> simp [w059037]

theorem w753268 (p : Fin 3 → ℚ) : w059037 0 p = 0 := by
  ext j; fin_cases j <;> simp [w059037]

theorem w037499 : w059037 ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w233680 : (1 / 2 : ℚ) • w059037 ![1, 0, 0] ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w668534 : (-1 : ℚ) • w059037 ![0, 0, 1] ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w389910 : (-1 / 2 : ℚ) • w059037 ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w870125 (P : (Fin 3 → ℚ) → Prop) (w081924 : ∀ p q, P p → P q → P (p + q))
    (w239453 : ∀ (t : ℚ) p, P p → P (t • p)) (w751357 : ∀ r p, P p → P (w059037 r p)) (p : Fin 3 → ℚ)
    (hp : P p) (w713276 : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply w713276; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : ℚ) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact w239453 _ _ hp
      · have e : ((p 1)⁻¹ : ℚ) • w059037 ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [w059037, h1, h2]
        rw [← e]; exact w239453 _ _ (w751357 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : ℚ) • w059037 ![1, 0, 0] (w059037 ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [w059037]; field_simp
      rw [← e]; exact w239453 _ _ (w751357 _ _ (w751357 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← w389910]; exact w239453 _ _ (w751357 _ _ he0)
  have w441559 : P ![0, 0, 1] := by
    rw [← w668534]; exact w239453 _ _ (w751357 _ _ he1)
  exact w424652 P w081924 w239453 he0 he1 w441559

theorem w581339 : w310180 := by
  intro J w513829 w713276
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  rw [eq_top_iff]
  intro q _
  exact w870125 (· ∈ J) (fun _ _ => J.add_mem) (fun t _ h => J.smul_mem t h) w513829 p hp hp0 q

end w556020

theorem w075344 : w310180 := w556020.w581339

end w099071.I

namespace w099071.I

open scoped MatrixGroups

namespace w556020

theorem w613081 {σ : Type} (b : σ) (Q : MvPolynomial σ ℂ) (h : MvPolynomial.pderiv b Q ≠ 0) :
    (MvPolynomial.pderiv b Q).totalDegree < Q.totalDegree := by
  classical
  have hsup : ∀ m ∈ (MvPolynomial.pderiv b Q).support,
      (m.sum fun _ e => e) + 1 ≤ Q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single b 1 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      rw [h0, zero_mul]
    have := MvPolynomial.le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have h1 : 1 ≤ Q.totalDegree :=
    le_trans (Nat.le_add_left 1 _) (hsup m (MvPolynomial.mem_support_iff.mpr hm))
  have h2 : (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m' hm'
    have := hsup m' hm'
    unfold MvPolynomial.totalDegree at this
    omega
  omega

theorem w045974 {σ : Type} (Q : MvPolynomial σ ℂ)
    (h : ∀ b, MvPolynomial.pderiv b Q = 0) : Q = MvPolynomial.C (Q.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hh
      apply hm
      ext x
      by_contra hx
      exact hh ⟨x, fun h0 => hx (by rw [h0]; rfl)⟩
    have hle : Finsupp.single b 1 ≤ m := by
      intro x
      by_cases hx : x = b
      · subst hx; simp only [Finsupp.single_eq_same]; omega
      · simp [Ne.symm hx]
    have e := MvPolynomial.coeff_pderiv (i := b) Q (m - Finsupp.single b 1)
    rw [h b, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Nat.cast_add_one_ne_zero _)

theorem w263128 {σ : Type} (I : Set (MvPolynomial σ ℂ))
    (hd : ∀ Q ∈ I, ∀ b, MvPolynomial.pderiv b Q ∈ I)
    (hc : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0) : ∀ Q ∈ I, Q = 0 := by
  intro Q
  induction w795580 : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    intro hQ
    have hp : ∀ b, MvPolynomial.pderiv b Q = 0 := by
      intro b
      by_contra w713276
      exact w713276 (ih _ (w795580 ▸ w613081 b Q w713276) _ rfl (hd Q hQ b))
    have e := w045974 Q hp
    have hQ' : MvPolynomial.C (Q.coeff 0) ∈ I := e ▸ hQ
    rw [e, hc _ hQ', map_zero]

theorem w577673 (w233372 : w318190) : w539731 := by
  intro n X hsurj hN
  classical
  obtain ⟨h0, w081924, w239453, w983338⟩ := w233372 n X.α0 X.S0
  have w204339 : ∀ a b : X.S0, a ≠ b → ∀ p, ∃ ξ ∈ w028683 X.α0 X.S0, ξ a = 0 ∧ ξ b = p := by
    intro a b hab
    obtain ⟨w988070, w218222, w289526, w342233⟩ := hN a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have w843215 : w988070 a = 0 := w289526
    have w546168 : w988070 b ≠ 0 := w342233
    refine w870125 (fun q => ∃ ξ ∈ w028683 X.α0 X.S0, ξ a = 0 ∧ ξ b = q) ?_ ?_ ?_ (w988070 b)
      ⟨w988070, w218222, w843215, rfl⟩ w546168
    · rintro p q ⟨ξ, hξ, ha, hb⟩ ⟨w005195, w474137, ha', hb'⟩
      exact ⟨ξ + w005195, w081924 _ hξ _ w474137, by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨ξ, hξ, ha, hb⟩
      exact ⟨t • ξ, w239453 t _ hξ, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨ξ, hξ, ha, hb⟩
      obtain ⟨η, hη, w370142⟩ := hsurj b.1 b.2 r
      have w202246 : η b = r := w370142
      refine ⟨w415667 η ξ, w983338 _ hη _ hξ, ?_, ?_⟩
      · simp only [w415667, ha, w646787]
      · simp only [w415667, hb, w202246]
  have w789401 : ∀ (A : Finset X.S0) (b : X.S0), b ∉ A → ∀ p, ∃ ξ ∈ w028683 X.α0 X.S0,
      ξ b = p ∧ ∀ a ∈ A, ξ a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨ξ, hξ, h⟩ := hsurj b.1 b.2 p
      exact ⟨ξ, hξ, h, by simp⟩
    | @insert a A w772803 ih =>
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have w203463 : b ∉ A := fun h => hb (Finset.mem_insert_of_mem h)
      have key : ∀ r s, ∃ ξ ∈ w028683 X.α0 X.S0, ξ b = w059037 r s ∧ ∀ x ∈ insert a A, ξ x = 0 := by
        intro r s
        obtain ⟨η, hη, w370142, w355243⟩ := ih b w203463 r
        obtain ⟨ζ, hζ, w518035, w543378⟩ := w204339 a b (Ne.symm hba) s
        refine ⟨w415667 η ζ, w983338 _ hη _ hζ, by simp only [w415667, w370142, w543378], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [w415667, w518035, w646787]
        · simp only [w415667, w355243 x hx, w753268]
      refine w424652 (fun q => ∃ ξ ∈ w028683 X.α0 X.S0, ξ b = q ∧ ∀ x ∈ insert a A, ξ x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨ξ, hξ, hb1, hb2⟩ ⟨w005195, w474137, w489760, hb2'⟩
        exact ⟨ξ + w005195, w081924 _ hξ _ w474137, by simp [hb1, w489760],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨ξ, hξ, hb1, hb2⟩
        exact ⟨t • ξ, w239453 t _ hξ, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨ξ, hξ, hb1.trans w037499, hb2⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : ℚ) • ξ, w239453 _ _ hξ, by rw [Pi.smul_apply, hb1, w233680],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : ℚ) • ξ, w239453 _ _ hξ, by rw [Pi.smul_apply, hb1, w668534],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  have w197245 : ∀ b : X.S0, ∃ ξ ∈ w028683 X.α0 X.S0, w107538 ξ = MvPolynomial.pderiv b := by
    intro b
    obtain ⟨ξ, hξ, hb, hz⟩ := w789401 (Finset.univ.erase b) b (by simp) ![1, 0, 0]
    refine ⟨ξ, hξ, ?_⟩
    apply MvPolynomial.derivation_ext
    intro x
    rw [w107538, MvPolynomial.mkDerivation_X]
    by_cases hx : x = b
    · subst hx
      rw [hb, MvPolynomial.pderiv_X_self]
      simp [w669254]
    · rw [hz x (by simp [hx]), MvPolynomial.pderiv_X_of_ne hx]
      simp [w669254]
  have hd : ∀ Q ∈ w235974 X.α0 X.S0, ∀ b, MvPolynomial.pderiv b Q ∈ w235974 X.α0 X.S0 := by
    intro Q hQ b
    obtain ⟨ξ, hξ, he⟩ := w197245 b
    rw [← he]
    exact hξ Q hQ
  have hc : ∀ c : ℂ, MvPolynomial.C c ∈ w235974 X.α0 X.S0 → c = 0 := by
    intro c hc
    have := hc Complex.I (by show (0 : ℝ) < Complex.I.im; simp)
    simpa using this
  intro Q hQ
  exact w263128 _ hd hc Q hQ

theorem w631795 (w233372 : w318190) : w691054 := by
  intro n X hsurj i hi k hk _ w441061
  classical
  obtain ⟨_, w081924, w239453, w983338⟩ := w233372 n X.α0 X.S0
  have hsub : ∀ ξ ∈ w028683 X.α0 X.S0, ∀ w005195 ∈ w028683 X.α0 X.S0, ξ - w005195 ∈ w028683 X.α0 X.S0 := by
    intro ξ hξ w005195 w474137
    have := w081924 ξ hξ _ (w239453 (-1) w005195 w474137)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  choose F hFg hFi using fun p => hsurj i hi p
  have key : ∀ ξ ∈ w028683 X.α0 X.S0, F (ξ ⟨i, hi⟩) ⟨k, hk⟩ = ξ ⟨k, hk⟩ := by
    intro ξ hξ
    have hd := hsub _ (hFg (ξ ⟨i, hi⟩)) ξ hξ
    have := w441061 _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun p => F p ⟨k, hk⟩
      map_add' := fun p q => by
        have := key _ (w081924 _ (hFg p) _ (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (w239453 t _ (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p ⟨k, hk⟩ := fun _ => rfl
  have w917028 : Function.Surjective L := by
    intro q
    obtain ⟨ξ, hξ, w847929⟩ := hsurj k hk q
    exact ⟨ξ ⟨i, hi⟩, by rw [hL, key ξ hξ, w847929]⟩
  have w276723 : Function.Injective L := LinearMap.injective_iff_surjective.mpr w917028
  have hbij : Function.Bijective L := ⟨w276723, w917028⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p r => ?_, fun ξ hξ => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (w983338 _ (hFg p) _ (hFg r))
    simp only [w415667, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key ξ hξ).symm

end w556020

theorem w960260 : w539731 := w556020.w577673 w154305

theorem w136628 : w691054 := w556020.w631795 w154305

end w099071.I
