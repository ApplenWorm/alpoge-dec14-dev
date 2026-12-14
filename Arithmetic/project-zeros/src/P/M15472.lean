module

public import P.M48366
public import P.M08298
public import P.M67785
public import P.M01917
public import P.M60352
public import P.M64358
public import P.M26940
public import P.M38826
public import P.M94378

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem w032685 {Γ Δ' : Type} [Fintype Γ] [Fintype Δ'] {act : Γ → Δ' → Γ} {ξ : w889322 w Γ} {y y' : w889322 w Δ'}
    {δ : ℝ} (h : Le act ξ y δ) (hy : ∀ V, y.Y V = y'.Y V) : Le act ξ y' δ :=
  ⟨h.1, fun A V w030833 => by rw [← hy V]; exact h.2 A V w030833⟩

theorem w899654 {Q' : ℕ} [NeZero Q'] (J : w.w514595 sc Q' a) (hX : ∃ X : w131897 → ZMod Q', w369767 X) :
    w081091 sc.n a a ≤ sc.n * Real.log sc.Y := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨P, w572634, _⟩ := v052466.w953472.exists sc.ω (J.names X hX) sc.w061857
  have h7 := sc.ω.w899016 P w572634
  have hlo : sc.lo ≤ (P : ℝ) := (sc.w694196 P w572634).1
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have w722820 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2]⟩
  exact w957713 J.w321324.1 J.le_one w722820 hs

theorem w701757 {Δ : Type} [Fintype Δ] (κ : Δ → ℤ) :
    v527728 fun v : ZMod q × Δ => v.1 + ((κ v.2 : ℤ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × Δ // v.1 + ((κ v.2 : ℤ) : ZMod q) = c} ≃ Δ :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((κ d : ℤ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, w573381⟩ := v
        ext <;> simp [← w573381]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, mul_comm]

theorem w207428 {T : ℝ} (hT : 0 < T) (r : ℝ) : (T ^ r) ^ 2 = T ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  ring_nf

theorem w529829 {X' : Type*} [MetricSpace X'] [w903466 X'] [v767560 X'] {x F : X'} {θ : ℝ≥0}
    (w663229 : θ ≤ 1) (hip : w530770 x F = 0) {N T : ℝ} (hT : 0 < T) (hx : w225675 x ^ 2 ≤ N) (hF : w225675 F ^ 2 ≤ N)
    (hN : 2 * N ≤ T) : w225675 (x ⊞₂ θ • F) ≤ T ^ (1 / 2 : ℝ) := by
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  have w345045 : (θ : ℝ) ≤ 1 := by exact_mod_cast w663229
  have w258792 : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
  have w826614 := mul_le_mul w258792 hF (sq_nonneg _) zero_le_one
  have hs0 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT.le _
  have w344415 : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by rw [w207428 hT]; norm_num
  have hsq : w225675 (x ⊞₂ θ • F) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [w344415, w909958, w889675, w659468, hip, mul_zero, mul_zero, add_zero, mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (w603083 _) hs0 two_ne_zero).1 hsq

theorem w660154 (hT : w841544 sc) :
    2 / sc.T + 2 * v670591 sc 1 + 80 * (v670591 sc 1 * sc.T ^ (1 / 2000 : ℝ)) ≤ v670591 sc 2 ^ 2 := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  have w735590 : 0 < sc.T := lt_of_lt_of_le one_pos w857782
  have he1 : v670591 sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by simp only [v670591]; norm_num
  have w441559 : v670591 sc 2 = sc.T ^ (-(1 / 9) : ℝ) := by simp only [v670591]; norm_num
  have hE : v670591 sc 1 * sc.T ^ (1 / 2000 : ℝ) = sc.T ^ (-(1 / 3) + 1 / 2000 : ℝ) := by
    rw [he1, ← Real.rpow_add w735590]
  have w775035 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w035372 : 1 / sc.T ≤ v670591 sc 1 * sc.T ^ (1 / 2000 : ℝ) := by
    rw [hE, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w358073 : v670591 sc 1 ≤ v670591 sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
    le_mul_of_one_le_right (by rw [he1]; exact Real.rpow_nonneg w735590.le _) w775035
  have w626904 : (84 : ℝ) ≤ sc.T ^ (1991 / 18000 : ℝ) := by
    have hb : (84 : ℝ) ^ 10 ≤ sc.T := by
      have h1 : (84 : ℝ) ^ 10 ≤ 10 ^ 20 := by norm_num
      have h2 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h1.trans (h2.trans w404670)
    have hr := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have w478310 : ((84 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = 84 := by
      rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [w478310] at hr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have hsplit : v670591 sc 2 ^ 2 = sc.T ^ (1991 / 18000 : ℝ) * (v670591 sc 1 * sc.T ^ (1 / 2000 : ℝ)) := by
    rw [hE, ← Real.rpow_add w735590, w441559, w207428 w735590]; norm_num
  have hEpos : 0 ≤ v670591 sc 1 * sc.T ^ (1 / 2000 : ℝ) := by rw [hE]; exact Real.rpow_nonneg w735590.le _
  rw [hsplit]
  have w791868 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [w791868, w035372, w358073, mul_le_mul_of_nonneg_right w626904 hEpos]

theorem w293269 {θ : ℝ≥0} (w328182 : ∀ m μ, a m μ ≤ θ) (w663229 : θ ≤ 1) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc) (_J : w.w514595 sc Q a)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (w210099 : w.w514595 sc Q₂ a) {ζ : w551197 w sc q a} (hζ : w464626 ζ)
    {Δ : Type} [Fintype Δ] {β : w131897 → Δ} (hβ : Loc β) (w535124 : w369767 β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) {X : w131897 → ZMod q} (hX : w369767 X)
    (w267397 : Indep X β) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (ζ.Y (v156606 X (κ ∘ β)) ⊞₂ θ • w851296 w.A.tow058570 β) (ζ.Y X ⊞₂ θ • w851296 w.A.tow058570 β) ≤
      v670591 sc 2 := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  have w735590 : 0 < sc.T := lt_of_lt_of_le one_pos w857782
  have w957931 : 1 ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have w071167 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right w190203 w957931) hQ
  have w843604 : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q := fun d => (hκ d).trans w071167
  have w273139 := Indep.w381272 hX w267397 fun d => Equiv.addRight ((κ d : ℤ) : ZMod q)
  have w244651 : w369767 (v156606 X (κ ∘ β)) := w273139.1
  have w859729 : Indep (v156606 X (κ ∘ β)) β := w273139.2
  set F := w851296 w.A.tow058570 β with w517647
  set u := ζ.Y X with w657862
  set u' := ζ.Y (v156606 X (κ ∘ β)) with w930210
  let y : w889322 w (ZMod q × Δ) :=
    add (v663963 Prod.fst w668252 ζ.tow889322) (w062687 θ Prod.snd (v665726 : w889322 w (ZMod q × Δ)))
  have w315501 : ∀ V : w131897 → ZMod q × Δ,
      y.Y V = ζ.Y (fun o => (V o).1) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).2) := by
    intro V
    show ζ.Y (fun o => (V o).1) ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).2)) = _
    rw [w661912 (0 : w.A.M.F), w360789]
  have L1 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => w549808 Q q b v.1) _J.tow223076.tow889322 y (v670591 sc 1) :=
    v455543 (w854150 (w719659 (fun m μ => le_refl (a m μ)) _J _J hQ₂ w435889 w210099 hζ hQ w869645 hT)
      (w668252 (Γ := ZMod q) (Φ := Δ))) _
  have w014813 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.tow223076.tow889322
      (w062687 θ Prod.snd (v665726 : w889322 w (ZMod q × Δ))) (v670591 sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V w030833 => ?_⟩
    obtain ⟨hA, hV, w313064⟩ := (w250976 (E := A) (E' := V)).1 w030833
    obtain ⟨hV1, hV2, -⟩ := (w250976 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have w245504 : Indep A (fun o => (V o).2) := w313064.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have w775326 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [w369767.H hV2]; rw [w369767.H w535124] at hH; exact hH
    have h := w540824.w116403 hT w869645 _J w328182 hA hV2.1 w245504 w775326 κ w843604
    show dist (_J.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).2)))
      (_J.Y (fun o => A o + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂
        ((0 : w.A.M.F) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).2))) ≤ v670591 sc 1
    rw [w661912 (0 : w.A.M.F), w360789, dist_comm]
    exact h
  have L2 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.tow223076.tow889322 y
      (v670591 sc 1) :=
    w032685 (v455543 w014813 (v663963 Prod.fst w668252 ζ.tow889322))
      (fun V => w661912 _ _)
  have w859874 := w172352 L1 L2
  let χ : ZMod q × Δ → ZMod q := fun v => v.1 + ((κ v.2 : ℤ) : ZMod q)
  have L : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + (((χ v).val : ℕ) : ZMod Q)) _J.tow223076.tow889322 y
      (4 * v670591 sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V w030833 => ?_⟩
    obtain ⟨hA, hV, w313064⟩ := (w250976 (E := A) (E' := V)).1 w030833
    obtain ⟨hV1, hV2, w245356⟩ := (w250976 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h1 := w859874.2 A V w030833
    have h2 := w540824.w693119 hT w869645 hQ _J hA hV1 hV2.1 w313064 w245356 κ hκ
    calc dist (_J.Y A ⊞₂ y.Y V) (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V)
        ≤ dist (_J.Y A ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V) +
          dist (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V) := dist_triangle _ _ _
      _ ≤ (v670591 sc 1 + v670591 sc 1) + (2 * v670591 sc 1 + 0) := by
          refine add_le_add h1 (le_trans (w933315 _ _ _ _) ?_)
          rw [dist_self]
          exact add_le_add h2 le_rfl
      _ = 4 * v670591 sc 1 := by ring
  have hG : w081091 sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (w899654 _J ⟨_, (w080701.w264918 (ZMod Q) hX.1).choose_spec.1⟩).trans hT.2.1
  set w219439 : ℝ := sc.T ^ (1 / 2000 : ℝ) with w790263
  have w775035 : 1 ≤ w219439 := Real.one_le_rpow w857782 (by norm_num)
  have w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w225140 : w219439 ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [w790263, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]; norm_num
  have hga : w081091 sc.n a a ≤ w219439 ^ 2 := w225140 ▸ hG
  have w406998 : w369767 (v908891 X β) := w250976.2 ⟨hX, w535124, w267397⟩
  have w286368 : ∀ V : w131897 → ZMod q × Δ, w369767 V → w225675 (y.Y V) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro V hV
    obtain ⟨hV1, hV2, w245356⟩ := (w250976 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    rw [w315501]
    have w772130 : w530770 (ζ.Y fun o => (V o).1) (w851296 w.A.tow058570 fun o => (V o).2) = 0 :=
      (w075432 (W := w.A.tow058570) w245356 (ζ.fix _ hV1)).2
    have w484146 : w225675 (w851296 w.A.tow058570 fun o => (V o).2) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [w761826 hV2.1, w369767.H hV2]; rw [w369767.H w535124] at hH; exact hH
    have hnx := abs_le.1 (hζ.w803044 _ hV1)
    have w902941 : 1 / sc.T ≤ 1 := by rw [div_le_one w735590]; exact w857782
    have w082701 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w344415 : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by rw [w207428 w735590]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg w735590.le _
    have w102513 : (9 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (9 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) w404670
    have w874173 : 3 ≤ sc.T ^ (1 / 2 : ℝ) := by nlinarith only [w344415, w102513, hs0]
    refine w529829 w663229 w772130 w735590 (N := sc.T ^ (1 / 1000 : ℝ) + 1)
      (by linarith only [hnx.2, hG, w902941]) (by linarith only [w484146]) ?_
    nlinarith only [w082701, w344415, w874173, hs0]
  have hip := w625948 hT w775035 w682156 hga hga χ (w701757 κ) _J y w286368 L hQ w869645 _J hζ w406998
  rw [w315501] at hip
  change w081091 sc.n a a - v670591 sc 1 - 10 * (4 * v670591 sc 1) * w219439 ≤ w530770 (u ⊞₂ θ • F) u' at hip
  have w247376 := abs_le.1 (hζ.w803044 X hX)
  have w483761 := abs_le.1 (hζ.w803044 _ w244651)
  have h0 : w530770 u F = 0 := (w075432 (W := w.A.tow058570) w267397 (ζ.fix X hX)).2
  have w918091 : w530770 u' F = 0 := (w075432 (W := w.A.tow058570) w859729 (ζ.fix _ w244651)).2
  set f := θ • F with w388461
  have w029106 : w530770 u f = 0 := by rw [w388461, w659468, h0, mul_zero]
  have w260546 : w530770 u' f = 0 := by rw [w388461, w659468, w918091, mul_zero]
  have hn1 : w225675 (u ⊞₂ f) ^ 2 = w225675 u ^ 2 + w225675 f ^ 2 := by rw [w909958, w029106]; ring
  have hn2 : w225675 (u' ⊞₂ f) ^ 2 = w225675 u' ^ 2 + w225675 f ^ 2 := by rw [w909958, w260546]; ring
  have hsup : w530770 (u ⊞₂ f) u' + w530770 (u ⊞₂ f) f ≤ w530770 (u ⊞₂ f) (u' ⊞₂ f) := w828581 _ _ _
  have hff : w225675 f ^ 2 ≤ w530770 (u ⊞₂ f) f := by
    have h := w828581 f u f
    rw [w044525 f u, w029106, w206583, zero_add] at h
    rwa [w044525]
  have w469865 : dist (u' ⊞₂ f) (u ⊞₂ f) ^ 2 ≤ 2 / sc.T + 2 * v670591 sc 1 + 80 * (v670591 sc 1 * w219439) := by
    rw [v758105, hn1, hn2, w044525 (u' ⊞₂ f)]
    have w791868 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith only [hsup, hff, hip, w247376.2, w483761.2, w791868]
  have w564246 : 0 ≤ v670591 sc 2 := Real.rpow_nonneg w735590.le _
  exact (pow_le_pow_iff_left₀ dist_nonneg w564246 two_ne_zero).1 (w469865.trans (w790263 ▸ w660154 hT))

end w920300.w648824
