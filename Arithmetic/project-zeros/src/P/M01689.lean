module

public import P.M65327
public import P.M23067
public import P.M59365
public import P.M67785
public import P.M33401
public import P.M38826
public import P.M59184
public import P.M70893
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private def w784094 {w : w883580.w178017} {sc : w816080} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r] [NeZero r']
    (e : r = r') (ζ : w551197 w sc r a) : w551197 w sc r' a := by
  subst e
  exact ζ

private theorem w349228 {w : w883580.w178017} {sc : w816080} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : w551197 w sc r a) (X : w131897 → ZMod r') :
    (w784094 e ζ).Y X = ζ.Y (fun o => ((X o).val : ZMod r)) := by
  subst e
  change ζ.Y X = _
  congr 1
  funext o
  exact (ZMod.natCast_zmod_val _).symm

private theorem w650388 {w : w883580.w178017} {sc : w816080} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : w551197 w sc r a) (h : w648824.w464626 ζ) : w648824.w464626 (w784094 e ζ) := by
  subst e
  exact h

private theorem w334067 {w : w883580.w178017} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ}
    {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hb : ∀ d, Function.Bijective fun a => act' a d)
    (he : ∀ (A : w131897 → Γ) (X : w131897 → Δ),
      ξ.Y (fun o => act (A o) (X o)) = ξ.Y (fun o => act' (A o) (X o))) :
    Le act' ξ y δ := by
  refine ⟨hb, fun A X w611673 => ?_⟩
  rw [← he A X]
  exact h.2 A X w611673

private theorem w257529 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    4 * Real.sqrt (1 / T) + 2 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w754179 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have w857782 : (1 : ℝ) ≤ T := le_trans w754179 hT
  have hs : Real.sqrt (1 / T) = T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow w404670.le, Real.rpow_neg w404670.le]
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h2 : 6 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 5)) = T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) * T ^ (-((1 / 3 : ℝ) ^ 1)) := by
      rw [← Real.rpow_add w404670]
      congr 1
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg w404670.le _)
    calc (6 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          calc (6 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
            _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * ((1 / 3 : ℝ) - (1 / 3) ^ 5)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  rw [hs]
  linarith [Real.rpow_nonneg w404670.le (-(1 / 2 : ℝ))]

private theorem w318579 {T U : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (w127002 : Real.log Q + 10 * Real.log T ≤ U) (w908310 : Real.log q + 30 * Real.log T ≤ U) :
    (Q : ℝ) * T ^ 4 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧ (q : ℝ) * T ^ 10 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧
      Real.log (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ≤ U := by
  have w754179 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have w857782 : (1 : ℝ) ≤ T := le_trans w754179 hT
  have w404670 : 0 < T := lt_of_lt_of_le one_pos w857782
  have w879478 : 100 ≤ T := le_trans (by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hN1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hN2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one w404670.le
    linarith only [this, w857782]
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : ((Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) : ℝ) = Q * (⌈T⌉₊ : ℝ) ^ 4 + q * (⌈T⌉₊ : ℝ) ^ 10 := by
    push_cast; ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul w307765.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [w127002]
  have hB : (q : ℝ) * T ^ 30 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul w190203.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [w908310]
  have w182631 : (0 : ℝ) ≤ T ^ 4 := by positivity
  have w109661 : (0 : ℝ) ≤ T ^ 10 := by positivity
  have w880662 : T ^ 4 ≤ (⌈T⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ w404670.le hN1 4
  have w298972 : T ^ 10 ≤ (⌈T⌉₊ : ℝ) ^ 10 := pow_le_pow_left₀ w404670.le hN1 10
  have w627551 : (⌈T⌉₊ : ℝ) ^ 4 ≤ (2 * T) ^ 4 := pow_le_pow_left₀ (by positivity) hN2 4
  have w741977 : (⌈T⌉₊ : ℝ) ^ 10 ≤ (2 * T) ^ 10 := pow_le_pow_left₀ (by positivity) hN2 10
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left w880662 w307765.le
    have a2 : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
    linarith only [a1, a2]
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left w298972 w190203.le
    have a2 : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
    linarith only [a1, a2]
  · rw [Real.log_le_iff_le_exp (by rw [hcast]; positivity), hcast]
    have e1 : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 ≤ Real.exp U / 2 := by
      have w911673 : (2 : ℝ) ^ 5 ≤ T ^ 6 := by
        calc (2 : ℝ) ^ 5 ≤ 100 ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) w879478 6
      have : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ 16 * Real.exp U := by
        calc (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ Q * (2 * T) ^ 4 * T ^ 6 := by gcongr
          _ = 16 * (Q * T ^ 10) := by ring
          _ ≤ 16 * Real.exp U := by linarith only [hA]
      have hx : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
      nlinarith only [this, w911673, hx]
    have e2 : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 ≤ Real.exp U / 2 := by
      have w739633 : (2 : ℝ) ^ 11 ≤ T ^ 20 := by
        calc (2 : ℝ) ^ 11 ≤ 100 ^ 20 := by norm_num
          _ ≤ T ^ 20 := pow_le_pow_left₀ (by norm_num) w879478 20
      have : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ 1024 * Real.exp U := by
        calc (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ q * (2 * T) ^ 10 * T ^ 20 := by gcongr
          _ = 1024 * (q * T ^ 30) := by ring
          _ ≤ 1024 * Real.exp U := by linarith only [hB]
      have hx : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
      nlinarith only [this, w739633, hx]
    linarith only [e1, e2]

theorem w289898 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (q₂ : σ → ℕ) [∀ α, NeZero (q₂ α)] [∀ α, NeZero (w559859 P q q₂ α)],
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, zc ≤ Real.log (q₂ α) ∧ Real.log (q₂ α) ≤ z) → (∀ α, Real.log (q₂ α) + 30 * Real.log sc.T ≤ U) → 1 ≤ Fintype.card σ →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η P (w559859 P q q₂) (D + S₁ ^ 6 * Real.log S) (R + w480636) (o + 2 * w480636) (ε + o₁ sc),
        s'.y = w577994 P q₂ s.y ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 q₂ _ _ hT w153608 hsup w034648 w324122 w682874 w922698 w229801
    hr hR w430275 hD w908310 w766711 w010084 hUT hq₂ w281578 w781525 s
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le one_pos w857782
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  set M : ℝ := (Fintype.card σ : ℝ) with w357003
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  have w630804 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  set b : ℝ := Real.sqrt (1 / sc.T) with w860044
  have w055743 : 0 ≤ b := Real.sqrt_nonneg _
  have hnum := w257529 hT.1
  have w037412 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_nonneg w404670.le _
  have hsq : Real.sqrt (∑ _α : σ, b ^ 2) = b * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul w646646, Real.sqrt_sq w055743, mul_comm]
  have w437116 : ∀ α, v915932 P α → (P α).w321324 h η = fun _ _ => 0 := by
    intro α hα
    funext j μ
    simp only [w189047.w321324]
    split_ifs <;> simp [hα j]
  have w566076 : ∀ α, v915932 P α → w081091 sc.n ((P α).w321324 h η) ((P α).w321324 h η) = 0 := by
    intro α hα
    rw [w437116 α hα]
    simp [w081091]
  have w740289 : ∀ (x : w.A.M.F) (g : ℝ), |w225675 x ^ 2 - g| ≤ 1 / sc.T → g = 0 → dist x 0 ≤ b := by
    intro x g hx hg
    subst hg
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
    exact (le_abs_self _).trans (Real.abs_le_sqrt hx)
  have he : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have w739633 : sc.e ≤ (sc.T ^ (20 : ℕ))⁻¹ := by
      have := hT.2.2
      rwa [Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have w879478 : (100 : ℝ) ≤ sc.T := le_trans (by
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
    have hp : 100 * sc.T ^ 2 ≤ sc.T ^ 20 := by
      have e : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans w879478 (le_self_pow₀ w857782 (by norm_num))) (sq_nonneg _)
    have w337249 : 0 < sc.T ^ 20 := by positivity
    rw [le_div_iff₀ w404670]
    calc 100 * sc.e * sc.T * sc.T ≤ 100 * (sc.T ^ 20)⁻¹ * sc.T * sc.T := by gcongr
      _ = 100 * sc.T ^ 2 / sc.T ^ 20 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := by rw [div_le_one w337249]; exact hp
  have hcell : ∀ α, v915932 P α → ∃ ζ : w551197 w sc (q₂ α) ((P α).w321324 h η), w648824.w464626 ζ := by
    intro α _
    exact (hsup (P α) (w034648 α)).2 (q₂ α) (hq₂ α).1 (by linarith [w281578 α, w154330])
  have w574969 : ∀ α, ¬ v915932 P α → q α = w559859 P q q₂ α := fun α hα => by simp [w559859, hα]
  have w163843 : ∀ α, v915932 P α → q₂ α = w559859 P q q₂ α := fun α hα => by simp [w559859, hα]
  let ζ' : ∀ α, w551197 w sc (w559859 P q q₂ α) ((P α).w321324 h η) := fun α =>
    if hα : v915932 P α then w784094 (w163843 α hα) (hcell α hα).choose else w784094 (w574969 α hα) (s.ζ α)
  have w926297 : ∀ α, w648824.w464626 (ζ' α) := by
    intro α
    by_cases hα : v915932 P α
    · simp only [ζ', hα, ↓reduceDIte]
      exact w650388 _ _ (hcell α hα).choose_spec
    · simp only [ζ', hα, ↓reduceDIte]
      exact w650388 _ _ (s.good α)
  have : Nonempty (Box q) := ⟨fun _ => 0⟩
  have w775088 : v542217 (w577994 P q₂ s.y) (R + w480636) (D + S₁ ^ 6 * Real.log S) (o + 2 * w480636) := by
    have hS₁ := hr.w890057
    have hS := hr.w414919
    exact w091555 hr (by linarith) (by linarith) (w272972 _ s.rat)
  let F : ∀ α, w889322 w (ZMod (q α)) := fun α => if v915932 P α then v665726 else (s.ζ α).tow889322
  let G : ∀ α, w889322 w (ZMod (w559859 P q q₂ α)) := fun α => if v915932 P α then v665726 else (ζ' α).tow889322
  have w484146 : w623087 (w889322.v361912 fun α => (s.ζ α).tow889322) (w889322.v361912 F) (b * Real.sqrt M) := by
    rw [← hsq]
    refine w623087.v361912 fun α X hX => ?_
    by_cases hα : v915932 P α
    · simp only [F, hα, ↓reduceIte]
      exact w740289 _ _ ((s.good α).w803044 X hX) (w566076 α hα)
    · simp only [F, hα, ↓reduceIte, dist_self]
      exact w055743
  have w396298 : w623087 (w889322.v361912 fun α => (ζ' α).tow889322) (w889322.v361912 G) (b * Real.sqrt M) := by
    rw [← hsq]
    refine w623087.v361912 fun α X hX => ?_
    by_cases hα : v915932 P α
    · simp only [G, hα, ↓reduceIte]
      exact w740289 _ _ ((w926297 α).w803044 X hX) (w566076 α hα)
    · simp only [G, hα, ↓reduceIte, dist_self]
      exact w055743
  have w489992 : ∀ X : w131897 → Box (w559859 P q q₂), w369767 X →
      (w577994 P q₂ (w889322.v361912 F)).Y X = (w889322.v361912 G).Y X := by
    intro X hX
    obtain ⟨U', hU', hind⟩ := w264918 (Box q) hX.1
    have w651203 : w369767 (v908891 X U') := w250976.mpr ⟨hX, hU', hind.symm⟩
    have w107972 : (v663963 (w480794 P) (w577846 P) (w889322.v361912 F)).Y (v908891 X U') = (w889322.v361912 G).Y X := by
      show w889322.w467756 F (fun o => w480794 P (v908891 X U' o)) = w889322.w467756 G X
      unfold w889322.w467756
      congr 1
      funext α
      by_cases hα : v915932 P α
      · simp only [F, G, hα, ↓reduceIte]
        rfl
      · simp only [F, G, hα, ζ', ↓reduceDIte, ↓reduceIte]
        rw [w349228]
        congr 1
        funext o
        simp [w480794, hα]
    show (push _).Y X = _
    rw [w870069 _ X U' w651203, w107972]
    exact w181844.w845051 ((w889322.v361912 G).fix X hX)
  have hn1 : w623087 (w577994 P q₂ s.y) (w577994 P q₂ (w889322.v361912 fun α => (s.ζ α).tow889322)) (ε * Real.sqrt M) :=
    w623087.push (w623087.v663963 (w577846 P) s.w305471)
  have hn2 : w623087 (w577994 P q₂ (w889322.v361912 fun α => (s.ζ α).tow889322)) (w577994 P q₂ (w889322.v361912 F)) (b * Real.sqrt M) :=
    w623087.push (w623087.v663963 (w577846 P) w484146)
  have hbo : 2 * b ≤ o₁ sc := by
    unfold o₁ w648824.v670591
    linarith [hnum, w037412, w055743]
  have w752278 : w623087 (w577994 P q₂ s.y) (w889322.v361912 fun α => (ζ' α).tow889322) ((ε + o₁ sc) * Real.sqrt M) := by
    intro X hX
    have e1 := hn1 X hX
    have e2 := hn2 X hX
    have w694113 := w396298 X hX
    rw [w489992 X hX] at e2
    rw [dist_comm] at w694113
    have w033666 := mul_le_mul_of_nonneg_right hbo w630804
    calc dist _ _ ≤ dist ((w577994 P q₂ s.y).Y X) ((w577994 P q₂ (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X) +
          dist ((w577994 P q₂ (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X) ((w889322.v361912 G).Y X) +
          dist ((w889322.v361912 G).Y X) ((w889322.v361912 fun α => (ζ' α).tow889322).Y X) := dist_triangle4 _ _ _ _
      _ ≤ (ε + o₁ sc) * Real.sqrt M := by nlinarith
  refine ⟨⟨ζ', w926297, w577994 P q₂ s.y, w775088, w752278⟩, rfl, ?_⟩
  intro δ w831980
  unfold w648824.w974681 at w831980 ⊢
  intro Q _ hQq hQl J
  have hσ : M ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (le_mul_of_one_le_right w646646 w922698) w229801
  have hN : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr w404670
  have w332728 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  have w080981 := fun α => w318579 hT.1 (w332728 α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
    (by linarith [(hQl α).2]) (w908310 α)
  let Q₀ : σ → ℕ := fun α => Q α * ⌈sc.T⌉₊ ^ 4 + q α * ⌈sc.T⌉₊ ^ 10
  have w359129 : ∀ α, 0 < Q₀ α := fun α =>
    lt_of_lt_of_le (Nat.mul_pos (w332728 α) (pow_pos hN 4)) (Nat.le_add_right _ _)
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(w359129 α).ne'⟩
  have w826300 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (w080981 α).2.1
  have w221961 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => (w080981 α).1
  have w361301 : ∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U := fun α => by
    refine ⟨?_, (w080981 α).2.2⟩
    have hle : (Q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) (w221961 α)
    exact le_trans (hQl α).1 (Real.log_le_log (by exact_mod_cast w332728 α) hle)
  have J₀ : ∀ α, w.w514595 sc (Q₀ α) ((P α).w321324 h η) := fun α =>
    Classical.choice ((hsup (P α) (w034648 α)).1 (Q₀ α) (w361301 α).1 (by linarith [(w361301 α).2, w154330]))
  have h0 : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) s.y (δ * Real.sqrt M) :=
    w831980 Q₀ w826300 w361301 J₀
  let K : ∀ α, w889322 w (ZMod (Q₀ α)) := fun α => if v915932 P α then v665726 else (J₀ α).tow223076.tow889322
  have hK : w623087 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) (w889322.v361912 K) (b * Real.sqrt M) := by
    rw [← hsq]
    refine w623087.v361912 fun α X hX => ?_
    by_cases hα : v915932 P α
    · simp only [K, hα, ↓reduceIte]
      exact w740289 _ _ (((J₀ α).w099495 w hX).trans he) (w566076 α hα)
    · simp only [K, hα, ↓reduceIte, dist_self]
      exact w055743
  have w383123 : ∀ Z Z' : w131897 → (∀ α, ZMod (Q₀ α)), (∀ o α, ¬ v915932 P α → Z o α = Z' o α) →
      (w889322.v361912 K).Y Z = (w889322.v361912 K).Y Z' := by
    intro Z Z' w512847
    show w889322.w467756 K Z = w889322.w467756 K Z'
    unfold w889322.w467756
    congr 1
    funext α
    by_cases hα : v915932 P α
    · simp only [K, hα, ↓reduceIte]
      rfl
    · rw [show (fun o => Z o α) = (fun o => Z' o α) from funext fun o => w512847 o α hα]
  let w260609 : (∀ α, ZMod (Q₀ α)) → Box q → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if v915932 P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  let w399316 : (∀ α, ZMod (Q₀ α)) → Box (w559859 P q q₂) → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if v915932 P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  have hbq : ∀ d, Function.Bijective fun a => w260609 a d := by
    intro d
    have e : (fun a => w260609 a d) =
        fun a => a + (fun α => if v915932 P α then 0 else ((d α).val : ZMod (Q₀ α))) := by
      funext a α
      by_cases hα : v915932 P α <;> simp [w260609, hα]
    rw [e]
    exact (Equiv.addRight _).bijective
  have w081924 : ∀ d : Box (w559859 P q q₂), Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => w961946 a d :=
    fun d => (Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))).bijective
  have h1 := w257263 h0 hK
  have h2 : Le w260609 (w889322.v361912 K) s.y (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    w334067 h1 hbq (fun A X => w383123 _ _ (fun o α hα => by simp [w961946, w260609, hα]))
  have h3 := w854150 h2 (w577846 (q := q) (q₂ := q₂) P)
  have h4 : Le w399316 (w889322.v361912 K) (w577994 P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) := by
    refine w892136 (w643525 := w399316) ?_ h3
    intro a p
    funext α
    by_cases hα : v915932 P α
    · simp [w260609, w399316, hα]
    · have hlt : (p.1 α).val < q α := lt_of_lt_of_eq (ZMod.val_lt _) (w574969 α hα).symm
      have hm : w480794 P p α = (((p.1 α).val : ℕ) : ZMod (q α)) := by
        simp only [w480794, hα, ↓reduceIte]
      simp only [w260609, w399316, hα, ↓reduceIte]
      rw [hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h5 : Le w961946 (w889322.v361912 K) (w577994 P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    w334067 h4 w081924 (fun A X => w383123 _ _ (fun o α hα => by simp [w961946, w399316, hα]))
  have hKs : w623087 (w889322.v361912 K) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) (b * Real.sqrt M) := fun X hX => by
    rw [dist_comm]
    exact hK X hX
  have w911673 := w257263 h5 hKs
  have h7 : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) (w577994 P q₂ s.y) ((δ + 4 * b) * Real.sqrt M) :=
    w879698 w911673 (le_of_eq (by ring))
  have w376869 := w648824.w975252 (p := w858600 h η P) hT hσ (w577994 P q₂ s.y) (Q₀ := Q₀) (Q := Q)
    (fun α => le_trans (w361301 α).2 (by linarith [hUT, w154330])) J₀ h7
    (fun α => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _))
      (hQq α)) w221961 J
  refine w879698 w376869 (mul_le_mul_of_nonneg_right ?_ w630804)
  unfold o₁ w648824.v670591
  linarith [hnum]

end w920300.w502244
