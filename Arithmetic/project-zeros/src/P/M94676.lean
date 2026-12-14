module

public import P.M85243
public import P.M52190
public import P.M15707
public import P.M41127
public import P.M70164
public import P.M18821
public import P.M65447
public import P.M80027
public import P.M63565
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208

open w883580 w357961 w357961.w080701 w903466

set_option maxHeartbeats 800000 in
theorem w735565 (hS : w416668) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → w849085 m a → (∀ j μ, a j μ ≤ 1) → g.w616240 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) →
    ∀ (q' : ℕ) [NeZero q'], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q' → ∀ ζ' : w920300.w551197 w sc q' a,
    ∀ (w856897 : ℕ) [NeZero w856897], (∀ P ∈ sc.ω.S, Nat.Coprime w856897 P) →
    ∀ (q : ℕ) [NeZero q], (w856897 : ℝ) * q' * (g.β * sc.T) ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ (M : ℕ) [NeZero M], (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log ((w856897 * M : ℕ) : ℝ) ≤ sc.T / 2 →
    ∀ (w753448 : w.w514595 sc M a) (w780772 : w.w514595 sc (w856897 * M) a),
    ∀ (J : w.w514595 sc q a) (X₁ : w131897 → ZMod q) (E : w131897 → ZMod w856897) (X' : w131897 → ZMod q'),
      w369767 (fun o => (X₁ o, E o, X' o)) →
      dist (J.Y (fun o => X₁ o + ((E o).val : ZMod q) + ((w856897 * (X' o).val : ℕ) : ZMod q)) ⊞₂
          w851296 w.A.tow058570 (v908891 X₁ E))
        (ζ'.Y X' ⊞₂ w851296 w.A.tow058570 (v908891 X₁ E)) ≤ 10 / sc.T := by
  obtain ⟨cF, hF⟩ := w868051 hS 10
  refine ⟨cF + 30, ?_⟩
  intro w sc g hR hG q₀ hq₀ w474728 l L w717807 hL a m hm hst hle hon w054873 q' _ hq' ζ' w856897 _ hcop q _ hq w142431 M _ hM
    w260099 w196975 w425053 J X₁ E X' hU
  have hT : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w682459 : sc.e ≤ (sc.T ^ (cF + 30))⁻¹ := hR.1.1
  have w665466 : g.β⁻¹ ≤ sc.τ := hR.1.2
  have w874779 : sc.T ^ (cF + 30) ≤ g.β := hR.2.2.2.1
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
  have w814361 : 0 < g.β := by linarith
  have w813904 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left w404670.le w195375
  have w340468 : 1 ≤ g.β * sc.T := le_trans w857782 w813904
  have hD1 : 1 ≤ (g.β * sc.T) ^ (cF + 30) := one_le_pow₀ w340468
  have hD0 : 0 < (g.β * sc.T) ^ (cF + 30) := by linarith
  have w882214 : sc.T ^ 10 ≤ (g.β * sc.T) ^ (cF + 30) :=
    (pow_le_pow_left₀ (by linarith) w813904 10).trans (pow_le_pow_right₀ w340468 (by omega))
  have w398799 : 1 ≤ w856897 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne w856897)
  have w979674 : (1 : ℝ) ≤ w856897 := by exact_mod_cast w398799
  have w195490 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have w255358 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w126389 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have w402867 : (q' : ℝ) * (g.β * sc.T) ^ (cF + 30) ≤ q := by
    refine le_trans ?_ hq
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) w979674
  have w780477 : (q : ℝ) ≤ M := le_trans (le_mul_of_one_le_right w255358.le hD1) hM
  have w132842 : (q' : ℝ) * sc.T ^ 10 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left w882214 (by positivity)) (w402867.trans w780477)
  have hNM : ((w856897 * M : ℕ) : ℝ) = w856897 * M := by push_cast; ring
  have w355465 : (M : ℝ) ≤ ((w856897 * M : ℕ) : ℝ) := by rw [hNM]; exact le_mul_of_one_le_left w126389.le w979674
  have w739371 : (w856897 : ℝ) ≤ ((w856897 * M : ℕ) : ℝ) := by
    rw [hNM]; exact le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have w075674 : Real.log M ≤ sc.T / 2 := le_trans (Real.log_le_log w126389 w355465) w260099
  have w923842 : Real.log w856897 ≤ sc.T / 2 := le_trans (Real.log_le_log (by linarith) w739371) w260099
  have w934924 : Real.log w856897 + Real.log M ≤ sc.T / 2 := by
    rw [← Real.log_mul (by positivity) w126389.ne', ← hNM]; exact w260099
  have w458023 : ((w856897 * M : ℕ) : ℝ) ≤ Real.exp (sc.T / 2) :=
    (Real.log_le_iff_le_exp (by rw [hNM]; positivity)).1 w260099
  have w354342 : Real.exp (sc.T / 2) ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have w363424 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (by positivity)) hq'
  have w845738 : w111917 cF sc g := w111917.mono (by omega) hR
  have w927910 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ w340468 (by omega)) hG
  have w251178 : sc.e * sc.T ^ 20 ≤ 1 := by
    have w739633 : (sc.T ^ (cF + 30))⁻¹ ≤ (sc.T ^ 20)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
    have := mul_le_mul_of_nonneg_right (w682459.trans w739633) (by positivity : (0 : ℝ) ≤ sc.T ^ 20)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨r, B'', w072795⟩ := w952138.w945056 (M := M) X₁ E X' hU
  obtain ⟨w531711, w406998, hVr, w527015, w292249, w815779, hXB, w901678, w294697⟩ := w952138.w727006 w072795
  let w033666 : ZMod w856897 × ZMod M × ZMod q' × (ZMod q × ZMod w856897) ≃
      (ZMod M × ZMod q') × (ZMod w856897 × (ZMod q × ZMod w856897)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBX : w369767 (v908891 B'' X') := (w250976.1 (w063112.w523873 w531711 w033666)).1
  have w148751 := w250976.1 hBX
  have w244651 : w369767 X' := w148751.2.1
  have hLr : Loc r := hVr.2.1
  have w769837 : Loc (w952138.w486163 r B'' X₁ E) := w901678.1
  have hLc : Loc (v908891 X₁ E) := w292249.2.1
  have w928614 : Loc B'' := w148751.1.1
  have w804603 : Loc (v908891 B'' (v908891 X₁ E)) := v724198.w863886 w928614 hLc Prod.mk
  have w068228 : Loc (v908891 r (v908891 B'' (v908891 X₁ E))) := v724198.w863886 hLr w804603 Prod.mk
  have hlq : Real.log q ≤ sc.T / 4 := w142431
  have w069535 : H (v908891 X₁ E) ≤ sc.T := by
    refine (w340130 hLc).trans ?_
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul w255358.ne' (by positivity)]
    linarith
  have w054564 : H (w952138.w486163 r B'' X₁ E) ≤ sc.T := by
    refine (w340130 w769837).trans ?_
    rw [ZMod.card]; linarith
  have w783283 : H (v908891 B'' (v908891 X₁ E)) ≤ sc.T := by
    refine (w340130 w804603).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul w126389.ne' (by positivity), Real.log_mul w255358.ne' (by positivity)]
    linarith
  have hHs : H (v908891 r (v908891 B'' (v908891 X₁ E))) ≤ 2 * sc.T := by
    refine (w340130 w068228).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul w126389.ne' (by positivity), Real.log_mul w255358.ne' (by positivity)]
    linarith
  have w239123 : w704569 (w952138.w486163 r B'' X₁ E) (v908891 r (v908891 B'' (v908891 X₁ E))) := by
    intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [w952138.w486163, h1, h2, h3, h4]
  have w636690 : w704569 (w952138.w630159 X₁ E X') (v908891 X' (v908891 X₁ E)) := by
    intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [w952138.w630159, h1, h2, h3]
  have w072954 : w704569 (v156606 B'' (w136914 X')) (v908891 B'' X') := by
    intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [v156606, w136914, h1, h2]
  have w137569 : (Fintype.card (ZMod w856897) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact w739371.trans (w458023.trans w354342)
  have h2 := w991921 w w425053 w196975 w398799 hcop hLr w137569 w406998 hVr
    (fun d : ZMod w856897 => ((d.val : ℕ) : ℤ)) w527015
    (by rw [v724198.w206529 (fun o ho => ho (w952138.w290422 o))]; linarith [sc.w282656])
  have w382820 : (Fintype.card (ZMod (w856897 * M)) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact w458023.trans w354342
  have w774699 : 2 * w856897 * q' / q + q' / M + q / (w856897 * M) ≤ sc.τ / 4 := by
    have a1 : (w856897 : ℝ) * q' / q ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ w255358 hD0]; linarith
    have a2 : (q' : ℝ) / M ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ w126389 hD0]
      have : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (by linarith) hD1) w402867
      nlinarith [le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ q) hD1]
    have a3 : (q : ℝ) / (w856897 * M) ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith
    have w750152 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cF + 30) := pow_le_pow_right₀ w340468 (by omega)
    have w560602 : 16 / (g.β * sc.T) ^ (cF + 30) ≤ sc.τ := by
      refine le_trans ?_ w665466
      rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ w814361]
      nlinarith
    have e2 : 2 * (w856897 : ℝ) * q' / q = 2 * ((w856897 : ℝ) * q' / q) := by ring
    rw [e2]
    have : 1 / (g.β * sc.T) ^ (cF + 30) = (16 / (g.β * sc.T) ^ (cF + 30)) / 16 := by ring
    linarith
  have h1 := w991921 w w425053 J (w856897 := 1) le_rfl (fun P _ => Nat.coprime_one_left _) w769837 w382820 w815779 hXB
    (fun b : ZMod (w856897 * M) => ((b.val : ℕ) : ℤ)) w527015 ((w952138.w711215 w072795).trans w774699)
  have h3 := hF w sc g w845738 w927910 q₀ hq₀ w474728 l L w717807 hL a m hm hst hle hon w054873 q' w363424 M w132842 w075674 w196975 B'' X' hBX
  have hC := ζ'.cell M w132842 w075674 w196975 B'' X' hBX
  have w800715 := w178017.w514595.w817524 w w425053 w527015 w804603 w783283
  have key := w834809.w121327 w.A w531711 w239123 w294697 w901678 w636690 w072954 w292249 (w425053.mean _ w527015) (w196975.mean _ w406998)
    (J.mean _ w815779) (ζ'.mean _ w244651) (w425053.fix _ w527015) (w196975.fix _ w406998) (J.fix _ w815779) (ζ'.fix _ w244651)
    (by linarith [sc.w126749] : (0 : ℝ) ≤ 50 * sc.e) (by positivity : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹)
    (one_le_pow₀ w857782 : (1 : ℝ) ≤ sc.T ^ 3) w069535 w054564 h1 h2 h3 hC w800715
  exact key.trans (w834809.w140324 hT sc.w126749.le w251178 hHs (by linarith) (by linarith))

end w920300.v476208
