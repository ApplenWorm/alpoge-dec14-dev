module
public import P.M72833
public import P.M27616
public import P.M69773

@[expose] public section

namespace w387988

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

open w321873

variable {p : ℕ} [Fact p.Prime]


private theorem w273600 (hG : w565765) (hp : w336002 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    0 < ∑ c, (w034309 κ c : ℝ) ^ 2 * (∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 := by
  obtain ⟨c0, hc0⟩ := w607827 hn hκ
  have hs : (w034309 κ c0 : ℝ) ^ 2 = 1 := by
    rcases w777819 hκ c0 with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hc0
    · exact_mod_cast h
  have hpos : 0 < ∏ i, w760462 (w558251 (p := p) (c0 i) τ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.2 ((hG p τ hp hτ hy).1 (c0 i))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun c => (w034309 κ c : ℝ) ^ 2 * (∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2)
    (fun c _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ c0))
  rw [hs, one_mul]
  exact pow_pos hpos 2

private theorem w158518 (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) :
    (∑ c, |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 ≤
      48 ^ 3 * ∑ c, (w034309 κ c : ℝ) ^ 2 * (∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun c : Fin 3 → ZMod 48 =>
      |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ))
  have hcard : ((Finset.univ : Finset (Fin 3 → ZMod 48)).card : ℝ) = 48 ^ 3 := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, sq_abs]

private theorem w221931 (w099918 : w067101) (hp : w336002 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : w106290 ρ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) {g : SL(2, ZMod p)} (w754179 : g 1 0 = 0)
    (w158765 : g 0 0 ^ 2 = -1) :
    ‖v137121 (w849359 ρ g (w453003 κ τ)) (w453003 κ τ)‖ ≤
      (log p)⁻¹ *
        (∑ c, |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 := by
  have w729210 := w982104 hp
  have h2 := w209382 w729210
  have w350689 : g 0 0 ≠ 1 := fun h => h2 (by rw [h] at w158765; linear_combination w158765)
  have w749029 : g 0 0 ≠ -1 := fun h => h2 (by rw [h] at w158765; linear_combination w158765)
  have ha0 : g 0 0 ≠ 0 := fun h => by
    rw [h] at w158765
    exact one_ne_zero (by linear_combination w158765 : (1 : ZMod p) = 0)
  have hL : 0 ≤ (log p)⁻¹ := inv_nonneg.2 (Real.log_natCast_nonneg p)
  refine w697745 hκ ρ g τ _ fun c c' hc _ => ?_
  have w076920 : c ≠ 0 := fun h => hc (h ▸ w238785 hn hκ)
  obtain ⟨i0, w802658⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact w076920 (funext h)
  have hb : ∀ i, ‖v137121 (ρ g *ᵥ w558251 (c i) τ) (w558251 (c' i) τ)‖ ≤
      (if i = i0 then (log p)⁻¹ else 1) *
        (w760462 (w558251 (p := p) (c i) τ) * w760462 (w558251 (p := p) (c' i) τ)) := by
    intro i
    refine (w610486 hρ g w754179 _ _).trans ?_
    split_ifs with hi
    · subst hi
      have := w099918 p τ (g 0 0) hp hτ hy w350689 w749029 ⟨2, by simp, Or.inr w158765⟩ (c i) (c' i) w802658
      unfold w760462
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [one_mul]
      exact w532262 _ ha0 _ _
  have w728137 := v451351 (fun i => by split_ifs <;> [exact hL; exact zero_le_one])
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (log p)⁻¹)] at w728137
  simp only [Finset.mem_univ, if_true] at w728137
  exact w728137

private theorem w545322 (hU : w412508) (hp : w336002 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : w106290 ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) {g : SL(2, ZMod p)} (w754179 : g 1 0 ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ c c' : ZMod 48, ‖v137121 (ρ g *ᵥ w558251 c τ) (w558251 c' τ)‖ ≤
      s * (w760462 (w558251 (p := p) c τ) * w760462 (w558251 (p := p) c' τ))) :
    ‖v137121 (w849359 ρ g (w453003 κ τ)) (w453003 κ τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
        (∑ c, |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 := by
  set e := 100 * (1 + √(p / τ.im)) / √p
  have he : 0 ≤ e := by positivity
  refine w697745 hκ ρ g τ _ fun c c' _ _ => ?_
  have hb : ∀ i, ‖v137121 (ρ g *ᵥ w558251 (c i) τ) (w558251 (c' i) τ)‖ ≤
      (if i = 0 then e else s) *
        (w760462 (w558251 (p := p) (c i) τ) * w760462 (w558251 (p := p) (c' i) τ)) := by
    intro i
    split_ifs
    · exact w202445 hU hρ hp hτ g w754179 _ _
    · exact hs _ _
  have w728137 := v451351 (fun i => by split_ifs <;> assumption)
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  have hm : ∏ i : Fin 3, (if i = 0 then e else s) = e * s ^ 2 := by
    simp only [Fin.prod_univ_three]
    simp
    ring
  rw [hm] at w728137
  exact w728137

private theorem w501236 (hG : w565765) (w099918 : w067101) :
    w292920 := by
  intro w460165 hW hU p n _ κ ρ J a b c τ hp0 hn hκ hρ w337119 hθ hc ha hb haJ w841186 ha0 w055743 hτ hy hS
  have w729210 : 5 ≤ p := w982104 hp0
  have hL : (2 : ℝ) ^ 150 ≤ log p := w852859 hp0
  have h2p := w889798 hp0
  have hpf : ∀ _ : Unit, w336002 ≤ p := fun _ => hp0
  clear hp0
  have w445726 : 0 < log p := lt_of_lt_of_le (by positivity) hL
  have w348293 := w273600 hG (hpf ()) hn hκ hτ hy
  have w432367 := w158518 (p := p) κ τ
  have w602897 := w896269 hG (hpf ()) hκ ρ hτ hy
  have w351038 : ∀ g ∈ w808351 J, g 1 0 = 0 → g ≠ 1 → g ≠ -1 →
      ‖v137121 (w849359 ρ g (w453003 κ τ)) (w453003 κ τ)‖ ≤
        (log p)⁻¹ * (∑ c, |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 :=
    fun g w469849 w754179 h1 h2 => w221931 w099918 (hpf ()) hn hκ hρ hτ hy w754179
      (w599166 w729210 hc haJ w841186 ha0 w055743 w469849 w754179 h1 h2)
  have hKr : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      (∀ c c' : ZMod 48, ‖v137121 (ρ g *ᵥ w558251 c τ) (w558251 c' τ)‖ ≤
        s * (w760462 (w558251 (p := p) c τ) * w760462 (w558251 (p := p) c' τ))) →
      ‖v137121 (w849359 ρ g (w453003 κ τ)) (w453003 κ τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
          (∑ c, |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2 :=
    fun g w754179 s hs0 hs => w545322 hU (hpf ()) hκ hρ hτ w754179 hs0 hs
  have w733795 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ c c' : ZMod 48,
      ‖v137121 (ρ g *ᵥ w558251 c τ) (w558251 c' τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p *
          (w760462 (w558251 (p := p) c τ) * w760462 (w558251 (p := p) c' τ)) :=
    fun g w754179 c c' => w202445 hU hρ (hpf ()) hτ g w754179 c c'
  have w800715 := fun hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) => w290416 (hpf ()) hy hyp
  have w539582 := fun hyp : (p : ℝ) ^ (9 / 10 : ℝ) < τ.im => w389361 (hpf ()) hyp
  have he0 : 0 ≤ 100 * (1 + √(p / τ.im)) / √p := by positivity
  generalize (∑ c, |(w034309 κ c : ℝ)| * ∏ i, w760462 (w558251 (p := p) (c i) τ)) = S1
    at w432367 w602897 w351038 hKr
  generalize (∑ c, (w034309 κ c : ℝ) ^ 2 * (∏ i, w760462 (w558251 (p := p) (c i) τ)) ^ 2) = D
    at w348293 w432367 w602897
  generalize 100 * (1 + √(p / τ.im)) / √p = e at hKr w733795 w800715 w539582 he0
  set θ := w453003 (p := p) κ τ with w606571
  set N := w808351 J with hN
  set X : SL(2, ZMod p) → ℂ := fun g => v137121 (w849359 ρ g θ) θ with hX
  have key : ∑ g ∈ N, X g = 0 := by
    rw [hX, ← w843318, hS]
    simp [v137121]
  have w425033 : (1 : SL(2, ZMod p)) ∈ N := by simp [N, w808351]
  have w293733 : (-1 : SL(2, ZMod p)) ∈ N := by simp [N, w808351]
  have w713276 : (1 : SL(2, ZMod p)) ≠ -1 := w418339 (by omega)
  have hX1 : X 1 = ((w760462 θ ^ 2 : ℝ) : ℂ) := by simp only [X, w974835, w206583]
  have w012937 : X (-1) = ((w760462 θ ^ 2 : ℝ) : ℂ) := by simp only [X]; rw [hθ, w206583]
  set R := (N.erase 1).erase (-1) with hR
  have hsum : ∑ g ∈ N, X g = X 1 + X (-1) + ∑ g ∈ R, X g := by
    rw [← Finset.add_sum_erase N X w425033,
      ← Finset.add_sum_erase (N.erase 1) X (Finset.mem_erase.2 ⟨w713276.symm, w293733⟩)]
    ring
  have w142592 : ∀ g ∈ R, g ∈ N ∧ g ≠ 1 ∧ g ≠ -1 := by
    intro g hg
    simp only [R, Finset.mem_erase] at hg
    exact ⟨hg.2.2, hg.2.1, hg.1⟩
  have w667311 : 0 ≤ w760462 θ := Real.sqrt_nonneg _
  have h2 : 2 * w760462 θ ^ 2 ≤ ∑ g ∈ R, ‖X g‖ := by
    have hc : (((2 * w760462 θ ^ 2 : ℝ)) : ℂ) = -∑ g ∈ R, X g := by
      rw [hsum, hX1, w012937] at key
      push_cast at key ⊢
      linear_combination key
    have h := congrArg norm hc
    rw [norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))] at h
    rw [h]
    exact norm_sum_le _ _
  rw [← Finset.sum_filter_add_sum_filter_not R (fun g => g 1 0 = 0)] at h2
  have w994390 : 0 ≤ S1 ^ 2 := sq_nonneg _
  have w467514 : 0 ≤ (log p)⁻¹ := inv_nonneg.2 w445726.le
  have hT : ∑ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
    have hcard : (R.filter fun g => g 1 0 = 0).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (w837622 w729210 hc haJ w841186 ha0 w055743)
      intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      obtain ⟨w469849, h1, h2⟩ := w142592 g hg.1
      exact ⟨w469849, hg.2, h1, h2⟩
    have hbound : ∀ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ (log p)⁻¹ * S1 ^ 2 := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨w469849, hg1, w508659⟩ := w142592 g hg.1
      exact w351038 g w469849 hg.2 hg1 w508659
    calc _ ≤ (R.filter fun g => g 1 0 = 0).card • ((log p)⁻¹ * S1 ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg w467514 w994390)
  have hK : ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ 1 / log p * S1 ^ 2 := by
    by_cases hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤
          e * (((w498028 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have hA : 0 ≤ ((w498028 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p := by positivity
        have h := hKr g hg.2 _ (Real.sqrt_nonneg (((w498028 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p))
          fun c c' => by
          have hll :
              0 ≤ w760462 (w558251 (p := p) c τ) * w760462 (w558251 (p := p) c' τ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          calc _ ≤ √(((w498028 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
                (w760462 (w558251 (p := p) c τ) *
                  w760462 (w558251 (p := p) c' τ)) ^ 2) :=
                Real.le_sqrt_of_sq_le (by
                  rw [mul_pow (w760462 _)]
                  exact w688497 hW hU hρ (hpf ()) hτ hyp g c c')
            _ = _ := by rw [Real.sqrt_mul hA, Real.sqrt_sq hll]
        rw [Real.sq_sqrt hA] at h
        exact h
      calc _ ≤ ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0),
            e * (((w498028 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := Finset.sum_le_sum hbound
        _ ≤ ∑ g ∈ N, e * (((w498028 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => by positivity
          intro g hg
          exact (w142592 g (Finset.mem_filter.1 hg).1).1
        _ = e * ((∑ g ∈ N, (w498028 τ.im g : ℝ) + N.card * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ e * ((10 ^ 11 * p * log p ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          gcongr
          · exact w931615 w460165 (hpf ()) hc haJ w841186 ha0 w055743 hy hyp
          · exact_mod_cast w720714 w729210 hc haJ w841186 ha0 w055743
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (w800715 hyp) w994390
    · push Not at hyp
      have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ e ^ 3 * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have h := hKr g hg.2 e he0 (w733795 g hg.2)
        calc _ ≤ _ := h
          _ = _ := by ring
      have hcard : ((R.filter fun g => ¬ g 1 0 = 0).card : ℝ) ≤ 2 * p := by
        have := (Finset.card_le_card (s := R.filter fun g => ¬ g 1 0 = 0) (t := N)
          (fun g hg => (w142592 g (Finset.mem_filter.1 hg).1).1)).trans
          (w720714 w729210 hc haJ w841186 ha0 w055743)
        exact_mod_cast this
      calc _ ≤ (R.filter fun g => ¬ g 1 0 = 0).card • (e ^ 3 * S1 ^ 2) :=
            Finset.sum_le_card_nsmul _ _ _ hbound
        _ ≤ 2 * p * (e ^ 3 * S1 ^ 2) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg he0 3) w994390)
        _ = 2 * p * e ^ 3 * S1 ^ 2 := by ring
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (w539582 hyp) w994390
  have hfin : 2 * D ≤ 5 / log p * S1 ^ 2 := by
    have h3 : 2 * (p : ℝ)⁻¹ * S1 ^ 2 ≤ 1 / log p * S1 ^ 2 := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h2p w994390
    have h4 : 2 * ((log p)⁻¹ * S1 ^ 2) = 2 * (1 / log p * S1 ^ 2) := by rw [one_div]
    have h5 : 5 / log p * S1 ^ 2 = 5 * (1 / log p * S1 ^ 2) := by ring
    nlinarith
  have w911673 : 5 / log p * S1 ^ 2 ≤ 5 / log p * (48 ^ 3 * D) :=
    mul_le_mul_of_nonneg_left w432367 (div_nonneg (by norm_num) w445726.le)
  have h7 : 5 / log p * (48 ^ 3 * D) < 2 * D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ w445726]
    have : (5 : ℝ) * 48 ^ 3 < 2 * 2 ^ 150 := by norm_num
    nlinarith
  linarith


theorem w707482 : w292920 :=
  w501236 w618080 w020876

end w387988
