module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M01917
public import P.M54249

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem w095547 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {g : σ → ℕ → ℝ → ℝ≥0} {w219439 : ℝ} (w285842 : 1 ≤ w219439) (w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, w081091 sc.n (p α) (p α) ≤ w219439 ^ 2) (hgg : ∀ α, w081091 sc.n (g α) (g α) ≤ w219439 ^ 2)
    (y : w889322 w (∀ α, ZMod (q α))) (h : w974681 sc p y lo U δ)
    (hy : ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → w225675 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (w939316 : ∀ α, w.w514595 sc (Q α) (p α)) (w187497 : ∀ α, w.w514595 sc (Q α) (g α))
    {ζ : ∀ α, w551197 w sc (q α) (g α)} (hζ : ∀ α, w464626 (ζ α)) {X : w131897 → ∀ α, ZMod (q α)} (hX : w369767 X) :
    ∑ α, w081091 sc.n (p α) (g α) - 10 * (δ + w729643 sc) * Fintype.card σ * w219439 ≤
      w530770 (y.Y X) ((w889322.v361912 fun α => (ζ α).tow889322).Y X) := by
  classical
  have hle := h Q hQ hQl w939316
  have key := w878325 hT hσ w285842 w682156 hgp hgg w939316 y hy hle hQ w869645 w187497 hζ hX
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he : v670591 sc 1 ≤ w729643 sc := by
    unfold w729643 v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hc0 : 0 ≤ w729643 sc := by
    unfold w729643 v670591
    exact Real.rpow_nonneg (by linarith) _
  have w681963 : v670591 sc 1 ≤ 10 * w729643 sc * w219439 := by nlinarith
  have hcard : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h2 : v670591 sc 1 * Fintype.card σ ≤ 10 * w729643 sc * w219439 * Fintype.card σ :=
    mul_le_mul_of_nonneg_right w681963 hcard
  nlinarith

theorem w670113 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {w219439 : ℝ} (w285842 : 1 ≤ w219439) (w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, w081091 sc.n (p α) (p α) ≤ w219439 ^ 2)
    (y : w889322 w (∀ α, ZMod (q α))) (h : w974681 sc p y lo U δ)
    (hy : ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → w225675 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (w400071 : e₀ ≤ sc.T ^ (1 / 4 : ℝ))
    (hn : ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X →
      w225675 (y.Y X) ≤ √(∑ α, w081091 sc.n (p α) (p α)) + e₀)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (w939316 : ∀ α, w.w514595 sc (Q α) (p α)) {ζ : ∀ α, w551197 w sc (q α) (p α)} (hζ : ∀ α, w464626 (ζ α)) :
    w623087 y (w889322.v361912 fun α => (ζ α).tow889322)
      √(2 * e₀ * √(∑ α, w081091 sc.n (p α) (p α)) + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + w729643 sc) * Fintype.card σ * w219439) := by
  classical
  intro X hX
  have hip := w095547 hT hσ w285842 w682156 hgp hgp y h hy hQ hQl w869645 w939316 w939316 hζ hX
  have w327966 := (w834876 (E := fun α ω => X ω α)).1 hX
  have mZ : ∀ α, (ζ α).Y (fun o => X o α) ∈ w816920 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (w327966.1 α), (ζ α).mean _ (w327966.1 α)⟩
  have P : w225675 ((w889322.v361912 fun α => (ζ α).tow889322).Y X) ^ 2 =
      ∑ α, w225675 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w662499.w448256 w327966.2 mZ mZ
  have w038678 : ∀ α, w225675 ((ζ α).Y fun o => X o α) ^ 2 ≤ w081091 sc.n (p α) (p α) + 1 / sc.T :=
    fun α => by linarith [(abs_le.1 ((hζ α).w803044 _ (w327966.1 α))).2]
  have hsum : w225675 ((w889322.v361912 fun α => (ζ α).tow889322).Y X) ^ 2 ≤
      ∑ α, w081091 sc.n (p α) (p α) + Fintype.card σ / sc.T := by
    rw [P]
    refine (Finset.sum_le_sum fun α _ => w038678 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have w736210 : 0 ≤ ∑ α, w081091 sc.n (p α) (p α) := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  set G := ∑ α, w081091 sc.n (p α) (p α) with hG
  have hs : √G ^ 2 = G := Real.sq_sqrt w736210
  have hs0 : 0 ≤ √G := Real.sqrt_nonneg G
  have hny := hn X hX
  have hy0 := w603083 (y.Y X)
  have w989767 : w225675 (y.Y X) ^ 2 ≤ G + 2 * e₀ * √G + e₀ ^ 2 := by nlinarith
  have hd := v758105 (y.Y X) ((w889322.v361912 fun α => (ζ α).tow889322).Y X)
  have w469865 : dist (y.Y X) ((w889322.v361912 fun α => (ζ α).tow889322).Y X) ^ 2 ≤
      2 * e₀ * √G + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + w729643 sc) * Fintype.card σ * w219439 := by
    rw [hd]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt w469865)

end w920300.w648824
