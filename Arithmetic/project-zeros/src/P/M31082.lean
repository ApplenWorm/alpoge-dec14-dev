module

public import P.M51188
public import P.M48366
public import P.M48199
public import P.M62856
public import P.M52114
public import P.M72247

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w084382

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w929443 {w : w883580.w178017} {sc : w816080} {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (st α))
    (g : Γ → Box Q) (hg : v527728 g) {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R) :
    w790130 (v663963 g hg (w889322.v361912 fun α => (J α).tow223076.tow889322)) (R / t) (Fintype.card σ * sc.e) := by
  intro X hX
  have w393345 : w369767 fun o => g (X o) := w723595 hg X hX
  have w111153 : ∀ α, w369767 fun o => g (X o) α := w883580.w644756 (X := fun α o => g (X o) α) w393345
  choose u hu hd using fun α => (J α).tow223076.approx _ (w111153 α)
  refine ⟨w381257 Finset.univ u, ?_, ?_⟩
  · have w046396 : w032032 (w381257 Finset.univ u) (∑ _α : σ, sc.G) :=
      w134641 (r := fun x a => w032032 x a) w565168.w624076
        (fun x a y b hx hy => hx.box hy) (fun α _ => (hu α).range)
    refine w046396.mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_div_iff₀ (by exact_mod_cast ht)]
    have hσ : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  · calc dist (w381257 Finset.univ u) ((v663963 g hg (w889322.v361912 fun α => (J α).tow223076.tow889322)).Y X)
        ≤ ∑ α : σ, dist (u α) ((J α).Y fun o => g (X o) α) := w121177 _ _ _
      _ ≤ ∑ _α : σ, sc.e := Finset.sum_le_sum fun α _ => hd α
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end w920300.w502244.w084382
