module

public import P.M51188
public import P.M48366
public import P.M26371
public import P.M76403
public import P.M67785
public import P.M63204
public import P.M00916
public import P.M88786

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w712366

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w547256 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} (h : ∀ X, y.Y X = y'.Y X) : y = y' := by
  obtain ⟨Y, _, _, _⟩ := y
  obtain ⟨Y', _, _, _⟩ := y'
  obtain rfl : Y = Y' := funext h
  rfl

theorem w694325 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : w561867 Pl w776805 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] (hT : w648824.w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {v : ℤ} (w573381 : 0 ≤ v)
    (w008990 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    (w686030 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q₀ α) (st α)) (y : w889322 w (Box q)) {d : ℝ}
    (h : Le w961946 (w889322.v361912 fun α => (J α).tow223076.tow889322) y d) :
    Le w961946 (v663963 (e.w381272 v) (e.w259327 v) (w889322.v361912 fun α => (J α).tow223076.tow889322))
      (e.v049779 v y) (d + w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  set P : w889322 w (Box q) := w062687 1 (e.w602819 v) v665726 with hP
  set u : w889322 w (Box q) := v663963 (e.w381272 v) (e.w259327 v) y with hu
  have w831488 : e.v049779 v y = add u P := w547256 fun X => by
    change u.Y X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => e.w602819 v (X o)) =
      u.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => e.w602819 v (X o)))
    rw [w261869]
  have hL2 : e.v049779 v y = add P u := by
    rw [w831488]
    exact w547256 fun X => w661912 _ _
  have h1 := v455543 (w854150 (w522502 h (e.w381272 (q := Q₀) v)) (e.w259327 (q := q) v)) P
  rw [← w831488] at h1
  have h2 := v455543 (w522502 (w143617 e w573381 w008990 w686030 J) (e.w381272 (q := Q₀) v)) u
  rw [← hL2] at h2
  have h3 := w172352 h1 h2
  set τ' : ℝ := ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) with hτ'
  have hcard : ((Finset.univ.filter fun p : Box Q₀ × Box q => w961946 p.1 p.2 ≠
      (e.w381272 v).symm (w959809 e v (e.w381272 v ((e.w381272 v).symm
        (w961946 (e.w381272 v p.1) (e.w381272 v p.2)))) p.2)).card : ℝ) ≤
      τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by
    have hsub : (Finset.univ.filter fun p : Box Q₀ × Box q => w961946 p.1 p.2 ≠
        (e.w381272 v).symm (w959809 e v (e.w381272 v ((e.w381272 v).symm
          (w961946 (e.w381272 v p.1) (e.w381272 v p.2)))) p.2)) ⊆
        Finset.univ.biUnion fun π => Finset.univ.filter fun p : Box Q₀ × Box q =>
          Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
      by_contra hno
      push Not at hno
      apply hp
      rw [Equiv.apply_symm_apply, ← w667741 e v p.1 p.2 hno, Equiv.symm_apply_apply]
    calc ((Finset.univ.filter fun p : Box Q₀ × Box q => w961946 p.1 p.2 ≠
        (e.w381272 v).symm (w959809 e v (e.w381272 v ((e.w381272 v).symm
          (w961946 (e.w381272 v p.1) (e.w381272 v p.2)))) p.2)).card : ℝ)
        ≤ ∑ π, ((Finset.univ.filter fun p : Box Q₀ × Box q =>
            Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) * (Fintype.card (Box Q₀) * Fintype.card (Box q)) :=
          Finset.sum_le_sum fun π _ => w043525 (e.lo π)
      _ = τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by rw [hτ', Finset.sum_mul]
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h5 : Function.Injective e.up := fun π π' h5 => by
      have w911673 := e.injective h5
      simp only [Sum.inl.injEq, Prod.mk.injEq] at w911673
      exact w911673.1
    exact_mod_cast Fintype.card_le_of_injective _ h5
  have w551961 : 0 ≤ τ' := Finset.sum_nonneg fun π _ => by positivity
  have w826105 : τ' ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := by
    have h5 : ∀ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) ≤ (sc.T ^ 10)⁻¹ := fun π => by
      have hQ : (0 : ℝ) < Q₀ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [div_le_iff₀ hQ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact w686030 (e.lo π)
    calc τ' ≤ ∑ w423293 : Pl, (sc.T ^ 10)⁻¹ := Finset.sum_le_sum fun π _ => h5 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hPl (by positivity)
  have hτ1 : τ' ≤ 1 := by
    have h5 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T ^ 10 := by norm_cast
    have w911673 : (Fintype.card σ : ℝ) * (sc.T ^ 10)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    linarith
  set S : ℝ := ∑ α, Real.log (Q₀ α) with w677583
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
  have hS : S ≤ Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by
    calc S ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => w002768 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM := w892367 (e.w259327 (q := Q₀) v) (w648824.w992261 hT hσ w002768 J le_rfl)
  refine w879698 (w629013 (act' := fun a d => w961946 a d) h3
    (fun d => (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q₀ α))).bijective) w551961 hτ1 (by convert hcard) hM) ?_
  exact w736569 hT.1 sc.w126749.le hT.2.2 sc.w282656.le sc.w840497 hσ w551961 w826105 hS0 hS

end w920300.w502244.w712366
