module
public import P.M29671
public import P.M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

variable {w : w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J w669983 w535563 lo U w948122 w534851 w835165 w089193 w227138 w943703 w682902 w396146 w797563 w418186 w552644 w947478 w662103 w681037 w517557 w256125 w293008 w575927 : ℝ}

theorem w771948 (L : List ℕ) (e : ℕ → ℕ) (s : ℕ) : e s ≤ L.foldl v978183 e s := by
  induction L generalizing e with
  | nil => exact le_rfl
  | cons S L ih =>
    refine le_trans ?_ (ih (v978183 e S))
    simp only [v978183, Function.update_apply]
    split_ifs with hs
    · subst hs; omega
    · exact le_rfl

omit [DecidableEq Λ] in
theorem w006527 (hη : 0 ≤ η) (s : ℕ) : 0 ≤ w807021 η m f s := by
  unfold w807021 w189047.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  nlinarith

omit [DecidableEq Λ] in
theorem w160133 (hη : 0 ≤ η) {s s' : ℕ} (hs : s ≤ s') : w807021 η m f s ≤ w807021 η m f s' := by
  unfold w807021 w189047.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  unfold w189047.w225257
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (by omega)).elim
  · simp
  · exact le_rfl

theorem w395948 {e₀ e e' : ℕ → ℕ} {A₀ A A' : ℝ≥0} {D₀ R₀ w737203 ε₀ D R o ε D' R' o' ε' Uc U U' : ℝ}
    {g g' : ℝ → ℝ} (st : w189929 w sc h η m f e₀ A₀ D₀ R₀ w737203 ε₀)
    (H : ∃ st' : w189929 w sc h η m f e A D R o ε, ∀ δ : ℝ,
      w648824.w974681 sc (w858600 h η (w773381 A₀ (w323308 m f))) st.y lo Uc δ →
        w648824.w974681 sc (w858600 h η (w773381 A (w323308 m f))) st'.y lo U (g δ))
    (he : e = e') (hA : A = A') (hD : D ≤ D') (hR : R = R') (ho : o = o') (hε : ε = ε') (hU : U' ≤ U)
    (hg : ∀ δ, g δ = g' δ) :
    ∃ st' : w189929 w sc h η m f e' A' D' R' o' ε', ∀ δ : ℝ,
      w648824.w974681 sc (w858600 h η (w773381 A₀ (w323308 m f))) st.y lo Uc δ →
        w648824.w974681 sc (w858600 h η (w773381 A' (w323308 m f))) st'.y lo U' (g' δ) := by
  subst he hA hR ho hε
  obtain ⟨st', hst'⟩ := H
  refine ⟨{ st' with rat := w975957 st'.rat le_rfl hD le_rfl }, fun δ hδ => ?_⟩
  rw [← hg δ]
  intro Q _ hQ w463900 J
  exact hst' δ hδ Q hQ (fun α => ⟨(w463900 α).1, (w463900 α).2.trans hU⟩) J

theorem w905999 (w966771 : w835935 w sc h η m f θ Hn J w669983 w535563 lo U w948122 w534851 w835165 w089193 w227138 w943703 w682902 w396146 w797563 w418186 w293008)
    (w053091 : w402824 w sc h η m f w669983 w535563 lo U w948122 w534851 w835165 w552644 w947478 w662103 w681037 w517557 w256125 w575927)
    (hh : 0 ≤ h) (hη : 0 < η) {G : ℕ} (hG : 2 * Hn * J ≤ (2 : ℝ) ^ G) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {L : List ℕ} (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m)
    (hV : w291914 G e L)
    (w080981 : ∀ α ≤ m, w669983 + 1 ≤ e α ∧ ((L.foldl v978183 e α : ℕ) : ℝ) + 2 ≤ w535563) {A : ℝ≥0}
    (hA : 1 / 2 + 2 * L.sum * (θ : ℝ) ≤ A) (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((L.foldl v978183 e s : ℕ) - e s : ℝ) +
        w807021 η m f m) + L.sum * w227138 + L.length * w552644 ≤ w948122)
    (hR : R + L.sum * w943703 + L.length * w947478 ≤ w534851) (w116903 : 0 ≤ o) (ho : o + L.sum * w682902 + L.length * w662103 ≤ w835165)
    (hε0 : 0 ≤ ε) (hε : ε + L.sum * w396146 + L.length * w681037 ≤ w089193) (w243701 : 0 ≤ w227138) (w274860 : 0 ≤ w552644)
    (w138854 : 0 ≤ w682902) (w798630 : 0 ≤ w662103) (w763817 : 0 ≤ w396146) (w371688 : 0 ≤ w681037) (hKr : 0 ≤ w943703) (w130580 : 0 ≤ w947478)
    (hUc : Uc ≤ U) (hU : w535563 * Real.log 2 + w293008 + w575927 + (L.sum * w797563 + L.length * w517557) ≤ Uc) (hKu : 0 ≤ w797563)
    (w438755 : 0 ≤ w517557) (w675875 : 0 ≤ w293008) (w141186 : 0 ≤ w575927) (st : w189929 w sc h η m f e A D R o ε) :
    ∃ st' : w189929 w sc h η m f (L.foldl v978183 e) (A - 2 * L.sum * θ)
        (D + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((L.foldl v978183 e s : ℕ) - e s : ℝ) +
          L.sum * w227138 + L.length * w552644)
        (R + L.sum * w943703 + L.length * w947478) (o + L.sum * w682902 + L.length * w662103) (ε + L.sum * w396146 + L.length * w681037),
      ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w773381 A (w323308 m f))) st.y lo Uc δ →
        w648824.w974681 sc (w858600 h η (w773381 (A - 2 * L.sum * θ) (w323308 m f))) st'.y lo
          (Uc - (L.sum * w797563 + L.length * w517557)) (δ + L.sum * w418186 + L.length * w256125) := by
  have w463900 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hW : ∀ s, 0 ≤ h * w807021 η m f s := fun s => mul_nonneg hh (w006527 hη.le s)
  induction L generalizing e A D R o ε Uc with
  | nil =>
    refine w395948 (g := fun δ => δ) st ⟨st, fun δ hδ => hδ⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro δ; simp
  | cons S L ih =>
    have hS := hL S List.mem_cons_self
    have w788170 : ∀ S' ∈ L, 1 ≤ S' ∧ S' ≤ m := fun S' hS' => hL S' (List.mem_cons_of_mem S hS')
    obtain ⟨hg, hV'⟩ := hV
    have hsum : (((S :: L).sum : ℕ) : ℝ) = S + L.sum := by simp
    have hlen : (((S :: L).length : ℕ) : ℝ) = L.length + 1 := by simp
    have hc : ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((v978183 e S s : ℕ) - e s : ℝ) = w807021 η m f S := by
      rw [Finset.sum_eq_single S]
      · simp [v978183]
      · intro b _ hb
        simp [v978183, Function.update_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    have hsplit : ∑ s ∈ Finset.range (m + 1), w807021 η m f s * (((S :: L).foldl v978183 e s : ℕ) - e s : ℝ) =
        w807021 η m f S + ∑ s ∈ Finset.range (m + 1),
          w807021 η m f s * ((L.foldl v978183 (v978183 e S) s : ℕ) - v978183 e S s : ℝ) := by
      rw [List.foldl_cons, ← hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hT : 0 ≤ ∑ s ∈ Finset.range (m + 1),
        w807021 η m f s * ((L.foldl v978183 (v978183 e S) s : ℕ) - v978183 e S s : ℝ) := by
      refine Finset.sum_nonneg fun s _ => mul_nonneg (w006527 hη.le s) (sub_nonneg.2 ?_)
      exact_mod_cast w771948 L (v978183 e S) s
    have w944431 := mul_nonneg (mul_nonneg hh w463900) hT
    have hmono : h * w807021 η m f S * Real.log 2 ≤ h * w807021 η m f m * Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w160133 hη.le hS.2) hh) w463900
    have w112154 := mul_nonneg (mul_nonneg hh w463900) (add_nonneg hT (w006527 (m := m) (f := f) hη.le m))
    rw [hsplit] at hD
    rw [hsum, hlen] at hD hR ho hε hU
    rw [hsum] at hA
    have w068228 : (0 : ℝ) ≤ L.sum := by positivity
    have w039229 : (0 : ℝ) ≤ L.length := by positivity
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have hθ : (0 : ℝ) ≤ θ := θ.2
    have h1 := mul_nonneg w068228 w243701
    have h2 := mul_nonneg w039229 w274860
    have h3 := mul_nonneg w068228 hKr
    have h4 := mul_nonneg w039229 w130580
    have h5 := mul_nonneg w068228 w138854
    have w911673 := mul_nonneg w039229 w798630
    have h7 := mul_nonneg w068228 w763817
    have w376869 := mul_nonneg w039229 w371688
    have w004267 := mul_nonneg hS0 w243701
    have w754179 := mul_nonneg hS0 w138854
    have w299581 := mul_nonneg w068228 hKu
    have w643135 := mul_nonneg w039229 w438755
    have h13 := mul_nonneg (mul_nonneg w068228 hθ) zero_le_two
    have w428469 := mul_nonneg hS0 hKr
    have w147580 := mul_nonneg hS0 w763817
    have w306891 := mul_nonneg hS0 hKu
    have w328628 := hW S
    have w321147 := mul_nonneg w328628 w463900
    have w001722 := mul_nonneg (mul_nonneg A.coe_nonneg w328628) w463900
    have w010422 : (A : ℝ) * (h * w807021 η m f S * Real.log 2) ≤ 1 * (h * w807021 η m f S * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) w321147
    have w328243 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1) := by
      intro s hs
      calc Hn * J * (2 : ℝ) ^ (e s + 1) = 2 * Hn * J * 2 ^ e s := by rw [pow_succ]; ring
        _ ≤ 2 ^ G * 2 ^ e s := mul_le_mul_of_nonneg_right hG (by positivity)
        _ = 2 ^ (G + e s) := by rw [pow_add]
        _ ≤ 2 ^ e (s + 1) := pow_le_pow_right₀ (by norm_num) (by have := hg s hs; omega)
    have w730571 : ∀ α ≤ m, w669983 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ w535563 := by
      intro α hα
      refine ⟨(w080981 α hα).1, le_trans ?_ (w080981 α hα).2⟩
      have : e α ≤ (S :: L).foldl v978183 e α := w771948 _ e α
      have : (e α : ℝ) ≤ ((S :: L).foldl v978183 e α : ℕ) := by exact_mod_cast this
      linarith
    have hAC : 1 / 2 + 2 * S * (θ : ℝ) ≤ A := by linarith
    obtain ⟨w084595, w508644⟩ := w396594 w966771 w053091 hh hη.le he0 hS.1 hS.2 w328243 w730571 hAC hA1 hD0 (by linarith)
      (by linarith) w116903 (by linarith) hε0 (by linarith) w138854 w763817 w243701 w274860 hKr w130580 w798630 hUc (by linarith) hKu w438755 w675875 w141186 st
    have hle : (2 * S * θ : ℝ≥0) ≤ A := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have w888057 : (((A - 2 * S * θ : ℝ≥0)) : ℝ) = A - 2 * S * θ := by
      rw [NNReal.coe_sub hle]; push_cast; ring
    obtain ⟨w783067, w216564⟩ := ih (e := v978183 e S) (A := A - 2 * S * θ) (Uc := Uc - S * w797563 - w517557) (he0 := le_trans he0 (by exact_mod_cast w771948 [S] e 0)) (hL := w788170) (hV := hV')
      (w080981 := fun α hα => ⟨le_trans (w730571 α hα).1 (by exact_mod_cast w771948 [S] e α),
        (w080981 α hα).2⟩)
      (hA := by rw [w888057]; linarith) (hA1 := tsub_le_self.trans hA1) (hD0 := by linarith)
      (hD := by linarith) (hR := by linarith) (w116903 := by linarith) (ho := by linarith)
      (hε0 := by linarith) (hε := by linarith) (hUc := by linarith) (hU := by linarith) (st := w084595)
    refine w395948 (g := fun δ => δ + S * w418186 + w256125 + L.sum * w418186 + L.length * w256125) st
      ⟨w783067, fun δ hδ => w216564 (δ + S * w418186 + w256125) (w508644 δ hδ)⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [tsub_tsub]
      congr 1
      push_cast [List.sum_cons]
      ring
    · rw [hsplit, hsum, hlen]; linarith
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; linarith
    · intro δ; rw [hsum, hlen]; ring



end w920300.w771498
