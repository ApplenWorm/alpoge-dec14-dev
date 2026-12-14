module
public import P.M79348
public import P.M78252

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix w095931

namespace w095931

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem w889351 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ w121485 A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)

theorem w038455 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ w121485 A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

theorem w268229 {A : w911996 K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : w226327 A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ v347674 x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

theorem w203737 (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : w226327 A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, w781088 (w293657 A b w) (fun l => w885949 w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ w502884 A a ∧ g l - x l ∈ w445835 x l.val ∧
      ∀ w i, ‖(w293657 A b w *ᵥ w885949 w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have w740422 : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact w038455 A b _
  have w908846 : ∀ w r l, ‖(w293657 A b w *ᵥ w885949 w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [w242172, (hx.2 l).2.1]; exact w889351 A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have w094685 : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ w502884 A a ∧ G l - x l ∈ w445835 x l.val ∧
      ∀ w i, ‖(w293657 A b w *ᵥ w885949 w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have w050337 : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (w293657 A b w *ᵥ
            (w885949 w (x J) + ∑ l, τ l • w885949 w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(w293657 A b w *ᵥ (w885949 w (x J) + ∑ l, τ l • w885949 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, w800715, w700477⟩ := w079990 (w993530 A b w (hA w))
          (w176102 hx.1 w) (hπ w) J (w740422 J) (fun r => w908846 w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then w885949 w (G l) else w885949 w (x l) := ⟨_, fun _ => rfl⟩
        have w631905 : ∀ l : Fin n,
            Y l - w885949 w (x l) ∈ w956882 (fun l => w885949 w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, w846707, ht⟩ := (hG l hl).2.1
            rw [← w291529, ht, w347842]
            exact w194801 _ _ fun i hi => by rw [w846707 i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, w551961, hτ⟩ :=
          w536390 (w145069 _ Y w631905 j hu)
        have w115762 : ∑ l, τ l • Y l = ∑ l, τ l • w885949 w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [w551961 l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, w551961, ?_, ?_⟩
        · rw [← w115762, ← hτ]; exact w800715
        · rw [← w115762, ← hτ]; exact w700477
      choose τ w551961 w909200 w397646 using w050337
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have w039798 : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint w682475 using fun l => hcov (ξ l) (w039798 l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have w695833 : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have w782775 : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have w337904 : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact w682475 l w
        · have w218222 : ξ l w = 0 := by
            rw [hξ, w551961 w l (not_lt.mp hl)]; simp
          rw [w782775 l (not_lt.mp hl), w218222, map_zero, sub_zero, norm_zero]; exact hE
      have w462811 : ∀ l : Fin n, l.val < j → G l ∈ w445835 x j := fun l hl => by
        have h1 := w637083 (show l.val + 1 ≤ j by omega) (w799780 x l)
        have h2 := w637083 (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using w366375 h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have w734549 : g ∈ w502884 A a := by
        refine w054916 (hx.2 J).1 (w872080 _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact w046310 (w695833 l) (hG l hl).1
        · rw [w782775 l (not_lt.mp hl), zero_smul]; exact w408374 A a
      have w788585 : g - x J ∈ w445835 x j := by
        rw [hg, add_sub_cancel_left]
        refine w852623 _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact w562263 (w695833 l) (w462811 l hl)
        · rw [w782775 l (not_lt.mp hl), zero_smul]; exact w481530 x j
      have w906147 : ∀ w i, ‖(w293657 A b w *ᵥ w885949 w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := w293657 A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (w740422 i) (w740422 J)
        obtain ⟨B, w332491⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [w332491]; positivity
        have hy : ‖(M *ᵥ (w885949 w (x J) + ∑ l, ξ l w • w885949 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (w885949 w (x J) + ∑ l, ξ l w • w885949 w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (w885949 w (x J) + ∑ l, τ w l • w885949 w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have w795422 := w925217 (M := M) (Y := w885949 w (x J))
                (V := fun l => w885949 w (G l)) (τ w) (w447212 A b hw)
                (fun k => w916032 hw _) (fun l k => w916032 hw _) (π w i)
              beta_reduce at w795422
              rw [w795422, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [w909200 w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              w268229 hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact w397646 w i
        have hsplit : w885949 w g = (w885949 w (x J) + ∑ l, ξ l w • w885949 w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • w885949 w (G l) := by
          rw [hg, w527782, w347842]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have w032394 : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ w885949 w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (w337904 l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← w332491]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (w268229 hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [w782775 l (not_lt.mp hl), map_zero, zero_sub, hξ, w551961 w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (w885949 w (x J) + ∑ l, ξ l w • w885949 w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ w885949 w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => w032394 l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [w332491]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ w094685)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [w332491, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases w308795 : l = J
      · subst w308795
        rw [Function.update_self]
        exact ⟨w734549, w788585, w906147⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => w308795 (Fin.ext h)
          omega
        rw [Function.update_of_ne w308795]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (w740422 i) (w740422 l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w094685 (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

end w095931

namespace w095931

theorem w678574 (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

theorem w157198 (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (w326984 C n R d * w111614 K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (w678574 K)
  have hs1 : 1 ≤ w111614 K h₁ := by unfold w111614; linarith
  have w344415 : 1 + Real.log |(discr K : ℝ)| ≤ w111614 K h₁ := by unfold w111614; linarith
  obtain ⟨D, w134855⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← w134855] at hD w344415 ⊢
  obtain ⟨E, w730890⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← w730890]
  have w400209 : 1 ≤ E := by rw [w730890]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← w730890]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [w326984]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * w111614 K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * w111614 K h₁ :=
        mul_le_mul_of_nonneg_left w344415 (by positivity)
      nlinarith [a1, a2]

end w095931

theorem w425562 {C : ℕ → ℕ} (hP : w914830) (hC : w864841 C) :
    w440173 (w326984 C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T w254510 w461042 hF a b x lam hx
  have hA : ∀ w, IsUnit ((w911996.w539137 L T w254510 w461042).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (w293657 (w911996.w539137 L T w254510 w461042) b w) (fun l => w885949 w (x l))
  obtain ⟨g, hg⟩ := w203737 (w911996.w539137 L T w254510 w461042) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, w846707, w136205⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => w846707 i (Fin.le_def.mp hi), by rw [← w136205]; abel⟩
  · rw [← w242172]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact w157198 C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact w038455 _ _ _
    · rw [(hx.2 j).2.1]; exact w038455 _ _ _

end w439130.v447140.v804606
