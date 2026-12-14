module
public import P.M70309

public section

namespace w439130.V.w618655.v633830
open w351061 NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private theorem w693919 (hG : w767388 G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem w016201 (hG : w767388 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := w693919 hG b; omega).trans (ih _)

private theorem w496146 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (w016201 hG m b'))

private theorem w967015 {G' : ℕ → ℕ} (w513829 : v383889 1 G G') {n b : ℕ} (hn : n ≤ 2 * b + 2) :
    G^[n] b ≤ G' b := by
  have w832365 : G^[1] b ≤ G^[99] b := w496146 w513829.1 (by norm_num) le_rfl
  have h1 : 2 * b + 2 ≤ G^[1] b := w693919 w513829.1 b
  exact (w496146 w513829.1 (hn.trans (h1.trans w832365)) le_rfl).trans (w513829.2 b)

private theorem w586498 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w666759 {σ : Type} {S : v750023 σ} {g g' : ℕ} (h : g ≤ g') (hS : S.v074912 g) :
    S.v074912 g' :=
  ⟨hS.1.trans h, fun j => w586498 h (hS.2.1 j), fun i => w586498 h (hS.2.2 i)⟩

private theorem w211533 {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (hE : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hE
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w197216 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g g' : ℕ} (h : g ≤ g') (hV : w899219 g x v) :
    w899219 g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hlt⟩
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · exact Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w193757 {R r h s : ℝ} (hR : 1 ≤ R * r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hs : R * h ≤ s) : h ≤ r * s :=
  calc h ≤ R * r * h := le_mul_of_one_le_left hh hR
    _ = r * (R * h) := by ring
    _ ≤ r * s := mul_le_mul_of_nonneg_left hs hr

theorem w844262 : w631128 := by
  intro G G' w513829 next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c w674493 w552858 hV hdisc hc
  have hG := w513829.1
  have w220706 : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hgg' : g ≤ g' := by omega
  have w579870 : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have w599816 : 1 ≤ (G' g' : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (w016201 hG 1 g').trans (w967015 w513829 (by omega))) hr0.le)
  have w536946 : ∀ y : F, (G' g' : ℝ) * ht y ≤ ∑ l, ht (x l) → ht y ≤ r * ∑ l, ht (x l) :=
    fun y hy => w193757 w599816 hr0.le (w552000 y) hy
  have w424931 : G (G^[2 * g + 1] g') ≤ G' g' := by
    rw [← Function.iterate_succ_apply' G]
    exact w967015 w513829 (by omega)
  have w146890 : ((G (G^[2 * g + 1] g') : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast w424931
  have hfin : ∀ k ≤ g, G^[2 * k] g + finrank ℚ F ≤ G^[2 * g + 1] g' := by
    intro k hk
    have h1 : G^[2 * k] g ≤ G^[2 * g] g' := w496146 hG (by omega) hgg'
    have h2 : g' ≤ G^[2 * g] g' := w016201 hG _ _
    have h3 := w693919 hG (G^[2 * g] g')
    rw [Function.iterate_succ_apply']
    omega
  have hr₁ : 1 ≤ ((G^[2 * g + 1] g' : ℕ) : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w016201 hG _ g') hr0.le)
  have round : ∀ k (S : v750023 σ) (c : S.γ → F), k ≤ g → S.v074912 (G^[2 * k] g) →
      S.w588642 c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      (w536890 (G' g) (x ∘ .inl) ∨ ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G' g) ∧
          S'.w588642 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card) ∨
        ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G^[2 * (k + 1)] g) ∧ S'.w588642 c' (x ∘ .inl) ∧
          (∀ j, (G' g' : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
    intro k S c hk hS w552858 hc
    have hgk : g ≤ G^[2 * k] g := w016201 hG _ _
    have w654377 : G^[2 * k] g ≤ G (G^[2 * k] g) := w016201 hG 1 _
    have w450802 : G (G^[2 * k] g) ≤ G' g := by
      rw [← Function.iterate_succ_apply' G]
      exact w967015 w513829 (by omega)
    have w587563 : G (G (G^[2 * k] g)) = G^[2 * (k + 1)] g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have w776397 : G^[2 * (k + 1)] g ≤ G' g := w967015 w513829 (by omega)
    have hnext := next (G (G^[2 * k] g)) σ F S c (x ∘ .inl) (w220706.trans (hgk.trans w654377))
      (w666759 w654377 hS) w552858
    rcases step (G^[2 * k] g) σ ν ρ S (hcard.trans hgk) (fun i => w586498 hgk (hρ i)) hS F
        (G^[2 * g + 1] g') r (hfin k hk) hr₁ x v c w674493 w552858 (w197216 hgk hV)
        ((mul_le_mul_of_nonneg_right w146890 w579870).trans hdisc)
        (fun j => (mul_le_mul_of_nonneg_right w146890 (w552000 _)).trans (hc j)) with
      hx | hx | hx
    · exact Or.inl (Or.inl (w211533 w450802 hx))
    · obtain ⟨S', c', hS', w336201, hc', hT | ⟨hT, hU⟩⟩ := hnext.1 hx
      · refine Or.inl (Or.inr ⟨S', c', w666759 (w587563 ▸ w776397) hS', w336201, fun j' => ?_, hT⟩)
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact w536946 _ (hc j)
      · refine Or.inr ⟨S', c', w587563 ▸ hS', w336201, fun j' => ?_, hT, hU⟩
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact hc j
    · obtain ⟨S', c', hS', w336201, hc', hT⟩ := hnext.2 _ hx
      refine Or.inl (Or.inr ⟨S', c', w666759 (w587563 ▸ w776397) hS', w336201, fun j' => ?_, hT⟩)
      rcases hc' j' with ⟨j, hj⟩ | hj
      · rw [hj]
        exact w536946 _ (hc j)
      · exact hj
  have key : ∀ m k (S : v750023 σ) (c : S.γ → F), S.U.card ≤ m → k + m ≤ g →
      S.v074912 (G^[2 * k] g) → S.w588642 c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      w536890 (G' g) (x ∘ .inl) ∨ ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G' g) ∧
        S'.w588642 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro m
    induction m with
    | zero =>
      intro k S c hU hk hS w552858 hc
      rcases round k S c (by omega) hS w552858 hc with h | ⟨_, _, _, _, _, _, hU'⟩
      · exact h
      · omega
    | succ m ih =>
      intro k S c hU hk hS w552858 hc
      rcases round k S c (by omega) hS w552858 hc with h | ⟨S', c', hS', w336201, hc', hT, hU'⟩
      · exact h
      · rw [← hT]
        exact ih (k + 1) S' c' (by omega) (by omega) hS' w336201 hc'
  have hU : S.U.card ≤ g := (Finset.card_le_univ _).trans hS.1
  exact key _ 0 S c le_rfl (by omega) (by simpa using hS) w552858 hc

end w439130.V.w618655.v633830
