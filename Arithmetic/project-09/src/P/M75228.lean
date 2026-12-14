module
public import P.M55377
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v126221
open w351061 NumberField MvPolynomial w439130.V.w618655 w439130.V.w618655.Field
open Fintype (card)

private theorem w586498 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, w586498 h hb, hz⟩

private theorem w896808 {σ : Type} {S : v750023 σ} {g g' : ℕ} (h : g ≤ g') (hS : S.v074912 g) : S.v074912 g' :=
  ⟨hS.1.trans h, fun j => w586498 h (hS.2.1 j), fun i => w586498 h (hS.2.2 i)⟩

private theorem w806271 {X : w289150} {g g' : ℕ} (h : g ≤ g') (hX : X.v074912 g) : X.v074912 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => w211533 h (hX.size.1 j), fun l => w211533 h (hX.size.2.1 l),
    fun i => w211533 h (hX.size.2.2 i)⟩

private theorem w582527 {X : w289150} {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (w513829 : 0 ≤ J) (hX : X.w639170 g J) :
    X.w639170 g₁ J := by
  have hg : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) w513829
  exact ⟨fun l => (hX.1 l).trans hg, fun i => (hX.2 i).trans hg⟩

private theorem w420007 {X : w289150} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.w069332 e r) :
    X.w069332 e' r' := by
  unfold w289150.w069332 at h ⊢
  rcases h with h | ⟨H, h0, hd, hc, hz⟩
  · exact Or.inl (w211533 he h)
  · exact Or.inr ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem w488754 (x : ℚ) : 0 ≤ ht x := by unfold ht; positivity

private theorem w782187 {q e m N J s : ℝ} (hN : 0 < N) (w333736 : N ≤ J) (hs : s * N ≤ m * J)
    (hq : 0 < q) (he : 0 ≤ e) (hA : q * e * (m + 1) ≤ N) : e * (1 + s) ≤ J / q := by
  rw [le_div_iff₀ hq]
  have w513829 : 0 ≤ J := hN.le.trans w333736
  have h1 : e * (1 + s) * q * N ≤ J * N :=
    calc e * (1 + s) * q * N = q * e * (N + s * N) := by ring
      _ ≤ q * e * (J + m * J) := mul_le_mul_of_nonneg_left (add_le_add w333736 hs) (by positivity)
      _ = q * e * (m + 1) * J := by ring
      _ ≤ N * J := mul_le_mul_of_nonneg_right hA w513829
      _ = J * N := mul_comm _ _
  exact le_of_mul_le_mul_right h1 hN

private def v818318 (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[3])^[i] g

private theorem w038116 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : Monotone (v818318 G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [v818318, Function.iterate_succ_apply']
    exact hG.w016201 3 _

private theorem w181101 {G : ℕ → ℕ} (hG : w767388 G) {g i : ℕ} (d : ℕ) (hi : i ≤ g) :
    G^[99] (v818318 G g i + d) ≤ w126701 G (g + d) := by
  refine hG.w230601 (x := fun j => v818318 G g j + d) ?_ (hG.w016201 99 (g + d)) fun j _ => ?_
  · have := hG.w877084 97 (g + d)
    omega
  · simp only [v818318, Function.iterate_succ_apply']
    have h₁ : G^[3] ((G^[3])^[j] g) ≤ G^[3] ((G^[3])^[j] g + d) :=
      hG.w324033 le_rfl (Nat.le_add_right _ _)
    have h₂ : d ≤ G^[3] ((G^[3])^[j] g + d) :=
      (Nat.le_add_left _ _).trans (hG.w016201 3 _)
    exact hG.up (j := 99) (hG.v707039 h₁ h₂) (by norm_num)

theorem w125262 : w041461 := by
  intro G G' w513829 w186936 w307059 X g g' J τ _ ω S c hX hT hτ hω hS hA hgg' w214884 hc
  have hG := w513829.1
  have hJ' : ∀ b, w126701 G b ≤ G' b := fun b => by simpa using w513829.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have w632629 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans w214884.1
  have hq : ((g + d : ℕ) : ℝ) + 1 ≤ G' (g + d) := by
    have := (hG.v269580 (g + d)).trans_le ((hG.w464388 _).trans (hJ' _))
    exact_mod_cast this
  have hN : (0 : ℝ) < G' (g + d) := lt_of_lt_of_le (by positivity) hq
  have w740289 : ∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c k) ≤ J := fun k =>
    (mul_le_mul_of_nonneg_right hq (w488754 _)).trans (hc k)
  suffices key : ∀ m i (S₁ : v750023 (Fin X.s ⊕ τ)) (c₁ : S₁.γ → ℚ), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.v074912 (v818318 G g i) → w652623 X ω S₁ c₁ → S₁.T = S.T → (∀ k', ∃ k, c₁ k' = c k) →
      X.w069332 (G' g) (J / ((g + d : ℕ) + 1)) ∨ X.w631321 G ω g (G' g) J ∨
        ∃ (S' : v750023 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.v074912 (G' g) ∧ w652623 X ω S' c' ∧
          (∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by simpa using (Finset.card_le_univ S.U).trans hS.1) hS hA rfl fun k => ⟨k, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hA₁ hT₁ hc₁
  set s := v818318 G g i with w333378
  have hgs : g ≤ s := w038116 hG g (Nat.zero_le i)
  have hsg : G^[99] s ≤ G' g := by
    have := w181101 hG (g := g) (i := i) 0 (by omega)
    simpa using this.trans (hJ' g)
  set b := s + d with w749989
  have hbg : G^[99] b ≤ G' (g + d) := (w181101 hG d (by omega)).trans (hJ' _)
  have w718680 : s ≤ b := Nat.le_add_right _ _
  have hgb : g + d ≤ b := by omega
  have hnext : v818318 G g (i + 1) = G (G (G s)) := by
    simp only [v818318, w333378, Function.iterate_succ_apply']
    rfl
  have h3 : G (G (G s)) ≤ G^[3] b := hG.w324033 (i := 3) le_rfl w718680
  have w417284 : G s ≤ G' g := (hG.w324033 (i := 1) (j := 99) (by norm_num) le_rfl).trans hsg
  have w688451 : G (G s) ≤ G' g := (hG.w324033 (i := 2) (j := 99) (by norm_num) le_rfl).trans hsg
  have w626430 : G (G (G s)) ≤ G' g := (hG.w324033 (i := 3) (j := 99) (by norm_num) le_rfl).trans hsg
  have w839725 : g ≤ G s := hgs.trans (hG.v269580 s).le
  have w502249 : G (G s + (g + d)) ≤ G' (g + d) := by
    have h₁ : G s ≤ G^[1] b := hG.w324033 (i := 1) (j := 1) le_rfl w718680
    have h₂ : g + d ≤ G^[1] b := hgb.trans (hG.w016201 1 b)
    exact (hG.up (hG.v073861 (hG.v707039 h₁ h₂)) (by norm_num : 3 ≤ 99)).trans hbg
  have w595072 : card S₁.γ ≤ s := hS₁.1
  have w728137 : ((g + d : ℕ) + 1) * G (G (G s)) * (card S₁.γ + 1) ≤ G' (g + d) := by
    have hb1 : b + 1 ≤ G^[1] b := hG.v269580 b
    have h₁ : (g + d) + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₂ : card S₁.γ + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₄ : ((g + d) + 1) * G (G (G s)) ≤ G^[4] b := hG.v904578 h₁ h3
    have h₅ : card S₁.γ + 1 ≤ G^[4] b := hG.up h₂ (by norm_num)
    exact (hG.up (hG.v904578 h₄ h₅) (by norm_num : 5 ≤ 99)).trans hbg
  have hXs : X.s + card τ ≤ G (G s) := by
    have h₁ : X.s ≤ s := (le_trans (by omega) hX.card_le).trans hgs
    have h₂ : X.s + card τ ≤ G^[1] s := hG.v707039 (i := 0) h₁ (hτ.trans hgs)
    exact h₂.trans (hG.v269580 _).le
  obtain ⟨X', ε, hadj, hX', w483853, w070983, w358325⟩ :=
    w186936 X s τ ω S₁ c₁ (w806271 hgs hX) (hτ.trans hgs) hS₁ hA₁
  by_cases w845670 : X'.w069332 (G (G s)) (J / ((G s + (g + d) : ℕ) + 1))
  swap
  ·
    refine Or.inr (Or.inl ⟨X', ε, G s, hadj, w839725, w417284, hX', w582527 w839725 w632629 (w070983 g J hT hω),
      G s + (g + d), by omega, ⟨?_, fun k' => ?_⟩, w845670⟩)
    · exact (Nat.cast_le.mpr (w502249.trans le_rfl)).trans w214884.1
    · have hr : ((G (G s + (g + d)) : ℕ) : ℝ) ≤ G' (g + d) := by exact_mod_cast w502249
      rcases w483853 k' with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        exact (mul_le_mul_of_nonneg_right hr (w488754 _)).trans   (w214884.2 k)
      · obtain ⟨k₀, hk₀⟩ := hc₁ k
        rw [hk, hk₀]
        exact (mul_le_mul_of_nonneg_right hr (w488754 _)).trans   (hc k₀)
  have hnx := w307059 X (G (G s)) τ ω S₁ c₁ hXs (w896808 (hG.w016201 2 s) hS₁) hA₁
  have hsize' : ∀ S' : v750023 (Fin X.s ⊕ τ), S'.v074912 (G (G (G s))) → S'.v074912 (G' g) := fun S' h =>
    w896808 w626430 h
  rcases w358325 _ _ w845670 with hE | hR
  · rcases hnx.1 hE with hX₁ | ⟨S', c', hS', hA', hc', hT'⟩
    ·
      refine Or.inl (w420007 w688451 ?_ hX₁)
      refine w782187 hN w214884.1 (m := card S₁.γ) ?_ (by positivity) (by positivity) ?_
      · rw [Finset.sum_mul]
        calc ∑ k, ht (c₁ k) * G' (g + d) ≤ ∑ _k : S₁.γ, J := Finset.sum_le_sum fun k _ => by
              obtain ⟨k₀, hk₀⟩ := hc₁ k
              rw [hk₀, mul_comm]
              exact hc k₀
          _ = card S₁.γ * J := by simp
      · exact_mod_cast w728137
    rcases hT' with hlt | ⟨w971312, w478509⟩
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      obtain ⟨k₁, hk₁⟩ := hc' k
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      rw [hk₁, hk₀]
      exact w740289 k₀
    · refine ih S'.U.card (hm ▸ w478509) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hA' (w971312.trans hT₁) ?_
      intro k'
      obtain ⟨k₁, hk₁⟩ := hc' k'
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      exact ⟨k₀, hk₁.trans hk₀⟩
  · have w157548 : J / ((G s + (g + d) : ℕ) + 1) ≤ J / ((g + d : ℕ) + 1) :=
      div_le_div_of_nonneg_left w632629 (by positivity) (by push_cast; linarith [(Nat.cast_nonneg (G s) : (0:ℝ) ≤ _)])
    rcases hnx.2 _ hR with hX₁ | ⟨S', c', hS', hA', hc', hlt⟩
    · exact Or.inl (w420007 w688451 w157548 hX₁)
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      rcases hc' k with ⟨k₁, hk₁⟩ | hk
      · obtain ⟨k₀, hk₀⟩ := hc₁ k₁
        rw [hk₁, hk₀]
        exact w740289 k₀
      · have w190203 : (0 : ℝ) < ((g + d : ℕ) : ℝ) + 1 := by positivity
        calc ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ ((g + d :    ℕ) + 1 : ℝ) * (J / ((g + d : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_left (hk.trans w157548) w190203.le
          _ = J := by field_simp

end w439130.V.w214750.v126221
