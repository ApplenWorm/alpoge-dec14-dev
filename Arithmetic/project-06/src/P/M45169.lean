module
public import P.M70309
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v633830
open w351061 NumberField MvPolynomial Module

private theorem w586498 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, w586498 h hb, hz⟩

private theorem w666759 {σ : Type} {S : v750023 σ} {g g' : ℕ} (h : g ≤ g') (hS : S.v074912 g) : S.v074912 g' :=
  ⟨hS.1.trans h, fun j => w586498 h (hS.2.1 j), fun i => w586498 h (hS.2.2 i)⟩

private theorem w197216 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (w573381 : w899219 g x v) : w899219 g' x v := by
  obtain ⟨a, b, ha, hb, hs⟩ := w573381
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hs⟩
  have h0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => by positivity
  have hg : ((g : ℝ) + 1) ≤ (g' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hg) h0

private def v818318 (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[2])^[i] g

private theorem w038116 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : Monotone (v818318 G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [v818318, Function.iterate_succ_apply']
    exact hG.w016201 2 _

private theorem w886889 {G : ℕ → ℕ} (hG : w767388 G) {g i : ℕ} (hi : i ≤ g + 1) :
    G^[99] (v818318 G g i) ≤ w126701 G g := by
  have hrec : G^[99] (v818318 G g (g + 1)) ≤ w126701 G g := by
    refine hG.w230601 ?_ (hG.w016201 99 g) fun j _ => ?_
    · have := hG.w877084 97 g
      omega
    · simp only [v818318, Function.iterate_succ_apply']
      exact hG.w324033 (i := 2) (j := 99) (by norm_num) le_rfl
  exact (hG.w324033 le_rfl (w038116 hG g hi)).trans hrec

private theorem w181101 {G : ℕ → ℕ} (hG : w767388 G) {g i : ℕ} (d : ℕ) (hi : i ≤ g + 1) :
    G^[99] (v818318 G g i + d) ≤ w126701 G (g + d) := by
  have hrec : G^[99] (v818318 G g (g + 1) + d) ≤ w126701 G (g + d) := by
    refine hG.w230601 (x := fun j => v818318 G g j + d) ?_ (hG.w016201 99 (g + d)) fun j _ => ?_
    · have := hG.w877084 97 (g + d)
      omega
    · simp only [v818318, Function.iterate_succ_apply']
      have h₁ : (G^[2]) ((G^[2])^[j] g) ≤ G^[2] ((G^[2])^[j] g + d) :=
        hG.w324033 le_rfl (Nat.le_add_right _ _)
      have h₂ : d ≤ G^[2] ((G^[2])^[j] g + d) :=
        (Nat.le_add_left _ _).trans (hG.w016201 2 _)
      exact hG.up (j := 99) (hG.v707039 h₁ h₂) (by norm_num)
  exact (hG.w324033 le_rfl (Nat.add_le_add_right (w038116 hG g hi) d)).trans hrec

theorem w844262 : w631128 := by
  intro G G' w513829 next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c htan w552858 w677666 hdisc hc
  have hG := w513829.1
  have hJ' : ∀ b, w126701 G b ≤ G' b := fun b => by simpa using w513829.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hd : finrank ℚ F ≤ d := by omega
  have hr0 : 0 ≤ r := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (g + d) : (0 : ℝ) ≤ _) (le_of_lt (not_le.mp hneg))
    linarith
  have w774704 : ∀ y : F, 0 ≤ ht y := fun y => by unfold ht; positivity
  have w022392 : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => w774704 _
  have w014420 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have w240261 : ∀ i ≤ g + 1, G^[99] (v818318 G g i) ≤ G' g := fun i hi => (w886889 hG hi).trans (hJ' g)
  have w285666 : ∀ i ≤ g + 1, G (v818318 G g i + d) ≤ G' (g + d) := fun i hi =>
    (hG.w324033 (i := 1) (by norm_num) le_rfl).trans ((w181101 hG d hi).trans (hJ' _))
  have hgd : g + d ≤ G' (g + d) :=
    (hG.v269580 (g + d)).le.trans ((hG.w464388 _).trans (hJ' _))
  have w536946 : ∀ j, ht (c j) ≤ r * ∑ l, ht (x l) := fun j => by
    have hN : ((g + d : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hgd
    calc ht (c j) = 1 * ht (c j) := (one_mul _).symm
      _ ≤ ((g + d : ℕ) * r) * ht (c j) := mul_le_mul_of_nonneg_right hr (w774704 _)
      _ ≤ (G' (g + d) * r) * ht (c j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hr0) (w774704 _)
      _ = r * (G' (g + d) * ht (c j)) := by ring
      _ ≤ r * ∑ l, ht (x l) := mul_le_mul_of_nonneg_left (hc j) hr0
  suffices key : ∀ m i (S₁ : v750023 σ) (c₁ : S₁.γ → F), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.v074912 (v818318 G g i) → S₁.w588642 c₁ (x ∘ .inl) → S₁.T.card ≤ S.T.card → (∀ j', ∃ j, c₁ j' = c j) →
      w536890 (G' g) (x ∘ .inl) ∨ ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G' g) ∧ S'.w588642 c' (x ∘ .inl) ∧
        (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by have := Finset.card_le_univ S.U; have := hS.1; omega) hS w552858 le_rfl fun j => ⟨j, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ w775810 hT₁ hc₁
  have hgi : g ≤ v818318 G g i := w038116 hG g (Nat.zero_le i)
  have hi1 : i + 1 ≤ g + 1 := by omega
  have hnext : v818318 G g (i + 1) = G (G (v818318 G g i)) := by
    simp only [v818318, Function.iterate_succ_apply']
    rfl
  have w661756 : v818318 G g (i + 1) ≤ G' g :=
    (hG.w016201 99 _).trans (w240261 _ hi1)
  have w498175 : G (v818318 G g i) ≤ G' g :=
    (hG.v269580 (G (v818318 G g i))).le.trans (hnext ▸ w661756)
  have hσ : Fintype.card σ ≤ G (v818318 G g i) := by
    have := Fintype.card_sum (α := σ) (β := ν)
    have := (hG.v269580 (v818318 G g i)).le
    omega
  have w950706 : ((G (v818318 G g i + d) : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast w285666 i (by omega)
  have w424931 := step (v818318 G g i) σ ν ρ S₁ (hcard.trans hgi) (fun k => w586498 hgi (hρ k)) hS₁ F
    (v818318 G g i + d) r (by omega)
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hgi d) hr0))
    x v c₁ htan w775810 (w197216 hgi w677666)
    ((mul_le_mul_of_nonneg_right w950706 w014420).trans hdisc)
    (fun j => by
      obtain ⟨j₀, w095346⟩ := hc₁ j
      rw [w095346]
      exact (mul_le_mul_of_nonneg_right w950706 (w774704 _)).trans (hc j₀))
  have w740289 : ∀ (S' : v750023 σ) (c' : S'.γ → F), (∀ j', ∃ j, c' j' = c₁ j) →
      ∀ j, ht (c' j) ≤ r * ∑ l, ht (x l) := fun S' c' hc' j => by
    obtain ⟨j₁, hj₁⟩ := hc' j
    obtain ⟨j₀, w095346⟩ := hc₁ j₁
    rw [hj₁, w095346]
    exact w536946 j₀
  have hsize' : ∀ (S' : v750023 σ), S'.v074912 (G (G (v818318 G g i))) → S'.v074912 (G' g) := fun S' h =>
    w666759 (hnext ▸ w661756) h
  rcases w424931 with hE | hE | hR
  · exact Or.inl (w211533 w498175 hE)
  · obtain ⟨S', c', hS', w336201, hc', hT'⟩ := (next (G (v818318 G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (w666759 (hG.v269580 _).le hS₁) w775810).1 hE
    rcases hT' with hlt | ⟨w971312, w478509⟩
    · exact Or.inr ⟨S', c', hsize' S' hS', w336201, w740289 S' c' hc', lt_of_lt_of_le hlt hT₁⟩
    · refine ih S'.U.card (hm ▸ w478509) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') w336201 (w971312 ▸ hT₁) ?_
      intro j'
      obtain ⟨j₁, hj₁⟩ := hc' j'
      obtain ⟨j₀, w095346⟩ := hc₁ j₁
      exact ⟨j₀, hj₁.trans w095346⟩
  · obtain ⟨S', c', hS', w336201, hc', hlt⟩ := (next (G (v818318 G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (w666759 (hG.v269580 _).le hS₁) w775810).2 (r * ∑ l, ht (x l)) hR
    refine Or.inr ⟨S', c', hsize' S' hS', w336201, fun j' => ?_, lt_of_lt_of_le hlt hT₁⟩
    rcases hc' j' with ⟨j₁, hj₁⟩ | h
    · obtain ⟨j₀, w095346⟩ := hc₁ j₁
      rw [hj₁, w095346]
      exact w536946 j₀
    · exact h

end w439130.V.w618655.v633830
