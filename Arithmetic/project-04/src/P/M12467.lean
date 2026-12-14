module
public import P.M55377
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v126221
open w351061 NumberField MvPolynomial w439130.V.w618655 w439130.V.w618655.Field w439130.V.w214750
open Fintype (card)

private theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨P, hP, hb, hz⟩ := ht
  exact ⟨P, hP, w586498 h hb, hz⟩

private theorem w488754 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w666759 {X : w289150} {g g' : ℕ} (h : g ≤ g') (hX : X.v074912 g) : X.v074912 g' := by
  have hX' : v686540 g X.tov386368 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h, fun j => w211533 h (hX'.size.1 j),
    fun l => w211533 h (hX'.size.2.1 l), fun i => w211533 h (hX'.size.2.2 i)⟩

private theorem w582527 {X : w289150} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (w513829 : 0 ≤ J) (hX : X.w639170 g J) :
    X.w639170 g' J := by
  have w564648 : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) w513829
  exact ⟨fun l => (hX.1 l).trans w564648, fun i => (hX.2 i).trans w564648⟩

private theorem w121881 {X : w289150} {N N' : ℕ} {J : ℝ} (h : N ≤ N') (hX : X.v665907 N' J) : X.v665907 N J :=
  ⟨le_trans (by exact_mod_cast h) hX.1, fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (w488754 _)) (hX.2 k)⟩

private theorem w420007 {X : w289150} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.w069332 e r) :
    X.w069332 e' r' := by
  rcases h with h | ⟨P, hP, w795580, hc, hz⟩
  · exact Or.inl (w211533 he h)
  · exact Or.inr ⟨P, hP, w795580.trans he, fun α => (hc α).trans hr, hz⟩

private theorem w062630 {G : ℕ → ℕ} {X : w289150} {τ : Type} {ω : τ → ℚ} {g g₀ e e₀ : ℕ} {J : ℝ}
    (hg : g ≤ g₀) (he : e₀ ≤ e) (h : X.w631321 G ω g₀ e₀ J) : X.w631321 G ω g e J := by
  obtain ⟨X', ε, g₁, hA, h₁, h₂, hD⟩ := h
  exact ⟨X', ε, g₁, hA, hg.trans h₁, h₂.trans he, hD⟩

private theorem w869502 {H : ℕ → ℕ} (hH : w767388 H) (b : ℕ) : 4 * b + 4 ≤ H^[99] b := by
  have h₁ : (b + 2) ^ 2 ≤ H b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hH.2 b)
  have h₂ : H b ≤ H^[99] b := by simpa using hH.w324033 (i := 1) (j := 99) (by norm_num) (le_refl b)
  nlinarith

private def w369262 (X : w289150) (τ : Type) [Fintype τ] : v750023 (Fin X.s ⊕ τ) where
  γ := Fin X.m
  U := Finset.univ
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem w723029 (X : w289150) (τ : Type) [Fintype τ] {g : ℕ} (h : X.m ≤ g) :
    (w369262 X τ).v074912 g :=
  ⟨by rw [Fintype.card_eq_nat_card]; simpa [w369262] using h, fun _ => ⟨by simp [w369262], by simp [w369262]⟩,
    fun _ => ⟨by simp [w369262], by simp [w369262]⟩⟩

private theorem w494096 (X : w289150) {τ : Type} [Fintype τ] (ω : τ → ℚ) :
    w652623 X ω (w369262 X τ) fun k => X.z.val (X.c (X.j k)) :=
  ⟨⟨⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ w573381 _ => funext fun l => w573381 l (Finset.mem_univ l)⟩,
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ w573381 _ => funext fun l => w573381 l (Finset.mem_univ l)⟩⟩,
    fun _ => Finset.mem_univ _, ⟨Function.Embedding.refl _, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩⟩

theorem w785409 : w157621 := by
  intro G H G' w513829 level X g J τ _ ω hτ hω hD
  have hH := w513829.1
  have w697420 : ∀ b, w126701 H b ≤ G' b := fun b => by simpa using w513829.2 b
  obtain ⟨hX, hT, g', hg', hS, hE⟩ := hD
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hS.1
  have hcard : X.m + X.s ≤ g := by
    have hc := (show v686540 g X.tov386368 X.y X.c X.w from hX).card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨E, w730890⟩ : ∃ E, E = g' + H^[2 * g + 1] g := ⟨_, rfl⟩
  have w090448 : ∀ d ≤ 2 * g, ∀ k, H^[d] g ≤ H^[k] E := fun d hd k =>
    ((hH.w324033 (by omega) le_rfl : H^[d] g ≤ H^[2 * g + 1] g).trans (by omega)).trans (hH.w016201 k E)
  have w701887 : ∀ k, g' ≤ H^[k] E := fun k => (show g' ≤ E by omega).trans (hH.w016201 k E)
  have hsize : ∀ d ≤ 2 * g, H (H^[d] g) ≤ G' g := fun d hd => by
    rw [← Function.iterate_succ_apply' H d g]
    exact (hH.w519721 (by have := w869502 hH g; omega)).trans (w697420 g)
  have w502249 : ∀ k ≤ 2 * g, H (H^[k] E) ≤ G' g' := fun k hk => by
    have h₁ : E ≤ H^[2 * g + 1 + 1] g' :=
      w730890 ▸ hH.v707039 (hH.w016201 _ _) (hH.w324033 le_rfl hg')
    rw [← Function.iterate_succ_apply' H k E]
    refine (hH.w907279 (k + 1) h₁).trans ((hH.w519721 ?_).trans (w697420 g'))
    have := w869502 hH g'
    omega
  have key : ∀ (k d : ℕ) (S : v750023 (Fin X.s ⊕ τ)) (c : S.γ → ℚ), S.T.card ≤ k → d + k ≤ 2 * g →
      S.v074912 (H^[d] g) → w652623 X ω S c → (∀ j, (H (H^[k] E) : ℝ) * ht (c j) ≤ J) →
      X.w631321 G ω g (G' g) J := by
    intro k
    induction k with
    | zero =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.w016201 d g
      rcases level X (H^[d] g) (H^[0] E) J τ ω S c (w666759 hgd hX) (w582527 hgd w632629 hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) w632629)) hSd hA
          (w090448 d (by omega) 0) (w121881 (w502249 0 (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', -, -, -, hlt⟩
      · refine absurd (w420007 (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left w632629 (by positivity) (by exact_mod_cast Nat.add_le_add_right (w701887 0) 1)
      · exact w062630 hgd (hsize d (by omega)) hA'
      · omega
    | succ k ih =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.w016201 d g
      rcases level X (H^[d] g) (H^[k + 1] E) J τ ω S c (w666759 hgd hX) (w582527 hgd w632629 hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) w632629)) hSd hA
          (w090448 d (by omega) (k + 1)) (w121881 (w502249 (k + 1) (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', hS', hA', hc', hlt⟩
      · refine absurd (w420007 (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left w632629 (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (w701887 (k + 1)) 1)
      · exact w062630 hgd (hsize d (by omega)) hA'
      · refine ih (d + 1) S' c' (by omega) (by omega) (by rw [Function.iterate_succ_apply']; exact hS') hA' ?_
        intro j
        rw [← Function.iterate_succ_apply' H k E]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (w488754 _)) (hc' j)
        linarith
  refine key (X.s + card τ) 0 (w369262 X τ) (fun k => X.z.val (X.c (X.j k)))
    (by simp [w369262]) (by omega) (w723029 X τ (by simpa using (show X.m ≤ g by omega)))
    (w494096 X ω) fun j => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (w488754 _)) (hS.2 (X.j j))
  exact_mod_cast w502249 _ (by omega)

end w439130.V.w214750.v126221
