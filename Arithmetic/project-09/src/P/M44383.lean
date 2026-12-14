module
public import P.M68380

@[expose] public section

noncomputable section
namespace w439130.w056610
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655

private lemma w586498 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g')
    (hp : v992012 g p) :
    v992012 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

private lemma w326829 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w713276, he⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, w713276, he⟩

private lemma w795045 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ}
    {f : Fin N → P.K} (h : g ≤ g') (hf : w906782 g P T m k f) : w906782 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hs, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => w211533 h (halg b),
    fun j => w586498 h (hg j)⟩, hs.trans h,
    fun i => w326829 h (hq i)⟩

private lemma w501049 {g g' : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (h : g ≤ g')
    (hf : w461013 g P m k f) : w461013 g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => w326829 h (hu l), hfr⟩

private lemma w770018 (b : ℕ) : b + 2 * (b + 1) ^ 2 ≤ (b + 2) ^ (b + 2) := by
  rcases b with _ | b
  · norm_num
  · have h3 : (b + 1 + 2) ^ 3 ≤ (b + 1 + 2) ^ (b + 1 + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    refine le_trans ?_ h3
    ring_nf
    nlinarith

private lemma w372369 {P : Pair} (hP : ∃ j, P.g j = 1) {F : Type} [Field F]
    [NumberField F]
    (y : Fin (P.M + 1) → F) : P.w372658 y = 0 := by
  obtain ⟨j, hj⟩ := hP
  have w795580 : P.deg j = 0 := by
    have h1 := P.homogeneous j
    rw [hj] at h1
    exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
  unfold Pair.w372658
  refine div_eq_zero_iff.2 (Or.inl (finsum_eq_zero_of_forall_eq_zero fun v => ?_))
  have : IsEmpty (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine ⟨fun w573381 => ?_⟩
    obtain ⟨b, hb⟩ := w573381 j
    rw [hj, w795580] at hb
    simp at hb
  exact finsum_of_isEmpty _

theorem w429650 : w634635 := by
  intro hreg G G' hGG' hL g P T m f w768197 hR hind F _ _ y hy
  obtain ⟨⟨hmono, w462571⟩, w571671⟩ := hGG'
  have w240261 : ∀ b, b + 2 * (b + 1) ^ 2 ≤ G b := fun b => (w770018 b).trans (w462571 b)
  have w759487 : id ≤ G := fun b => le_trans (Nat.le_add_right _ _) (w240261 b)
  have w633919 : ∀ b, G (G b) ≤ G' b := fun b =>
    le_trans (Function.monotone_iterate_of_id_le w759487 (show 2 ≤ 99 by norm_num) b) (w571671 b)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) w768197.1.1
  have hg' : ∀ d, g + 2 * (P.M + 1) ^ 2 + d ≤ G (g + d) := fun d => by
    have : (P.M + 1) ^ 2 ≤ (g + d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := w240261 (g + d)
    omega
  have w617340 := w501049 (show 2 * (P.M + 1) ^ 2 ≤ g + 2 * (P.M + 1) ^ 2 by omega)
    (hreg P m 0 _ f hR)
  have w883389 := w795045 (show g ≤ g + 2 * (P.M + 1) ^ 2 by omega) w768197
  rcases hL _ P T m f w883389 w617340 hind F y hy with hE | hH
  · exact Or.inl (w211533 (le_trans (hmono (by simpa using hg' 0)) (w633919 g)) hE)
  · right
    beta_reduce at hH ⊢
    rw [w372369 hR.1] at hH
    rw [w372369 hR.1]
    have w262360 : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hc : (G (g + 2 * (P.M + 1) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast (hmono (hg' _)).trans (w633919 _)
    simp only [Nat.cast_zero, mul_zero, zero_add] at hH ⊢
    exact hH.trans (mul_le_mul_of_nonneg_right hc (by linarith))

end w439130.w056610
