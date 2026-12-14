module
public import P.M00923
public import P.M56052

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.V.w618655
open w439130.v896959 (w627752)

def w195394 (G : ℕ → ℕ) : Prop :=
  w767388 G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, v992012 s q) → w129244 (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w627752 F ≤ J / G s →
        w604488 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        w136331 (fun f => t (β f)) a b < J / s

theorem w338884 {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι} {k k' : ℕ}
    (hk : k ≤ k') (h : w129244 I z β k) : w129244 I z β k' := by
  intro p _ hp x₀ h₀ h₁
  obtain ⟨R, hR, h₂⟩ := h p (hk.trans_lt hp) x₀ h₀ h₁
  exact ⟨R, fun f => w606670.2 fun a ha => (w606670.1 (hR f) a ha).trans (Nat.cast_le.2 hk), h₂⟩

theorem w384505 (w727006 : w648276) {G G' : ℕ → ℕ} (hG : Lift G G') (hG' : w767388 G')
    (h : w436634 G) : w195394 G' := by
  refine ⟨hG', ?_⟩
  intro ι ζ φ _ _ _ S z β s hs h1 h2 h3 hS hf F _ _ hd J t a b hD w846707 hz hβ w814361 hfin hinf
  have w462571 : 3 * s ≤ G s := by
    have h4 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.1.2 s
    nlinarith
  have hle : G (3 * s) ≤ G' s :=
    (hG.1.1 w462571).trans (((w727006 G hG.1).2.2.2.1 2 99 s s (by norm_num) le_rfl).trans (hG.2 s))
  have w001909 : (G (3 * s) : ℝ) ≤ G' s := Nat.cast_le.2 hle
  have hpos : (0 : ℝ) < G' s := Nat.cast_pos.2 ((Nat.zero_le s).trans_lt ((w727006 G' hG').1 s))
  have w970660 : 1 ≤ w627752 F := by
    have h5 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h5
    unfold w627752
    linarith
  have hq : 0 < J / G' s := by linarith
  have w513829 : 0 < J := (div_pos_iff_of_pos_right hpos).1 hq
  have w048101 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have scale : ∀ x : ℝ, x ≤ J / G' s → (G (3 * s) : ℝ) * x ≤ J := fun x hx =>
    calc (G (3 * s) : ℝ) * x ≤ G (3 * s) * (J / G' s) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ ≤ G' s * (J / G' s) := mul_le_mul_of_nonneg_right w001909 hq.le
      _ = J := mul_div_cancel₀ J hpos.ne'
  have up : ∀ x : ℝ, x ≤ s * J → x ≤ ((3 * s : ℕ) : ℝ) * J := fun x hx => by
    push_cast
    nlinarith [mul_pos w048101 w513829]
  have key := h ι ζ φ S z β (3 * s) (by omega)
    (fun q hq => ⟨(hS q hq).1.trans (by omega), (hS q hq).2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩)
    (w338884 (by omega) hf) F (by omega) J t a b (scale _ hD) (fun q hq => w846707 q (Ideal.subset_span hq))
    (fun f i => up _ (hz f i)) (fun f => ⟨w814361 f, up _ (hβ f)⟩) hfin fun v i => scale _ (by
      rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        exact hq.le
      · exact (Real.log_le_iff_le_exp h0).2 (hinf v i))
  rw [lt_div_iff₀ w048101]
  push_cast at key
  nlinarith

theorem w195394.w395376 {G : ℕ → ℕ} (h : w195394 G) : w439130.w250134.w436634 G := h

theorem w260741 (s : w836271) {G : ℕ → ℕ} (hG : w767388 G) (w166170 : w333841 G) :
    w195394 (w126701^[8] G) :=
  w384505 s.w727006 (w255452 s.w727006 hG 7 0).2 (w255452 s.w727006 hG 8 0).2.1
    (w798322 s hG w166170)

end w439130.w250134.w618655
