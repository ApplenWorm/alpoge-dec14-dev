module
public import P.M50486
public import P.M77182
public import P.M37893

@[expose] public section

noncomputable section
namespace w387988.w898504.w366135
open Finset Real w291805 w520756 w182476 w717033
open scoped Classical

variable {Ω α β γ : Type}

def w429398 (μ : w403676 Ω) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) : ℝ :=
  ∑ l ∈ μ.supp.image lam, μ.w987722 (fun ω => lam ω = l) *
    w754288 (μ.w987722 (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) / μ.w987722 (fun ω => lam ω = l))

private theorem w119949 (μ : w403676 Ω) (hμ : μ.w249543) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem w923496 (μ : w403676 Ω) (hμ : μ.w249543) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.w987722 E ≤ μ.w987722 F := by
  unfold w403676.w987722
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem w196177 (μ : w403676 Ω) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : μ.w987722 E = μ.w987722 F := by
  have : E = F := funext fun ω => propext (h ω)
  subst this; rfl

private theorem w940120 (μ : w403676 Ω) (hμ : μ.w249543) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    0 ≤ μ.w987722 E / μ.w987722 F ∧ μ.w987722 E / μ.w987722 F ≤ 1 :=
  ⟨div_nonneg (w119949 μ hμ E) (w119949 μ hμ F), div_le_one_of_le₀ (w923496 μ hμ h) (w119949 μ hμ F)⟩

theorem w809906 (μ : w403676 Ω) (hμ : μ.w249543) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    0 ≤ w429398 μ Z lam t := by
  refine Finset.sum_nonneg fun l _ => mul_nonneg (w119949 μ hμ _) ?_
  obtain ⟨h0, h1⟩ := w940120 μ hμ (E := fun ω => lam ω = l ∧ t < (Z ω : ℝ)) (F := fun ω => lam ω = l)
    (fun ω h => h.1)
  exact h0.trans (w000723 h0 h1)

theorem w133222 (μ : w403676 Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.w974530 B Y = ∑ y ∈ μ.supp.image Y,
      w021675 (μ.w987722 fun ω => B ω ∧ Y ω = y) (μ.w987722 fun ω => ¬ B ω ∧ Y ω = y) := by
  unfold w403676.w974530
  rw [w786188]
  unfold w403676.w536605
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := w485708 μ B (fun ω => Y ω = y)
  unfold w021675
  rw [h]

theorem w732314 (μ : w403676 Ω) (B g : Ω → Prop) (Y : Ω → β) :
    μ.w974530 B (fun ω => (g ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (w021675 (μ.w987722 fun ω => B ω ∧ g ω ∧ Y ω = y) (μ.w987722 fun ω => ¬ B ω ∧ g ω ∧ Y ω = y) +
        w021675 (μ.w987722 fun ω => B ω ∧ ¬ g ω ∧ Y ω = y) (μ.w987722 fun ω => ¬ B ω ∧ ¬ g ω ∧ Y ω = y)) := by
  rw [w133222]
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_Prop]
    congr 1 <;> congr 1 <;> (apply w196177; intro ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have hz : ∀ E : Ω → Prop, (∀ ω, E ω → (g ω, Y ω) = p) → μ.w987722 E = 0 := by
      intro E hE
      unfold w403676.w987722
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hE ω hω.2]
      convert Finset.mem_image_of_mem (fun ω => (g ω, Y ω)) hω.1
    rw [hz _ (fun ω h => h.2), hz _ (fun ω h => h.2)]
    simp [w021675]

theorem w760119 (hL : w003576) {ε θ : ℝ} (hε : 0 < ε) (w316566 : ε ≤ 1)
    (hθ : w804705 ε θ) (μ : w403676 Ω) (hμ : μ.w249543) (Z V : Ω → ℤ) (lam : Ω → α) (W : Ω → γ)
    (hW : μ.w321621 W (fun ω => (lam ω, Z ω + V ω)))
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.w987722 (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.w987722 (fun ω => P (lam ω) (Z ω)) * μ.w987722 (fun ω => Q (V ω)))
    (w631446 : ∀ l, 2 * μ.w987722 (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.w987722 fun ω => lam ω = l)
    (w415848 : ∀ k : ℤ, 0 ≤ k → μ.w974530 (fun ω => k < Z ω) lam = 0 ∨
      ε * μ.w974530 (fun ω => k < Z ω) lam < μ.w974530 (fun ω => k < Z ω) W)
    (R a n r : ℕ) (w533920 : R ≤ a) (hn : 1 ≤ n) (hr : (r : ℝ) ≤ θ * n)
    (hV₁ : μ.w987722 (fun ω => V ω < -(r : ℤ)) ≤ θ) (hV₂ : μ.w987722 (fun ω => (r : ℤ) < V ω) ≤ θ)
    (hV₃ : μ.w987722 (fun ω => (a : ℤ) - R < V ω) ≤ θ) :
    w429398 μ Z lam ((a + n - 1 : ℕ) : ℝ) ≤
      (w429398 μ Z lam R + μ.w987722 (fun ω => (a : ℤ) - R < V ω)) / 64 := by
  set w := μ.w987722 (fun ω => (a : ℤ) - R < V ω) with w032782
  set w747705 := w429398 μ Z lam ((a + n - 1 : ℕ) : ℝ) with w258995
  set w146287 := w429398 μ Z lam R with w817682
  have hw0 : 0 ≤ w := w119949 μ hμ _
  have w736285 : 0 ≤ w146287 := w809906 μ hμ Z lam _
  have w965683 : 0 < θ := hθ.1
  set s := Finset.Ico (a : ℤ) (a + n) with w333378
  have hs : s.card = n := by simp [w333378]
  have hmem : ∀ k ∈ s, (a : ℤ) ≤ k ∧ k < a + n := fun k hk => Finset.mem_Ico.mp hk
  have w367731 : (n : ℝ) * θ + r ≤ 2 * n * θ := by linarith
  have w703883 : ∑ l ∈ μ.supp.image lam, μ.w987722 (fun ω => lam ω = l) = 1 := by
    have h := w745182 μ (fun _ => True) lam
    simp only [true_and] at h
    rw [h]
    unfold w403676.w987722
    simpa using hμ.2
  have w974735 : ∑ k ∈ s, μ.w974530 (fun ω => k < Z ω) W ≤ ε / 128 * n * (w146287 + w) := by
    calc ∑ k ∈ s, μ.w974530 (fun ω => k < Z ω) W
        ≤ ∑ k ∈ s, ∑ l ∈ μ.supp.image lam,
            (w021675 (μ.w987722 fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.w987722 fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              w021675 (μ.w987722 fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.w987722 fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have w557112 : μ.w321621 W (fun ω => (k < Z ω + V ω, lam ω)) := by
            intro ω hω ω' w399353 h
            have h' := hW ω hω ω' w399353 h
            simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨by rw [h'.2], h'.1⟩
          have h1 := (hL μ (fun ω => k < Z ω) (fun ω => (k < Z ω + V ω, lam ω)) W hμ).2.2.2.1 w557112
          rw [w732314] at h1
          exact h1
      _ = ∑ l ∈ μ.supp.image lam, ∑ k ∈ s,
            (w021675 (μ.w987722 fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.w987722 fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              w021675 (μ.w987722 fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.w987722 fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := Finset.sum_comm
      _ ≤ ∑ l ∈ μ.supp.image lam, ε / 128 * n * (μ.w987722 (fun ω => lam ω = l) *
            w754288 (μ.w987722 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) / μ.w987722 (fun ω => lam ω = l)) +
            μ.w987722 (fun ω => lam ω = l) * w) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have w127870 := w316341 μ hμ Z V lam hind l R a n r w533920 θ hV₁
          have w809769 := w780661 μ hμ Z V lam hind l R a n r θ hV₂
          have hp0 := w119949 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
          refine w319380 hε w316566 hθ s n hs _ _ _ _ _ _ w
            (fun k _ => w119949 μ hμ _) (fun k _ => w119949 μ hμ _)
            (fun k _ => w119949 μ hμ _) (fun k _ => w119949 μ hμ _) ?_ ?_ hp0
            (w923496 μ hμ fun ω h => h.1) hw0 hV₃ ?_ ?_
          · intro k hk
            refine w923496 μ hμ fun ω h => ⟨h.2.2, ?_⟩
            have : (R : ℤ) < Z ω := by have := (hmem k hk).1; omega
            exact_mod_cast this
          · intro k _
            exact w923496 μ hμ fun ω h => h.2.2
          · calc ∑ k ∈ s, μ.w987722 (fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.w987722 (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => w196177 μ fun ω => and_assoc.symm
              _ ≤ _ := w127870
              _ ≤ _ := mul_le_mul_of_nonneg_right w367731 hp0
          · calc ∑ k ∈ s, μ.w987722 (fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.w987722 (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => w196177 μ fun ω => and_assoc.symm
              _ ≤ _ := w809769
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right w367731 hp0
                nlinarith
      _ = ε / 128 * n * (w146287 + w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, w703883, one_mul]
          rfl
  have w800715 : ∀ k ∈ s, w747705 / 2 ≤ μ.w974530 (fun ω => k < Z ω) lam := by
    intro k hk
    have w532320 : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    have w602379 : k ≤ ((a + n - 1 : ℕ) : ℤ) := by have := (hmem k hk).2; omega
    refine le_trans ?_ (w929456 μ hμ (fun ω => k < Z ω) lam ?_)
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (w119949 μ hμ _)
      have himp : ∀ ω, (lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ)) → (k < Z ω ∧ lam ω = l) := by
        intro ω h
        have : ((a + n - 1 : ℕ) : ℤ) < Z ω := by exact_mod_cast h.2
        exact ⟨by omega, h.1⟩
      obtain ⟨h0, -⟩ := w940120 μ hμ (E := fun ω => lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ))
        (F := fun ω => lam ω = l) (fun ω h => h.1)
      obtain ⟨-, h1⟩ := w940120 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l)
        (F := fun ω => lam ω = l) (fun ω h => h.2)
      exact w539256 h0
        (div_le_div_of_nonneg_right (w923496 μ hμ himp) (w119949 μ hμ _)) h1
    · intro l
      refine le_trans ?_ (w631446 l)
      have := w923496 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
        (fun ω h => ⟨h.2, by omega⟩)
      linarith
  by_contra w533221
  have hcon := not_le.mp w533221
  have w601808 : 0 < w747705 := lt_of_le_of_lt (by positivity) hcon
  have w713276 : s.Nonempty := by
    rw [← Finset.card_pos, hs]; omega
  have hstrict : ∀ k ∈ s, ε * (w747705 / 2) < μ.w974530 (fun ω => k < Z ω) W := by
    intro k hk
    have hl := w800715 k hk
    have w532320 : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    rcases w415848 k w532320 with h0 | h1
    · linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hε.le) h1
  have hsum := Finset.sum_lt_sum_of_nonempty w713276 hstrict
  rw [Finset.sum_const, hs, nsmul_eq_mul] at hsum
  have h2 := lt_of_lt_of_le hsum w974735
  have e1 : (n : ℝ) * (ε * (w747705 / 2)) = (n * ε / 2) * w747705 := by ring
  have e2 : ε / 128 * n * (w146287 + w) = (n * ε / 2) * ((w146287 + w) / 64) := by ring
  rw [e1, e2] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := lt_of_mul_lt_mul_left h2 (by positivity)
  linarith

end w387988.w898504.w366135
