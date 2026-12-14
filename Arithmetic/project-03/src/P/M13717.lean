module
public import P.M91124
public import P.M44457
public import P.M12530

@[expose] public section

noncomputable section
namespace w387988.w898504.w254099
open Finset Real w291805 w366135
open scoped Classical

variable {Ω Ω₁ Ω₂ α β γ δ : Type}

private lemma w931818 (μ : w403676 Ω) (hμ : μ.w249543) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma w144088 (μ : w403676 Ω) (hμ : μ.w249543) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.w987722 E ≤ μ.w987722 F := by
  unfold w403676.w987722
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma w277544 (μ : w403676 Ω) (hμ : μ.w249543) {E F G : Ω → Prop} (h : ∀ ω, G ω → E ω ∨ F ω) :
    μ.w987722 G ≤ μ.w987722 E + μ.w987722 F := by
  rw [← w520756.w485708 μ E G]
  exact add_le_add (w144088 μ hμ fun ω h' => h'.1)
    (w144088 μ hμ fun ω h' => (h ω h'.2).resolve_left h'.1)

private lemma w204424 (μ : w403676 Ω) (hμ : μ.w249543) (E : Ω → Prop) (h : μ.w987722 (fun ω => ¬ E ω) ≤ 0) :
    μ.w987722 E = 1 := by
  have h0 : 0 ≤ μ.w987722 (fun ω => ¬ E ω) := w931818 μ hμ _
  have hs : μ.w987722 E + μ.w987722 (fun ω => ¬ E ω) = 1 := by
    unfold w403676.w987722
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hμ.2
  linarith

private lemma w599876 (μ : w403676 Ω) (hμ : μ.w249543) (Z : Ω → ℤ) (c : Ω → δ)
    (w631446 : ∀ l, 2 * μ.w987722 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.w987722 fun ω => c ω = l)
    {B E : Ω → Prop} (hB : ∀ ω, B ω → 0 < Z ω) (hE : ∀ ω, E ω → B ω) :
    (∑ l ∈ μ.supp.image c, μ.w987722 (fun ω => c ω = l) *
      w754288 (μ.w987722 (fun ω => c ω = l ∧ E ω) / μ.w987722 (fun ω => c ω = l))) / 2 ≤ μ.w974530 B c := by
  refine le_trans ?_ (w520756.w929456 μ hμ B c fun l =>
    le_trans (mul_le_mul_of_nonneg_left (w144088 μ hμ fun ω h => ⟨h.2, hB ω h.1⟩) (by norm_num)) (w631446 l))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro l _
  have hm := w931818 μ hμ (fun ω => c ω = l)
  apply mul_le_mul_of_nonneg_left _ hm
  apply w520756.w539256
  · exact div_nonneg (w931818 μ hμ _) hm
  · exact div_le_div_of_nonneg_right (w144088 μ hμ fun ω h => ⟨hE ω h.2, h.1⟩) hm
  · exact div_le_one_of_le₀ (w144088 μ hμ fun ω h => h.2) hm

def w045173 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : w403676 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.w249543 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.w987722 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.w987722 (fun ω => A (c ω) (Z ω)) * μ.w987722 (fun ω => B (V ω))) →
    μ.w321621 W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.w987722 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.w987722 fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.w974530 (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.w974530 (fun ω => ρ < (Z ω : ℝ)) c < μ.w974530 (fun ω => ρ < (Z ω : ℝ)) W) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.w987722 (fun ω => V ω < -(r : ℤ)) ≤ θ →
      μ.w987722 (fun ω => (r : ℤ) < V ω) ≤ θ →
    w429398 μ Z c (4 * R) ≤ (w429398 μ Z c R + μ.w987722 (fun ω => (R : ℤ) < V ω)) / 32

def w632636 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : w403676 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.w249543 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.w987722 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.w987722 (fun ω => A (c ω) (Z ω)) * μ.w987722 (fun ω => B (V ω))) →
    μ.w321621 W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.w987722 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.w987722 fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.w974530 (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.w974530 (fun ω => ρ < (Z ω : ℝ)) c < μ.w974530 (fun ω => ρ < (Z ω : ℝ)) W) →
    μ.w987722 (fun ω => V ω < 0) ≤ θ → μ.w987722 (fun ω => 0 < V ω) ≤ θ →
    w429398 μ Z c 0 ≤ (w429398 μ Z c 0 + μ.w987722 (fun ω => 0 < V ω)) / 32

theorem w557214 (w727006 : w003576) (ε : ℝ) (hε : 0 < ε) (w316566 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ w045173 ε θ := by
  obtain ⟨θ, hθ, w036753, hS⟩ := w673054.w425301 w727006 ε hε w316566
  refine ⟨θ, hθ, w036753, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind w557112 w631446 hnc r R hR hrR hneg hpos
  set T := w429398 μ Z c (4 * R) with w921673
  set A := w429398 μ Z c R with w880115
  set w := μ.w987722 (fun ω => (R : ℤ) < V ω) with w032782
  have hA : 0 ≤ A := w809906 μ hμ Z c R
  have hw : 0 ≤ w := w931818 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have w473831 : ∀ j ∈ range R,
      ε * T / 2 < μ.w974530 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hj
    have hρ : (0 : ℝ) < ((2 * R + j : ℕ) : ℝ) + 1 / 2 := by positivity
    have w800715 : T / 2 ≤ μ.w974530 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
      w599876 μ hμ Z c w631446 (E := fun ω => ((4 * R : ℝ)) < (Z ω : ℝ))
        (fun ω h => by
          have : (0 : ℝ) < Z ω := lt_trans hρ h
          exact_mod_cast this)
        (fun ω h => by
          have : ((2 * R + j : ℕ) : ℝ) + 1 / 2 ≤ 4 * R := by push_cast; linarith
          exact lt_of_le_of_lt this h)
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.w974530 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left w800715 hε.le
      linarith
  have hsum : ∑ j ∈ range R, μ.w974530 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (A + w) + ε * T / 16) :=
    hS μ Z V c W hμ hind w557112 r R hR hrR hneg hpos (ε * T / 16) (by positivity)
  have w807491 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) w473831
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at w807491
  have h32 : 3 * ε / 256 * (A + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w974735 : (R : ℝ) * (3 * ε / 256 * (A + w) + ε * T / 16) ≤ R * (7 * (ε * T) / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w842435 : 0 < (R : ℝ) * (ε * T) := by positivity
  nlinarith

theorem w792522 (w727006 : w003576) (ε : ℝ) (hε : 0 < ε) (w316566 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ w632636 ε θ := by
  obtain ⟨θ, hθ, w036753, hS⟩ := w820998.w750753 w727006 ε hε w316566
  refine ⟨θ, hθ, w036753, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind w557112 w631446 hnc hneg hpos
  set T := w429398 μ Z c 0 with w921673
  set w := μ.w987722 (fun ω => 0 < V ω) with w032782
  have hA : 0 ≤ T := w809906 μ hμ Z c 0
  have hw : 0 ≤ w := w931818 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have w800715 : T / 2 ≤ μ.w974530 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
    w599876 μ hμ Z c w631446 (E := fun ω => (0 : ℝ) < (Z ω : ℝ))
      (fun ω h => by
        have : (0 : ℝ) < Z ω := lt_trans hρ h
        exact_mod_cast this)
      (fun ω h => by
        have h1 : (0 : ℤ) < Z ω := by exact_mod_cast h
        have : (1 : ℝ) ≤ Z ω := by exact_mod_cast h1
        linarith)
  have w473831 : ε * T / 2 < μ.w974530 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W := by
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.w974530 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left w800715 hε.le
      linarith
  have w789555 : (∑ l ∈ μ.supp.image c, μ.w987722 (fun ω => c ω = l) *
      w754288 (μ.w987722 (fun ω => c ω = l ∧ 0 < Z ω) / μ.w987722 (fun ω => c ω = l))) = T := by
    rw [w921673]
    unfold w429398
    simp only [Int.cast_pos]
  have w974735 := hS μ Z V c W hμ hind w557112 hneg hpos (ε * T / 16) (by positivity)
  rw [w789555] at w974735
  have h32 : 3 * ε / 256 * (T + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w842435 : 0 < ε * T := by positivity
  linarith

private lemma w291212 {s z t : ℤ} (hs : s = 1 ∨ s = -1) (h : t < s * z ∨ s * z < -t) :
    (t : ℝ) < |(z : ℝ)| := by
  have h' : t < z ∨ t < -z := by rcases hs with rfl | rfl <;> rcases h with h | h <;> omega
  rw [lt_abs]
  rcases h' with h' | h'
  · left; exact_mod_cast h'
  · right; exact_mod_cast h'

private lemma w776719 (μ : w403676 Ω) (X : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    w852923 μ X lam t =
      w429398 μ (fun ω => 1 * X ω) lam t + w429398 μ (fun ω => -1 * X ω) lam t := by
  unfold w852923
  rw [Finset.sum_pair (by norm_num)]
  rfl

private lemma w075008 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (h₁ : μ₁.w249543) (h₂ : μ₂.w249543) (X : Ω₁ → ℤ)
    (Y : Ω₂ → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℤ) :
    ((μ₁.v227210 μ₂).w987722 (fun ω => s * X ω.1 < -t) ≤ v127925 μ₁ μ₂ X Y t ∧
      (μ₁.v227210 μ₂).w987722 (fun ω => t < s * X ω.1) ≤ v127925 μ₁ μ₂ X Y t) ∧
    ((μ₁.v227210 μ₂).w987722 (fun ω => s * Y ω.2 < -t) ≤ v127925 μ₁ μ₂ X Y t ∧
      (μ₁.v227210 μ₂).w987722 (fun ω => t < s * Y ω.2) ≤ v127925 μ₁ μ₂ X Y t) := by
  rw [w313321.w246003 μ₁ μ₂ h₂ (fun x => s * X x < -t), w313321.w246003 μ₁ μ₂ h₂ (fun x => t < s * X x),
    w313321.w051316 μ₁ μ₂ h₁ (fun y => s * Y y < -t), w313321.w051316 μ₁ μ₂ h₁ (fun y => t < s * Y y)]
  have a₁ := w931818 μ₁ h₁ (fun x => (t : ℝ) < |(X x : ℝ)|)
  have a₂ := w931818 μ₂ h₂ (fun y => (t : ℝ) < |(Y y : ℝ)|)
  have x₁ := w144088 μ₁ h₁ (E := fun x => s * X x < -t) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => w291212 hs (Or.inr h)
  have x₂ := w144088 μ₁ h₁ (E := fun x => t < s * X x) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => w291212 hs (Or.inl h)
  have y₁ := w144088 μ₂ h₂ (E := fun y => s * Y y < -t) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => w291212 hs (Or.inr h)
  have y₂ := w144088 μ₂ h₂ (E := fun y => t < s * Y y) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => w291212 hs (Or.inl h)
  unfold v127925
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma w632426 (ε : ℝ) (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : w164142 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : α → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.v227210 μ₂).w987722 (fun ω => A (lam ω.1) (s * X ω.1) ∧ B (s * Y ω.2)) =
        (μ₁.v227210 μ₂).w987722 (fun ω => A (lam ω.1) (s * X ω.1)) * (μ₁.v227210 μ₂).w987722 (fun ω => B (s * Y ω.2))) ∧
    (μ₁.v227210 μ₂).w321621 W (fun ω => (lam ω.1, s * X ω.1 + s * Y ω.2)) ∧
    (∀ l, 2 * (μ₁.v227210 μ₂).w987722 (fun ω => lam ω.1 = l ∧ 0 < s * X ω.1) ≤
      (μ₁.v227210 μ₂).w987722 fun ω => lam ω.1 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) = 0 ∨
      ε * (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) <
        (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, hm₁, -, hW, hn₁, -⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' w399353 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · rw [w313321.w518431 μ₁ μ₂ (fun x => A (lam x) (s * X x)) (fun y => B (s * Y y)),
      w313321.w246003 μ₁ μ₂ h₂ (fun x => A (lam x) (s * X x)),
      w313321.w051316 μ₁ μ₂ h₁ (fun y => B (s * Y y))]
  · have := hW ω hω ω' w399353 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by linear_combination s * this.2.2⟩
  · rw [w313321.w246003 μ₁ μ₂ h₂ (fun x => lam x = l ∧ 0 < s * X x),
      w313321.w246003 μ₁ μ₂ h₂ (fun x => lam x = l)]
    exact hm₁ l s hs
  · rw [w313321.w935640 μ₁ μ₂ h₂ (fun x => ρ < ((s * X x : ℤ) : ℝ)) lam]
    exact hn₁ s ρ hs hρ

private lemma w358476 (ε : ℝ) (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : w164142 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : β → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.v227210 μ₂).w987722 (fun ω => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        (μ₁.v227210 μ₂).w987722 (fun ω => A (mu ω.2) (s * Y ω.2)) * (μ₁.v227210 μ₂).w987722 (fun ω => B (s * X ω.1))) ∧
    (μ₁.v227210 μ₂).w321621 W (fun ω => (mu ω.2, s * Y ω.2 + s * X ω.1)) ∧
    (∀ l, 2 * (μ₁.v227210 μ₂).w987722 (fun ω => mu ω.2 = l ∧ 0 < s * Y ω.2) ≤
      (μ₁.v227210 μ₂).w987722 fun ω => mu ω.2 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) = 0 ∨
      ε * (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) <
        (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, -, hm₂, hW, -, hn₂⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' w399353 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · have e : (fun ω : Ω₁ × Ω₂ => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        fun ω => B (s * X ω.1) ∧ A (mu ω.2) (s * Y ω.2) := funext fun ω => propext and_comm
    rw [e, w313321.w518431 μ₁ μ₂ (fun x => B (s * X x)) (fun y => A (mu y) (s * Y y)),
      w313321.w246003 μ₁ μ₂ h₂ (fun x => B (s * X x)),
      w313321.w051316 μ₁ μ₂ h₁ (fun y => A (mu y) (s * Y y)), mul_comm]
  · have := hW ω hω ω' w399353 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, by linear_combination s * this.2.2⟩
  · rw [w313321.w051316 μ₁ μ₂ h₁ (fun y => mu y = l ∧ 0 < s * Y y),
      w313321.w051316 μ₁ μ₂ h₁ (fun y => mu y = l)]
    exact hm₂ l s hs
  · rw [w313321.w052730 μ₁ μ₂ h₁ (fun y => ρ < ((s * Y y : ℤ) : ℝ)) mu]
    exact hn₂ s ρ hs hρ

private lemma w283607 {ε θ : ℝ} (hD : w045173 ε θ) (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : w164142 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : v127925 μ₁ μ₂ X Y r ≤ θ) :
    w429398 μ₁ (fun x => s * X x) lam (4 * R) ≤
      (w429398 μ₁ (fun x => s * X x) lam R + w429398 μ₂ (fun y => s * Y y) mu R) / 32 := by
  obtain ⟨i, d, m, n⟩ := w632426 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := w075008 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.v227210 μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (w313321.w611844 μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [w313321.w221978 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    w313321.w221978 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    w313321.w051316 μ₁ μ₂ h₁ (fun y => (R : ℤ) < s * Y y)] at key
  have w₁ : μ₂.w987722 (fun y => (R : ℤ) < s * Y y) ≤ μ₂.w987722 (fun y => (R : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    w144088 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := w313321.w918361 μ₂ h₂ (fun y => s * Y y) mu R
  linarith

private lemma w158090 {ε θ : ℝ} (hD : w045173 ε θ) (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : w164142 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : v127925 μ₁ μ₂ X Y r ≤ θ) :
    w429398 μ₂ (fun y => s * Y y) mu (4 * R) ≤
      (w429398 μ₂ (fun y => s * Y y) mu R + w429398 μ₁ (fun x => s * X x) lam R) / 32 := by
  obtain ⟨i, d, m, n⟩ := w358476 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := w075008 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.v227210 μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (w313321.w611844 μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [w313321.w356934 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    w313321.w356934 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    w313321.w246003 μ₁ μ₂ h₂ (fun x => (R : ℤ) < s * X x)] at key
  have w₁ : μ₁.w987722 (fun x => (R : ℤ) < s * X x) ≤ μ₁.w987722 (fun x => (R : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    w144088 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := w313321.w918361 μ₁ h₁ (fun x => s * X x) lam R
  linarith

private lemma v646586 {ε θ : ℝ} (w512847 : w632636 ε θ) (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : w164142 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : v127925 μ₁ μ₂ X Y 0 ≤ θ) :
    w429398 μ₁ (fun x => s * X x) lam 0 ≤
      (w429398 μ₁ (fun x => s * X x) lam 0 + w429398 μ₂ (fun y => s * Y y) mu 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := w632426 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := w075008 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := w512847 (μ₁.v227210 μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (w313321.w611844 μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [w313321.w221978 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    w313321.w051316 μ₁ μ₂ h₁ (fun y => 0 < s * Y y)] at key
  have w₁ : μ₂.w987722 (fun y => 0 < s * Y y) ≤ μ₂.w987722 (fun y => (0 : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    w144088 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := w313321.w918361 μ₂ h₂ (fun y => s * Y y) mu 0
  linarith

private lemma v855753 {ε θ : ℝ} (w512847 : w632636 ε θ) (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : w164142 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : v127925 μ₁ μ₂ X Y 0 ≤ θ) :
    w429398 μ₂ (fun y => s * Y y) mu 0 ≤
      (w429398 μ₂ (fun y => s * Y y) mu 0 + w429398 μ₁ (fun x => s * X x) lam 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := w358476 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := w075008 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := w512847 (μ₁.v227210 μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (w313321.w611844 μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [w313321.w356934 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    w313321.w246003 μ₁ μ₂ h₂ (fun x => 0 < s * X x)] at key
  have w₁ : μ₁.w987722 (fun x => 0 < s * X x) ≤ μ₁.w987722 (fun x => (0 : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    w144088 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := w313321.w918361 μ₁ h₁ (fun x => s * X x) lam 0
  linarith

private lemma w663930 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → ℤ) (lam : Ω → α)
    (h₁ : w429398 μ (fun ω => 1 * X ω) lam 0 ≤ 0) (h₂ : w429398 μ (fun ω => -1 * X ω) lam 0 ≤ 0) :
    μ.w987722 (fun ω => X ω = 0) = 1 := by
  apply w204424 μ hμ
  have p₁ := w313321.w918361 μ hμ (fun ω => 1 * X ω) lam 0
  have p₂ := w313321.w918361 μ hμ (fun ω => -1 * X ω) lam 0
  have := w277544 μ hμ (E := fun ω => (0 : ℝ) < ((1 * X ω : ℤ) : ℝ))
    (F := fun ω => (0 : ℝ) < ((-1 * X ω : ℤ) : ℝ)) (G := fun ω => ¬ X ω = 0) fun ω h => by
      rcases lt_or_gt_of_ne h with h | h
      · right
        have : (X ω : ℝ) < 0 := by exact_mod_cast h
        push_cast
        linarith
      · left
        have : (0 : ℝ) < X ω := by exact_mod_cast h
        push_cast
        linarith
  linarith

theorem w259041 : w003576 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ),
    w164142 ε μ₁ μ₂ X lam Y mu W →
    (v127925 μ₁ μ₂ X Y 0 ≤ θ → (μ₁.v227210 μ₂).w987722 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1) ∧
    ∀ r R : ℕ, 1 ≤ r → v127925 μ₁ μ₂ X Y r ≤ θ → (r : ℝ) ≤ θ * R →
      w852923 μ₁ X lam (4 * R) + w852923 μ₂ Y mu (4 * R) ≤
        (w852923 μ₁ X lam R + w852923 μ₂ Y mu R) / 8 := by
  intro w727006 ε hε w316566
  obtain ⟨θ₁, hθ₁, w049051, hD⟩ := w557214 w727006 ε hε w316566
  obtain ⟨w930615, hθ₀, -, w512847⟩ := w792522 w727006 ε hε w316566
  refine ⟨min θ₁ w930615, lt_min hθ₁ hθ₀, (min_le_left _ _).trans (by linarith), ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H
  have h₁ := H.1
  have h₂ := H.2.1
  have hp : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hn : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  refine ⟨fun ht => ?_, fun r R hr ht hrR => ?_⟩
  · have ht' : v127925 μ₁ μ₂ X Y 0 ≤ w930615 := ht.trans (min_le_right _ _)
    have a₁ := v646586 w512847 μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have a₂ := v646586 w512847 μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have b₁ := v855753 w512847 μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have b₂ := v855753 w512847 μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have c₁ := w809906 μ₁ h₁ (fun x => 1 * X x) lam 0
    have c₂ := w809906 μ₁ h₁ (fun x => -1 * X x) lam 0
    have d₁ := w809906 μ₂ h₂ (fun y => 1 * Y y) mu 0
    have d₂ := w809906 μ₂ h₂ (fun y => -1 * Y y) mu 0
    rw [w313321.w518431 μ₁ μ₂ (fun x => X x = 0) (fun y => Y y = 0),
      w663930 μ₁ h₁ X lam (by linarith) (by linarith),
      w663930 μ₂ h₂ Y mu (by linarith) (by linarith), one_mul]
  · have hθ : min θ₁ w930615 ≤ θ₁ := min_le_left _ _
    have ht' : v127925 μ₁ μ₂ X Y r ≤ θ₁ := ht.trans hθ
    have w463962 : (r : ℝ) ≤ θ₁ * R := hrR.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg R))
    have hR : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h4 : θ₁ * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right w049051 (Nat.cast_nonneg R)
      have : (1 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have a₁ := w283607 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR w463962 ht'
    have a₂ := w283607 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR w463962 ht'
    have b₁ := w158090 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR w463962 ht'
    have b₂ := w158090 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR w463962 ht'
    have c₁ := w809906 μ₁ h₁ (fun x => 1 * X x) lam R
    have c₂ := w809906 μ₁ h₁ (fun x => -1 * X x) lam R
    have d₁ := w809906 μ₂ h₂ (fun y => 1 * Y y) mu R
    have d₂ := w809906 μ₂ h₂ (fun y => -1 * Y y) mu R
    rw [w776719, w776719, w776719, w776719]
    linarith

end w387988.w898504.w254099
