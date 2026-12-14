module
public import P.M50486

@[expose] public section

noncomputable section
namespace w387988.w898504.w361104
open Finset Real w291805 w520756 w648541
open scoped Classical

variable {Ω γ : Type}

theorem w814726 (j a : ℤ) : ((j : ℝ) + 1 / 2 < a) ↔ j < a := by
  constructor
  · intro h
    have : (j : ℝ) < a := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith

theorem w240081 (a b : ℤ) (r : ℕ) :
    (((Finset.range r).filter fun j : ℕ => ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b))).card : ℤ) ≤
      |a - b| := by
  have hsub := Finset.card_le_card_of_injOn (s := (Finset.range r).filter fun j : ℕ =>
      ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b)))
    (t := Finset.Ico (min a b) (max a b)) (fun j : ℕ => (j : ℤ)) (by
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      have h := hj.2
      have e1 := w814726 j a
      have e2 := w814726 j b
      push_cast at e1 e2
      rw [e1, e2] at h
      simp only [Finset.coe_Ico, Set.mem_Ico, min_le_iff, lt_max_iff]
      omega)
    (fun x _ y _ hxy => by simpa using hxy)
  rw [Int.card_Ico] at hsub
  have h0 : 0 ≤ max a b - min a b := by omega
  have : ((max a b - min a b).toNat : ℤ) = |a - b| := by
    rw [Int.toNat_of_nonneg h0, max_sub_min_eq_abs, abs_sub_comm]
  omega

theorem w245776 (ν : w403676 Ω) (hν : ν.w249543) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (ν.v003468 W).w p :=
  div_nonneg (mul_nonneg (hν.1 _) (hν.1 _)) (Finset.sum_nonneg fun ω _ => hν.1 ω)

theorem w659336 (ν : w403676 Ω) (hν : ν.w249543) (W : Ω → γ) (D : Ω → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (κ c : ℝ) (hκ : 0 < κ) (w169478 : 2 * κ ≤ 1) (hc : w754288 (2 * κ) ≤ c)
    (w086498 : ∀ j < r, c < ν.w974530 (fun ω => (j : ℝ) + 1 / 2 < D ω) W) :
    κ ≤ (ν.v003468 W).w987722 (fun p => (⌈κ * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
  set w073250 := ν.v003468 W with hcop
  set Δ : ℕ := ⌈κ * r⌉₊ with hΔ
  set E : ℕ → Ω × Ω → Prop := fun j p => ¬ (((j : ℝ) + 1 / 2 < D p.1) ↔ ((j : ℝ) + 1 / 2 < D p.2)) with hE
  set q : ℕ → ℝ := fun j => w073250.w987722 (E j) with w603913
  have hw : ∀ p, 0 ≤ w073250.w p := w245776 ν hν W
  have hq : ∀ j ∈ Finset.range r, c < w754288 (q j) := fun j hj =>
    (w086498 j (Finset.mem_range.mp hj)).trans_le (w158651 ν hν _ W)
  have w190203 : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun p _ => hw p
  by_contra hlt
  push Not at hlt
  have w967578 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ j ∈ Finset.range r, q j ≤ r * w073250.w987722 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
    have h1 : ∑ j ∈ Finset.range r, q j =
        ∑ p ∈ w073250.supp, w073250.w p * ((Finset.range r).filter fun j => E j p).card := by
      simp only [w603913, w403676.w987722, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finset.sum_ite, mul_comm]
      left
      congr
    have w446516 : ∑ p ∈ w073250.supp, w073250.w p = 1 := by
      have := w430781 ν hν W
      simpa [w403676.w987722] using this
    have h2 : ∀ p ∈ w073250.supp, w073250.w p * (((Finset.range r).filter fun j => E j p).card : ℝ) ≤
        r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then w073250.w p else 0) + κ * r * w073250.w p := by
      intro p _
      have hN := w240081 (D p.1) (D p.2) r
      have w271105 : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range r).le
      have w627839 := mul_le_mul_of_nonneg_left w271105 (hw p)
      have w880153 : 0 ≤ κ * r * w073250.w p := by have := hw p; positivity
      split_ifs with h
      · nlinarith [hw p]
      · push Not at h
        have hN' : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ Δ - 1 := by
          have : (((Finset.range r).filter fun j => E j p).card : ℤ) ≤ Δ - 1 := by
            simp only [hE] at hN ⊢; omega
          exact_mod_cast this
        have w236815 : (Δ : ℝ) < κ * r + 1 := Nat.ceil_lt_add_one (by positivity)
        have := mul_le_mul_of_nonneg_left hN' (hw p)
        nlinarith [hw p]
    rw [h1]
    calc ∑ p ∈ w073250.supp, w073250.w p * (((Finset.range r).filter fun j => E j p).card : ℝ)
        ≤ ∑ p ∈ w073250.supp, (r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then w073250.w p else 0) + κ * r * w073250.w p) :=
          Finset.sum_le_sum h2
      _ = r * w073250.w987722 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w446516, ← Finset.sum_filter]
          simp [w403676.w987722]
  have w976825 : ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have w513829 := w000863.le_map_sum (t := Finset.range r) (w := fun _ => 1 / (r : ℝ)) (p := q)
    (fun _ _ => by positivity) w976825 (fun j _ => Set.mem_Ici.mpr (w190203 j))
  simp only [smul_eq_mul] at w513829
  have w800715 : c < ∑ j ∈ Finset.range r, 1 / (r : ℝ) * w754288 (q j) := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.range r) (f := fun _ => 1 / (r : ℝ) * c)
      (g := fun j => 1 / (r : ℝ) * w754288 (q j)) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j hj => mul_lt_mul_of_pos_left (hq j hj) (by positivity))
    rwa [← Finset.sum_mul, w976825, one_mul] at this
  have w850081 : ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j ≤ 2 * κ := by
    rw [← Finset.mul_sum]
    have : 1 / (r : ℝ) * ∑ j ∈ Finset.range r, q j ≤ 1 / (r : ℝ) * (r * w073250.w987722 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : 1 / (r : ℝ) * (r * w073250.w987722 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) =
        w073250.w987722 (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ := by field_simp
    linarith
  have hm0 : 0 ≤ ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (w190203 j)
  have := w539256 hm0 w850081 w169478
  linarith

section w816080
variable {Ω₁ Ω₂ α β : Type}

theorem w749940 {Ω' : Type} (ν : w403676 Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, E ω → F ω) : ν.w987722 E ≤ ν.w987722 F := by
  unfold w403676.w987722
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem w277544 {Ω' : Type} (ν : w403676 Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F G : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, G ω → E ω ∨ F ω) : ν.w987722 G ≤ ν.w987722 E + ν.w987722 F := by
  unfold w403676.w987722
  calc ∑ ω ∈ ν.supp.filter G, ν.w ω ≤ ∑ ω ∈ ν.supp.filter E ∪ ν.supp.filter F, ν.w ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_union] at hω ⊢
        rcases h ω hω.1 hω.2 with h' | h'
        · exact Or.inl ⟨hω.1, h'⟩
        · exact Or.inr ⟨hω.1, h'⟩
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg fun ω (_ : ω ∈ ν.supp.filter E ∩ ν.supp.filter F) => hw ω]

theorem w796202 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : w754288 (t ^ 2) ≤ 3 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp [w754288]
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  have w667311 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have : t ^ 2 * (1 - t⁻¹) ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hl (by positivity)
  have e : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by field_simp
  simp only [w754288, w667311]
  nlinarith

theorem w569017 (μ : w403676 Ω₁) (hμ : μ.w249543) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (w631446 : ∀ l, 2 * μ.w987722 (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.w987722 fun ω => lam ω = l) (ρ : ℝ) (hρ : 0 < ρ) :
    μ.w987722 (fun ω => ρ < (Z ω : ℝ)) ≤ 2 * μ.w974530 (fun ω => ρ < (Z ω : ℝ)) lam := by
  refine w552986 μ hμ _ lam fun l => le_trans ?_ (w631446 l)
  have := w749940 μ hμ.1 (E := fun ω => ρ < (Z ω : ℝ) ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
    (fun ω _ h => ⟨h.2, by have : (0 : ℝ) < Z ω := hρ.trans h.1; exact_mod_cast this⟩)
  linarith

theorem v563462 (ε θ : ℝ) (hε : 0 < ε) (w316566 : ε ≤ 1) (hθ : 0 < θ) (w258792 : θ ≤ 1 / 2) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), w164142 ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < v127925 μ₁ μ₂ X Y (r - 1 : ℕ) →
      κ₁ ≤ ((μ₁.v227210 μ₂).v003468 W).w987722 (fun p => (⌈κ₁ * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have w846707 : 0 < t := by positivity
  have w038255 : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨t ^ 2 / 2, by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr w262054
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.v227210 μ₂ with w494031
  have hν : ν.w249543 := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with w215133
  have w169478 : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have w275217 : w754288 (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := w796202 w846707.le w038255
    rw [w215133]; rw [ht] at this; linarith
  have w227885 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.v003468 W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [w403676.v003468, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have w351557 := w245776 ν hν W
  have w006328 : μ₁.w987722 (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.w987722 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.w987722 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine w277544 μ₁ h₁.1 fun ω _ h => ?_
    rw [w227885] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have w925771 : μ₂.w987722 (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.w987722 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.w987722 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine w277544 μ₂ h₂.1 fun ω _ h => ?_
    rw [w227885] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : w403676 Ω') (hμ : μ.w249543) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.w987722 (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.w987722 fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.w974530 (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.w974530 (fun ω => ρ < (Z ω : ℝ)) cl < ν.w974530 (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.w987722 (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.v003468 W).w987722 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D w631446 hnc w619423
    refine w659336 ν hν W D r hr (t ^ 2 / 2) c (by positivity) w169478 w275217 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have w693883 : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := w569017 μ hμ Z cl w631446 _ hρ
    have hmono := w749940 μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt w693883 h)
    have hH : θ / 8 < μ.w974530 (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.w974530 (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [w215133]; nlinarith
      linarith
  have w404684 : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.v003468 W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.v003468 W).w987722 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.v003468 W).w987722 (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (w749940 _ w351557 fun p hp hle => (hD p hp) ▸ hle)
  have w890128 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.v003468 W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have w545448 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.v003468 W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have w099937 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.w987722 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.w987722 fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have w468099 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.w987722 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.w987722 fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have w098009 : θ / 4 < μ₁.w987722 (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.w987722 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.w987722 (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.w987722 (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold v127925 at w262054
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases w098009 with h | h | h | h
  · exact w404684 (fun ω => 1 * X ω.1) (w890128 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (w099937 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact w404684 (fun ω => -1 * X ω.1) (w890128 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (w099937 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact w404684 (fun ω => 1 * Y ω.2) (w545448 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (w468099 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact w404684 (fun ω => -1 * Y ω.2) (w545448 (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (w468099 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)

end w816080

end w387988.w898504.w361104
