module

public import P.M22798

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w269376
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {D : Type} [Fintype D] [DecidableEq D]

def w960065 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) : ZMod q₁ × ZMod q₂ ≃ ZMod q₂ × ZMod q₁ where
  toFun p := if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1)
  invFun p := if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1)
  left_inv := by
    rintro ⟨a, u⟩
    by_cases hu : u.val < q₁
    · have ha : ((a.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)]; exact a.val_lt
      simp only [hu, if_true]
      rw [if_pos ha]
      refine Prod.ext ?_ ?_
      · show (((a.val : ZMod q₂)).val : ZMod q₁) = a
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h), ZMod.natCast_zmod_val]
      · show (((u.val : ZMod q₁)).val : ZMod q₂) = u
        rw [ZMod.val_cast_of_lt hu, ZMod.natCast_zmod_val]
    · simp only [hu, if_false]
  right_inv := by
    rintro ⟨c, b⟩
    by_cases hc : c.val < q₁
    · have hb : ((b.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h)]; exact b.val_lt
      simp only [hc, if_true]
      rw [if_pos hb]
      refine Prod.ext ?_ ?_
      · show (((c.val : ZMod q₁)).val : ZMod q₂) = c
        rw [ZMod.val_cast_of_lt hc, ZMod.natCast_zmod_val]
      · show (((b.val : ZMod q₂)).val : ZMod q₁) = b
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h), ZMod.natCast_zmod_val]
    · simp only [hc, if_false]

theorem w416520 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₁ × ZMod q₂) :
    w960065 h p = if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1) := rfl

theorem w175762 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₂ × ZMod q₁) :
    (w960065 h).symm p = if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1) := rfl

theorem w041186 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (a : ZMod q₁) (u : ZMod q₂)
    (hu : u.val < q₁) : (w960065 h (a, u)).1.val = a.val := by
  rw [w416520, if_pos hu]
  exact ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)

theorem w265803 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (x : ZMod q₂) (u : ZMod q₁)
    (hx : x.val < q₁) : ((w960065 h).symm (x, u)).1.val = x.val := by
  rw [w175762, if_pos hx]
  exact ZMod.val_cast_of_lt hx

def w750526 {α β γ δ : Type} (σ : α × β ≃ γ × δ) : (D → α) × (D → β) ≃ (D → γ) × (D → δ) where
  toFun p := (fun j => (σ (p.1 j, p.2 j)).1, fun j => (σ (p.1 j, p.2 j)).2)
  invFun p := (fun j => (σ.symm (p.1 j, p.2 j)).1, fun j => (σ.symm (p.1 j, p.2 j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp

def w154686 {α β γ δ Γ : Type} (σ : α × β ≃ γ × δ) :
    ((D → α) × (D → β)) × Γ ≃ ((D → γ) × Γ) × (D → δ) where
  toFun z := (((w750526 σ z.1).1, z.2), (w750526 σ z.1).2)
  invFun y := ((w750526 σ).symm (y.1.1, y.2), y.1.2)
  left_inv z := by simp
  right_inv y := by simp

theorem w404987 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (σ : α × β ≃ γ × δ)
    (X : w131897 → D → α) (W : w131897 → D → β) {Γ : Type} [Fintype Γ] (V : w131897 → Γ) (h : w369767 (v908891 (v908891 X W) V)) :
    w369767 (v908891 (fun o j => (σ (X o j, W o j)).1) V) := by
  have h1 := w063112.w523873 h (w154686 (D := D) (Γ := Γ) σ)
  exact w063112.w812984 (E := fun o => (w154686 (D := D) (Γ := Γ) σ (v908891 (v908891 X W) V o)).1)
    (E' := fun o => (w154686 (D := D) (Γ := Γ) σ (v908891 (v908891 X W) V o)).2) h1

theorem w068157 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem w521121 (A : D → w131897 → Prop) : v780494 (fun o => ∃ j, A j o) ≤ ∑ j, v780494 (A j) := by
  have hs : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by ext; simp
  unfold v780494
  rw [hs]
  exact measureReal_iUnion_fintype_le _

theorem w336835 {q₁ q₂ : ℕ} [NeZero q₂] (h : q₁ ≤ q₂) {E : w131897 → ZMod q₂} (hE : w369767 E) :
    v780494 (fun o => ¬ (E o).val < q₁) ≤ ((q₂ : ℝ) - q₁) / q₂ := by
  rw [w063112.w134808 hE (fun u => ¬ u.val < q₁)]
  unfold w932335.v780494
  rw [ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub h]
  have key : ∀ s : Finset (ZMod q₂), (∀ u ∈ s, ¬ u.val < q₁) → s.card ≤ q₂ - q₁ := by
    intro s hs
    calc s.card = (s.image ZMod.val).card := (Finset.card_image_of_injective _ (ZMod.val_injective q₂)).symm
      _ ≤ (Finset.Ico q₁ q₂).card := by
          refine Finset.card_le_card fun n hn => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Ico.mpr ⟨not_lt.mp (hs a ha), a.val_lt⟩
      _ = q₂ - q₁ := Nat.card_Ico _ _
  exact Nat.cast_le.mpr (key _ fun u hu => by simp only [Finset.mem_filter] at hu; exact hu.2)

theorem w871798 {q₁ q₂ : ℕ} : ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ = Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem w711626 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : w778835 D q₁ → Θ → w778835 D q₂),
      ∀ (X : w131897 → w778835 D q₁) (W : w131897 → Θ) {Γ : Type} [Fintype Γ] (V : w131897 → Γ), w369767 (v908891 (v908891 X W) V) →
        w369767 (v908891 (fun o => f (X o) (W o)) V) ∧
          v780494 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₂, inferInstance, inferInstance, fun x w j => (w960065 h (x j, w j)).1, ?_⟩
  intro X W Γ _ V w896458
  refine ⟨w404987 (w960065 h) X W V w896458, ?_⟩
  have hW : w369767 W := w063112.w949131 (w063112.w812984 w896458)
  have w253854 : ∀ j, w369767 fun o => W o j := fun j => ((w834876 (E := fun j o => W o j)).mp hW).1 j
  calc _ ≤ v780494 (fun o => ∃ j, ¬ (W o j).val < q₁) :=
        w068157 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (w041186 h _ _ hlt)⟩
    _ ≤ ∑ j, v780494 (fun o => ¬ (W o j).val < q₁) := w521121 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => w336835 h (w253854 j)
    _ = _ := w871798

theorem w864158 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : w778835 D q₂ → Θ → w778835 D q₁),
      ∀ (X : w131897 → w778835 D q₂) (W : w131897 → Θ) {Γ : Type} [Fintype Γ] (V : w131897 → Γ), w369767 (v908891 (v908891 X W) V) →
        w369767 (v908891 (fun o => f (X o) (W o)) V) ∧
          v780494 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₁, inferInstance, inferInstance, fun x w j => ((w960065 h).symm (x j, w j)).1, ?_⟩
  intro X W Γ _ V w896458
  refine ⟨w404987 (w960065 h).symm X W V w896458, ?_⟩
  have hX : w369767 X := w063112.w812984 (w063112.w812984 w896458)
  have w404303 : ∀ j, w369767 fun o => X o j := fun j => ((w834876 (E := fun j o => X o j)).mp hX).1 j
  calc _ ≤ v780494 (fun o => ∃ j, ¬ (X o j).val < q₁) :=
        w068157 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (w265803 h _ _ hlt)⟩
    _ ≤ ∑ j, v780494 (fun o => ¬ (X o j).val < q₁) := w521121 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => w336835 h (w404303 j)
    _ = _ := w871798

end w920300.v476373.w269376

end
