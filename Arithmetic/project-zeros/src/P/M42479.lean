module

public import P.M22798
public import P.M69315
public import P.M91278
public import P.M33249
public import P.M04957

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {D : Type} [Fintype D] [DecidableEq D]

theorem w054969 {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : w131897 → w778835 D (Ω * M)) :
    w369767 X ↔ w369767 (v908891 (fun o j => (((X o j).val : ℕ) : ZMod Ω)) (fun o j => (((X o j).val / Ω : ℕ) : ZMod M))) := by
  have hb := w685983.w794053 D Ω M (q := Ω * M) rfl
  constructor
  · intro hX
    exact w685983.w439253 hX hb
  · intro h
    let e := Equiv.ofBijective _ hb
    have h2 := w685983.w439253 h e.symm.bijective
    convert h2 using 1
    funext o
    exact (e.symm_apply_apply (X o)).symm

theorem w681604 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : w131897 → w778835 D q₁)
    (hX : w369767 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : w131897 → Θ) (f : w778835 D q₁ → Θ → w778835 D q₂),
      Indep X W ∧ w369767 (fun o => f (X o) (W o)) ∧
        v780494 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, w713276, f, hf⟩ := w269376.w711626 (D := D) h
  obtain ⟨W, hW, hi⟩ := w357961.w080701.w264918 Θ hX.1
  have w300802 : w369767 (v908891 X W) := w357961.w080701.w250976.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, w021286⟩ := w357961.w080701.w264918 Unit w300802.1
  have h3 := hf X W V (w357961.w080701.w250976.2 ⟨w300802, hV, w021286.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, w063112.w812984 h3.1, h3.2⟩

theorem w559515 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : w131897 → w778835 D q₂)
    (hX : w369767 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : w131897 → Θ) (f : w778835 D q₂ → Θ → w778835 D q₁),
      Indep X W ∧ w369767 (fun o => f (X o) (W o)) ∧
        v780494 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, w713276, f, hf⟩ := w269376.w864158 (D := D) h
  obtain ⟨W, hW, hi⟩ := w357961.w080701.w264918 Θ hX.1
  have w300802 : w369767 (v908891 X W) := w357961.w080701.w250976.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, w021286⟩ := w357961.w080701.w264918 Unit w300802.1
  have h3 := hf X W V (w357961.w080701.w250976.2 ⟨w300802, hV, w021286.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, w063112.w812984 h3.1, h3.2⟩

theorem w017396 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : w778835 D q₁ → Θ → w778835 D q₂),
      ∀ (X : w131897 → w778835 D q₁) (W : w131897 → Θ) {Γ : Type} [Fintype Γ] (V : w131897 → Γ), w369767 (v908891 (v908891 X W) V) →
        w369767 (v908891 (fun o => f (X o) (W o)) V) ∧
          v780494 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact w269376.w711626 h

theorem w357400 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : w778835 D q₂ → Θ → w778835 D q₁),
      ∀ (X : w131897 → w778835 D q₂) (W : w131897 → Θ) {Γ : Type} [Fintype Γ] (V : w131897 → Γ), w369767 (v908891 (v908891 X W) V) →
        w369767 (v908891 (fun o => f (X o) (W o)) V) ∧
          v780494 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact w269376.w864158 h

theorem w815037 {k M : ℕ} [NeZero k] [NeZero M] (E : w131897 → w778835 D k) (w391041 : w131897 → w778835 D M)
    (h : w369767 (v908891 E w391041)) :
    w369767 (fun o j => (((E o j).val + k * (w391041 o j).val : ℕ) : ZMod (k * M))) ∧
      ∀ o j, (((((E o j).val + k * (w391041 o j).val : ℕ) : ZMod (k * M)).val : ℕ) : ZMod k) = E o j := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hlt : ∀ (a : ZMod k) (b : ZMod M), a.val + k * b.val < k * M := by
    intro a b
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    calc a.val + k * b.val < k + k * b.val := by omega
      _ = k * (b.val + 1) := by ring
      _ ≤ k * M := Nat.mul_le_mul_left _ (by omega)
  have w107972 : ∀ (a : ZMod k) (b : ZMod M),
      (((a.val + k * b.val : ℕ) : ZMod (k * M))).val = a.val + k * b.val :=
    fun a b => ZMod.val_cast_of_lt (hlt a b)
  have hbij : Function.Bijective (fun p : w778835 D k × w778835 D M =>
      (fun j => (((p.1 j).val + k * (p.2 j).val : ℕ) : ZMod (k * M)) : w778835 D (k * M))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p p' hpp => ?_, ?_⟩
    · have hj : ∀ j, (p.1 j).val + k * (p.2 j).val = (p'.1 j).val + k * (p'.2 j).val := by
        intro j
        have := congrArg ZMod.val (congrFun hpp j)
        simpa only [w107972] using this
      have h1 : ∀ j, (p.1 j).val = (p'.1 j).val := by
        intro j
        have := congrArg (· % k) (hj j)
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
        exact this
      have h2 : ∀ j, (p.2 j).val = (p'.2 j).val := by
        intro j
        have := congrArg (· / k) (hj j)
        simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
        exact this
      exact Prod.ext (funext fun j => ZMod.val_injective _ (h1 j))
        (funext fun j => ZMod.val_injective _ (h2 j))
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
  refine ⟨w685983.w439253 h hbij, fun o j => ?_⟩
  rw [w107972, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem w161858 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} (Z : ∀ i, w131897 → Γ i)
    (w512847 : ∀ i, Loc (Z i)) (Θ : Type) [Fintype Θ] [Nonempty Θ] :
    ∃ W : w131897 → Θ, w369767 W ∧ Indep (fun o i => Z i o) W := by
  obtain ⟨W, hW, hi⟩ := w357961.w080701.w264918 Θ (w357961.w080701.Loc.v361912 w512847)
  exact ⟨W, hW, hi.symm⟩

theorem w727747 {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : w131897 → Θ)
    (hW : w369767 W) (h : Θ → Γ) (hH : w369767 (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), w369767 (v908891 (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  exact w232434.w727747 W hW h hH

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

theorem w083247 {q : ℕ} [NeZero q] (X : w131897 → w778835 w.D q) {Δ : Type} [Fintype Δ] (Z : w131897 → Δ)
    (hXZ : w369767 (v908891 X Z)) (w568087 : Δ → 𝓞 L) {w732326 : ℕ} (hB : ∀ δ, w154501 (w.v072991 1) (w568087 δ) ≤ w732326) :
    w369767 (v908891 (w.w425505 1 X (w568087 ∘ Z)) Z) ∧
      v780494 (fun o => w.w623945 1 (w.w425505 1 X (w568087 ∘ Z)) o ≠ w.w623945 1 X o + w568087 (Z o)) ≤ Fintype.card w.D * w732326 / q := by
  exact w600616.w083247 X Z hXZ w568087 hB

end w920300.v476373
