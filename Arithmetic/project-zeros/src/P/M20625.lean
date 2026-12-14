module

public import P.M52545

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701 w357961.w080701.w063112

theorem w031366 {α β γ : Type} {A : w131897 → α} {B : w131897 → β} {Z : w131897 → γ} (ha : w704569 A Z)
    (hb : w704569 B Z) : w704569 (v908891 A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem w606552 {α β γ : Type} {A : w131897 → α} {B : w131897 → β} {Z : w131897 → γ} (h₁ : w704569 A B)
    (h₂ : w704569 B Z) : w704569 A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem w900294 {α β : Type} {A : w131897 → α} {B : w131897 → β} (hA : Loc A) (hB : Loc B) (h₁ : w704569 A B)
    (h₂ : w704569 B A) : H A = H B :=
  le_antisymm (w899499 hB h₁) (w899499 hA h₂)

theorem w915621 {α β : Type} {A : w131897 → α} {Z : w131897 → β} (h : w704569 A Z)
    [Finite (Set.range Z)] : (Set.range A).ncard ≤ (Set.range Z).ncard := by
  have e : Set.range A = Set.range (fun c : Set.range Z => A c.2.choose) := by
    ext a
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨Z ω, ω, rfl⟩, h _ _ (⟨Z ω, ω, rfl⟩ : Set.range Z).2.choose_spec⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le _

theorem w409178 {K : Type} [Field K] (W : w058570 K) {q D Ω P : ℕ} [NeZero q] [NeZero D]
    {X'' : w131897 → ZMod q} {Y₀ : w131897 → ZMod D} (hU : w369767 (v908891 X'' Y₀)) (C : w131897 → ℕ) (Y' : w131897 → ZMod D)
    (hC : w704569 C (v908891 X'' Y₀))
    (hY' : w704569 Y' (v908891 (fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ)
    (hf : v780494 (fun ω => f (X'' ω, C ω) ≠
      ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω)) ≤ τ₀)
    (hg : v780494 (fun ω => g ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (w851296 W (v908891 X'' C))
      (w851296 W (v908891 (fun ω => ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω)) Y')) ≤
      2 * w176568 τ₀ (Real.log q + Real.log D) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : w131897 → ZMod q, X = fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have w000714 : ∀ ω, X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) = X ω := fun ω => by rw [hX]
  simp only [w000714] at hf hg ⊢
  rw [← hX] at hY'
  set V : w131897 → ZMod q × ZMod D := v908891 X'' Y₀ with hV
  have hL : Loc V := hU.1
  have w636690 : w704569 X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set w537404 : w131897 → ZMod P × ℕ := fun ω => (((X ω).val : ZMod P), (X ω).val / Ω) with w736808
  set Z₁ : w131897 → ZMod q × ℕ := v908891 X'' C with w641926
  set Z₂ : w131897 → (ZMod P × ℕ) × ZMod D := v908891 w537404 Y' with w369588
  have w864903 : w704569 Z₁ V := w031366 (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have w242939 : w704569 w537404 V := fun ω ω' e => by
    have h := w636690 ω ω' e
    simp only [w736808, h]
  have w546165 : w704569 Y' V :=
    w606552 hY' (w031366 w636690 fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have w563426 : w704569 Z₂ V := w031366 w242939 w546165
  have hL₁ : Loc Z₁ := hL.w966344 w864903
  have hL₂ : Loc Z₂ := hL.w966344 w563426
  have w769118 : Loc (v908891 Z₁ Z₂) := hL₁.v908891 hL₂
  have hcard : ∀ {α : Type} (A : w131897 → α), w704569 A V → (Set.range A).ncard ≤ q * D := by
    intro α A hA
    refine (w915621 hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hN : (Set.range (v908891 Z₁ Z₂)).ncard ≤ q * D := hcard _ (w031366 w864903 w563426)
  set w471043 : w131897 → ZMod q × ℕ := fun ω => g ((w537404 ω).1, (w537404 ω).2, Y' ω) with w631137
  set w101007 : w131897 → (ZMod P × ℕ) × ZMod D := fun ω => (((f (X'' ω, C ω)).1, (f (X'' ω, C ω)).2.1),
    (f (X'' ω, C ω)).2.2) with w179284
  have w150032 : w704569 w471043 Z₂ := fun ω ω' e => by
    simp only [w369588, Prod.ext_iff] at e; simp only [w631137, w736808] at e ⊢
    rw [e.1.1, e.1.2, e.2]
  have w328364 : w704569 w101007 Z₁ := fun ω ω' e => by
    simp only [w641926, Prod.ext_iff] at e; simp only [w179284]; rw [e.1, e.2]
  have hpg : v780494 (fun ω => v908891 Z₁ Z₂ ω ≠ v908891 w471043 Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (w262259 fun ω => ?_) hg
    simp only [w641926, w369588, w631137, w736808, ne_eq, Prod.ext_iff, and_true]
    exact ⟨fun h h' => h ⟨h'.1.symm, h'.2.symm⟩, fun h h' => h ⟨h'.1.symm, h'.2.symm⟩⟩
  have hpf : v780494 (fun ω => v908891 Z₁ Z₂ ω ≠ v908891 Z₁ w101007 ω) ≤ τ₀ := by
    refine le_of_eq_of_le (w262259 fun ω => ?_) hf
    simp only [w641926, w369588, w179284, w736808, ne_eq, Prod.ext_iff, true_and]
    constructor
    · intro h h'; exact h ⟨⟨h'.1.symm, h'.2.1.symm⟩, h'.2.2.symm⟩
    · intro h h'; exact h ⟨h'.1.1.symm, h'.1.2.symm, h'.2.symm⟩
  have w859586 : Loc (v908891 w471043 Z₂) := (hL₂.w966344 w150032).v908891 hL₂
  have w620509 : Loc (v908891 Z₁ w101007) := hL₁.v908891 (hL₁.w966344 w328364)
  have hA := w956931 w769118 w859586 hN
  have hB := w956931 w769118 w620509 hN
  have w427552 : w704569 (v908891 w471043 Z₂) (v908891 Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (w150032 ω ω' e2) e2
  have w953869 : w704569 (v908891 Z₁ w101007) (v908891 Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (w328364 ω ω' e1)
  have w535452 : H (v908891 (v908891 Z₁ Z₂) (v908891 w471043 Z₂)) = H (v908891 Z₁ Z₂) :=
    w900294 (w769118.v908891 w859586) w769118 (fun ω ω' e => Prod.ext e (w427552 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have w721216 : H (v908891 w471043 Z₂) = H Z₂ :=
    w900294 w859586 hL₂ (fun ω ω' e => Prod.ext (w150032 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have w634588 : H (v908891 (v908891 Z₁ Z₂) (v908891 Z₁ w101007)) = H (v908891 Z₁ Z₂) :=
    w900294 (w769118.v908891 w620509) w769118 (fun ω ω' e => Prod.ext e (w953869 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have w964046 : H (v908891 Z₁ w101007) = H Z₁ :=
    w900294 w620509 hL₁ (fun ω ω' e => Prod.ext e (w328364 ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [w535452, w721216] at hA
  rw [w634588, w964046] at hB
  set T : ℝ := Real.log q + Real.log D with hT
  have w587115 : Real.log ((q * D : ℕ) : ℝ) = T := by
    rw [hT, Nat.cast_mul, Real.log_mul (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne D)]
  have w823810 : 0 ≤ T := by rw [← w587115]; exact Real.log_natCast_nonneg _
  have mono : ∀ w855738 : ℝ, w855738 = v780494 (fun ω => v908891 Z₁ Z₂ ω ≠ v908891 w471043 Z₂ ω) ∨
      w855738 = v780494 (fun ω => v908891 Z₁ Z₂ ω ≠ v908891 Z₁ w101007 ω) → w855738 ≤ τ₀ →
      Real.binEntropy w855738 + w855738 * Real.log ((q * D : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro w855738 hpe hle
    have w643374 : 0 ≤ w855738 := by
      rcases hpe with rfl | rfl <;> exact w814336 _
    have w551961 : 0 ≤ τ₀ := w643374.trans hle
    have w427748 : Real.binEntropy w855738 ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨w643374, by linarith⟩ ⟨w551961, by linarith⟩ hle
    rw [w587115]
    nlinarith
  have hA' : H (v908891 Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (v908891 Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (w851296 W Z₁) (w851296 W Z₂) ≤ √(H (v908891 Z₁ Z₂) - H Z₂) + √(H (v908891 Z₁ Z₂) - H Z₁) := w626059 hL₁ hL₂
    _ ≤ w176568 τ₀ T + w176568 τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * w176568 τ₀ T := by ring

end w883580
