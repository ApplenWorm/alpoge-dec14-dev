module
public import P.M45971
public import P.M52545

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w903466 w357961.w080701 w357961.w080701.w063112

theorem w950039 {α β γ : Type} {A : w131897 → α} {B : w131897 → β} {Z : w131897 → γ} (ha : w704569 A Z)
    (hb : w704569 B Z) : w704569 (v908891 A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem w666354 {α β γ : Type} {A : w131897 → α} {B : w131897 → β} {Z : w131897 → γ} (h₁ : w704569 A B)
    (h₂ : w704569 B Z) : w704569 A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem w252010 {α β : Type} {A : w131897 → α} {B : w131897 → β} (hA : Loc A) (hB : Loc B) (h₁ : w704569 A B)
    (h₂ : w704569 B A) : H A = H B :=
  le_antisymm (w899499 hB h₁) (w899499 hA h₂)

theorem w156319 {α β : Type} {A : w131897 → α} {Z : w131897 → β} (h : w704569 A Z)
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

theorem w574228 {K : Type} [Field K] (W : w058570 K) {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (π : O) {q w962158 Ω : ℕ} [NeZero q] [NeZero w962158]
    {X'' : w131897 → w778835 D q} {Y₀ : w131897 → w778835 D w962158} (hU : w369767 (v908891 X'' Y₀)) (C : w131897 → ℕ) (Y' : w131897 → w778835 D w962158)
    (hC : w704569 C (v908891 X'' Y₀))
    (hY' : w704569 Y' (v908891 (fun ω => X'' ω - w909024 b q (π * w136914 b (Y₀ ω))) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : w778835 D q × ℕ → ((O ⧸ 𝔫) × (D → ℕ)) × w778835 D w962158) (g : ((O ⧸ 𝔫) × (D → ℕ)) × w778835 D w962158 → w778835 D q × ℕ)
    (hf : v780494 (fun ω => f (X'' ω, C ω) ≠
      ((Ideal.Quotient.mk 𝔫 (w136914 b (X'' ω - w909024 b q (π * w136914 b (Y₀ ω)))),
        w847494 Ω (X'' ω - w909024 b q (π * w136914 b (Y₀ ω)))), Y' ω)) ≤ τ₀)
    (hg : v780494 (fun ω => g ((Ideal.Quotient.mk 𝔫 (w136914 b (X'' ω - w909024 b q (π * w136914 b (Y₀ ω)))),
        w847494 Ω (X'' ω - w909024 b q (π * w136914 b (Y₀ ω)))), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (w851296 W (v908891 X'' C))
      (w851296 W (v908891 (fun ω => (Ideal.Quotient.mk 𝔫 (w136914 b (X'' ω - w909024 b q (π * w136914 b (Y₀ ω)))),
        w847494 Ω (X'' ω - w909024 b q (π * w136914 b (Y₀ ω))))) Y')) ≤
      2 * w176568 τ₀ (Fintype.card D * Real.log q + Fintype.card D * Real.log w962158) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : w131897 → w778835 D q, X = fun ω => X'' ω - w909024 b q (π * w136914 b (Y₀ ω)) := ⟨_, rfl⟩
  have w000714 : ∀ ω, X'' ω - w909024 b q (π * w136914 b (Y₀ ω)) = X ω := fun ω => by rw [hX]
  simp only [w000714] at hf hg ⊢
  rw [← hX] at hY'
  set V : w131897 → w778835 D q × w778835 D w962158 := v908891 X'' Y₀ with hV
  have hL : Loc V := hU.1
  have w636690 : w704569 X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set w537404 : w131897 → (O ⧸ 𝔫) × (D → ℕ) := fun ω => (Ideal.Quotient.mk 𝔫 (w136914 b (X ω)), w847494 Ω (X ω)) with w736808
  set Z₁ : w131897 → w778835 D q × ℕ := v908891 X'' C with w641926
  set Z₂ : w131897 → ((O ⧸ 𝔫) × (D → ℕ)) × w778835 D w962158 := v908891 w537404 Y' with w369588
  have w864903 : w704569 Z₁ V :=
    w950039 (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have w242939 : w704569 w537404 V := fun ω ω' e => by
    have h := w636690 ω ω' e
    simp only [w736808, h]
  have w546165 : w704569 Y' V :=
    w666354 hY' (w950039 w636690 fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have w563426 : w704569 Z₂ V := w950039 w242939 w546165
  have hL₁ : Loc Z₁ := hL.w966344 w864903
  have hL₂ : Loc Z₂ := hL.w966344 w563426
  have w769118 : Loc (v908891 Z₁ Z₂) := hL₁.v908891 hL₂
  set N : ℕ := q ^ Fintype.card D * w962158 ^ Fintype.card D with w902749
  have hcard : ∀ {α : Type} (A : w131897 → α), w704569 A V → (Set.range A).ncard ≤ N := by
    intro α A hA
    refine (w156319 hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
      Nat.card_eq_fintype_card]
  have hN : (Set.range (v908891 Z₁ Z₂)).ncard ≤ N := hcard _ (w950039 w864903 w563426)
  set w471043 : w131897 → w778835 D q × ℕ := fun ω => g (Z₂ ω) with w631137
  set w101007 : w131897 → ((O ⧸ 𝔫) × (D → ℕ)) × w778835 D w962158 := fun ω => f (Z₁ ω) with w179284
  have w150032 : w704569 w471043 Z₂ := fun ω ω' e => by
    show g (Z₂ ω) = g (Z₂ ω')
    rw [e]
  have w328364 : w704569 w101007 Z₁ := fun ω ω' e => by
    show f (Z₁ ω) = f (Z₁ ω')
    rw [e]
  have hpg : v780494 (fun ω => v908891 Z₁ Z₂ ω ≠ v908891 w471043 Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (w262259 fun ω => ?_) hg
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (w471043 ω, Z₂ ω) by rw [show w471043 ω = Z₁ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').1.symm
  have hpf : v780494 (fun ω => v908891 Z₁ Z₂ ω ≠ v908891 Z₁ w101007 ω) ≤ τ₀ := by
    refine le_of_eq_of_le (w262259 fun ω => ?_) hf
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (Z₁ ω, w101007 ω) by rw [show w101007 ω = Z₂ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').2.symm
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
    w252010 (w769118.v908891 w859586) w769118 (fun ω ω' e => Prod.ext e (w427552 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have w721216 : H (v908891 w471043 Z₂) = H Z₂ :=
    w252010 w859586 hL₂ (fun ω ω' e => Prod.ext (w150032 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have w634588 : H (v908891 (v908891 Z₁ Z₂) (v908891 Z₁ w101007)) = H (v908891 Z₁ Z₂) :=
    w252010 (w769118.v908891 w620509) w769118 (fun ω ω' e => Prod.ext e (w953869 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have w964046 : H (v908891 Z₁ w101007) = H Z₁ :=
    w252010 w620509 hL₁ (fun ω ω' e => Prod.ext e (w328364 ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [w535452, w721216] at hA
  rw [w634588, w964046] at hB
  set T : ℝ := Fintype.card D * Real.log q + Fintype.card D * Real.log w962158 with hT
  have w587115 : Real.log ((N : ℕ) : ℝ) = T := by
    rw [hT, w902749, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
        (pow_ne_zero _ (by exact_mod_cast NeZero.ne w962158)), Real.log_pow, Real.log_pow]
  have mono : ∀ w855738 : ℝ, w855738 = v780494 (fun ω => v908891 Z₁ Z₂ ω ≠ v908891 w471043 Z₂ ω) ∨
      w855738 = v780494 (fun ω => v908891 Z₁ Z₂ ω ≠ v908891 Z₁ w101007 ω) → w855738 ≤ τ₀ →
      Real.binEntropy w855738 + w855738 * Real.log ((N : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro w855738 hpe hle
    have w643374 : 0 ≤ w855738 := by
      rcases hpe with rfl | rfl <;> exact w814336 _
    have w551961 : 0 ≤ τ₀ := w643374.trans hle
    have w427748 : Real.binEntropy w855738 ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨w643374, by linarith⟩ ⟨w551961, by linarith⟩ hle
    have w404670 : 0 ≤ T := by rw [← w587115]; exact Real.log_natCast_nonneg _
    rw [w587115]
    nlinarith
  have hA' : H (v908891 Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (v908891 Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (w851296 W Z₁) (w851296 W Z₂) ≤ √(H (v908891 Z₁ Z₂) - H Z₂) + √(H (v908891 Z₁ Z₂) - H Z₁) := w626059 hL₁ hL₂
    _ ≤ w176568 τ₀ T + w176568 τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * w176568 τ₀ T := by ring

end w883580.Field
