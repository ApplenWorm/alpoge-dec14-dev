module
public import P.M46938
public import P.M24412
public import P.M90108
public import P.M95083
public import P.M43052
public import P.M67009
public import P.M26592
public import P.M38984

@[expose] public section

noncomputable section
namespace w387988.w898504.w213837
open Finset Real NumberField IsDedekindDomain w735119
open scoped Classical

variable {Ω α β γ δ : Type}

private lemma w021769 (hE : w003576) {μ : w403676 Ω} (hμ : μ.w249543) (X : Ω → α) (Z : Ω → γ)
    (Y : Ω → β) : μ.w974530 (fun ω => (X ω, Z ω)) Y ≤ μ.w974530 X Y + μ.w974530 Z Y := by
  have h1 := (hE μ X Y Z hμ).2.2.2.2.2
  have h2 := (hE μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 fun ω _ ω' _ h => congrArg Prod.fst h
  linarith

private lemma w664001 (hE : w003576) {μ : w403676 Ω} (hμ : μ.w249543) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.w321621 (fun ω => (W ω, Y ω)) X) : μ.w974530 X W ≤ μ.w974530 Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := w985996.w053731 μ X Y W
  linarith

private lemma w780837 (hE : w003576) {μ : w403676 Ω} (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : μ.w321621 Z Y) : μ.w974530 X Z ≤ μ.w974530 X Y :=
  (hE μ X Y Z hμ).2.2.2.1 h

private lemma w289081 (μ : w403676 Ω) (hμ : μ.w249543) (W : Ω → γ) : (μ.v003468 W).w249543 := by
  refine ⟨w677773.w245776 μ hμ W, ?_⟩
  have h := w099631.w647791 μ W hμ fun _ => True
  simp only [w403676.w987722, filter_true] at h
  rw [h]
  exact hμ.2

variable {K : Type} [Field K] [NumberField K]

theorem w336523 (hE : w003576) {ε κ w241775 w506343 : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : v750023 K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.w587621 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} {Δ : ℕ} (m : K → ℤ)
    (hy : (σ.v008408 B C).w974530 (fun ω => w055047 q (σ.n q + lift Δ) ω.2.1) (fun ω => v711957 P σ.n ω.2.1) ≤ w241775)
    (hξ : (σ.v008408 B C).w974530
      (fun ω => (v538031 q m Δ ω.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ w506343) :
    ((σ.v008408 B C).v003468 fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)).w974530
      (fun x => (v538031 q m Δ x.1.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        w055047 q (σ.n q + lift Δ + v538031 q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        w055047 q (σ.n q + lift Δ) x.1.2.1, w055047 q (σ.n q + lift Δ) x.2.2.1))
      (fun x => (Quotient.mk σ.F (x.1.1, x.1.2.2), v711957 P σ.n x.1.2.1)) ≤ 2 * w241775 + 2 * w506343 := by
  have w573381 := hst.1
  set μ := σ.v008408 B C with w795119
  have hμ : μ.w249543 := w677773.w586212 w573381.2.1 hB hC
  set ν := μ.v003468 fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1) with w132548
  have hν : ν.w249543 := w289081 μ hμ _
  have hsupp : ∀ x ∈ ν.supp, (x.1.1 ∈ σ.A' ∧ x.1.2.1 ∈ B ∧ x.1.2.2 ∈ C) ∧ (x.2.1 ∈ σ.A' ∧ x.2.2.1 ∈ B ∧ x.2.2.2 ∈ C) ∧
      x.1.1 + x.1.2.1 = x.2.1 + x.2.2.1 ∧ v711957 P σ.n x.1.1 = v711957 P σ.n x.2.1 := by
    intro x hx
    simp only [w132548, w795119, w403676.v003468, v750023.v008408, w403676.v656763, mem_filter, mem_product, Prod.mk.injEq] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  set e : K → ℤ := v538031 q m Δ
  set k : ℤ := σ.n q + lift Δ
  set w609625 : K × K × K → Quotient σ.F := fun ω => Quotient.mk σ.F (ω.1, ω.2.2)
  set V : (K × K × K) × (K × K × K) → Quotient σ.F × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun x => (w609625 x.1, v711957 P σ.n x.1.2.1)
  set X₁ : (K × K × K) × (K × K × K) → ℤ × Set K := fun x => (e x.1.2.2, w055047 q (k + e x.1.2.2) (x.1.1 * x.1.2.2))
  set X₂ : (K × K × K) × (K × K × K) → Set K := fun x => w055047 q (k + e x.1.2.2) (x.2.1 * x.1.2.2)
  set X₃ : (K × K × K) × (K × K × K) → Set K := fun x => w055047 q k x.1.2.1
  set X₄ : (K × K × K) × (K × K × K) → Set K := fun x => w055047 q k x.2.2.1
  have w735262 : ν.w974530 (fun x => (e x.1.2.2, w055047 q (k + e x.1.2.2) (x.1.1 * x.1.2.2), X₂ x, X₃ x, X₄ x)) V ≤
      ν.w974530 (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V :=
    w664001 hE hν _ _ V fun x _ x' _ h => by
      simp only [Prod.mk.injEq, X₁] at h ⊢
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsplit : ν.w974530 (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V ≤
      ν.w974530 X₁ V + ν.w974530 X₂ V + ν.w974530 X₃ V + ν.w974530 X₄ V := by
    have a1 := w021769 hE hν X₁ (fun x => (X₂ x, X₃ x, X₄ x)) V
    have a2 := w021769 hE hν X₂ (fun x => (X₃ x, X₄ x)) V
    have a3 := w021769 hE hν X₃ X₄ V
    linarith
  have h₁ : ν.w974530 X₁ V ≤ w506343 := by
    have s1 := w780837 hE hν X₁ (fun x => w609625 x.1) V fun x _ x' _ h => congrArg Prod.fst h
    have s2 : ν.w974530 X₁ (fun x => w609625 x.1) = μ.w974530
        (fun ω => (e ω.2.2, w055047 q (k + e ω.2.2) (ω.1 * ω.2.2))) w609625 :=
      w099631.w282982 ν μ _ _ _ _ fun E =>
        w099631.w647791 μ _ hμ fun ω => E ((e ω.2.2, w055047 q (k + e ω.2.2) (ω.1 * ω.2.2)), w609625 ω)
    linarith
  have h₂ : ν.w974530 X₂ V ≤ w506343 := by
    have s0 := w664001 hE hν X₂
      (fun x => (e x.1.2.2, w055047 q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) V fun x _ x' _ h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2
    have w557112 : ν.w321621 V (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) := by
      intro x hx x' hx' h
      simp only [V, w609625, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := hsupp x hx
      obtain ⟨w860464, h2', w977972, w110434⟩ := hsupp x' hx'
      have e1 : Quotient.mk σ.F (x.2.1, x.1.2.2) = Quotient.mk σ.F (x.1.1, x.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (w573381.2.2.2.2 _ h1.1 _ h2.1 _ h1.2.2 h4))
      have e2 : Quotient.mk σ.F (x'.2.1, x'.1.2.2) = Quotient.mk σ.F (x'.1.1, x'.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (w573381.2.2.2.2 _ w860464.1 _ h2'.1 _ w860464.2.2 w110434))
      dsimp only
      rw [e1, e2]
      exact h.1
    have s1 := w780837 hE hν
      (fun x => (e x.1.2.2, w055047 q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) _ V w557112
    have s2 : ν.w974530 (fun x => (e x.1.2.2, w055047 q (k + e x.1.2.2) (x.2.1 * x.1.2.2)))
        (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) =
        μ.w974530 (fun ω => (e ω.2.2, w055047 q (k + e ω.2.2) (ω.1 * ω.2.2))) w609625 := by
      refine w099631.w282982 ν μ _ _ _ _ fun E => ?_
      have hx := w664972.w261079 σ.A' B C (fun p => (p.1 + p.2, v711957 P σ.n p.1))
        fun x => E ((e x.1.2.2, w055047 q (k + e x.1.2.2) (x.1.1 * x.1.2.2)), w609625 x.1)
      rw [← w099631.w647791 μ _ hμ fun ω => E ((e ω.2.2, w055047 q (k + e ω.2.2) (ω.1 * ω.2.2)), w609625 ω)]
      exact hx
    linarith
  have h₃ : ν.w974530 X₃ V ≤ w241775 := by
    have s1 := w780837 hE hν X₃ (fun x => v711957 P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have s2 : ν.w974530 X₃ (fun x => v711957 P σ.n x.1.2.1) =
        μ.w974530 (fun ω => w055047 q k ω.2.1) (fun ω => v711957 P σ.n ω.2.1) :=
      w099631.w282982 ν μ _ _ _ _ fun E =>
        w099631.w647791 μ _ hμ fun ω => E (w055047 q k ω.2.1, v711957 P σ.n ω.2.1)
    linarith
  have h₄ : ν.w974530 X₄ V ≤ w241775 := by
    have s1 := w780837 hE hν X₄ (fun x => v711957 P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have hb : ∀ x ∈ ν.supp, v711957 P σ.n x.1.2.1 = v711957 P σ.n x.2.2.1 := by
      intro x hx
      obtain ⟨-, -, h3, h4⟩ := hsupp x hx
      have w779527 : x.1.2.1 = (x.1.1 + x.1.2.1) - x.1.1 := by ring
      have eb' : x.2.2.1 = (x.1.1 + x.1.2.1) - x.2.1 := by rw [h3]; ring
      rw [w779527, eb']
      exact w652534.w957309 P σ.n _ h4
    have s2 : ν.w974530 X₄ (fun x => v711957 P σ.n x.1.2.1) = ν.w974530 X₄ (fun x => v711957 P σ.n x.2.2.1) :=
      w985996.w651252 hE hν _ _ _
        (fun x hx x' hx' h => by rw [← hb x hx, ← hb x' hx']; exact h)
        (fun x hx x' hx' h => by rw [hb x hx, hb x' hx']; exact h)
    have w624511 : ν.w974530 X₄ (fun x => v711957 P σ.n x.2.2.1) =
        μ.w974530 (fun ω => w055047 q k ω.2.1) (fun ω => v711957 P σ.n ω.2.1) :=
      w099631.w282982 ν μ _ _ _ _ fun E =>
        w099631.w464647 μ _ hμ fun ω => E (w055047 q k ω.2.1, v711957 P σ.n ω.2.1)
    linarith
  have := w735262.trans hsplit
  linarith

end w387988.w898504.w213837
