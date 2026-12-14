module
public import P.M83297
public import P.M84343
public import P.M44495
public import P.M19287
public import P.M48336
public import P.M00539
public import P.M64612

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field w004462

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {w501155 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → v088177 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324}
  {p : v921748 L} {s : σ → ℝ} {cS : ℕ}

theorem w494284 (ST : w621322 w sc g w501155 S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L}
    (w651083 : NumberField.house (π : L) ≤ sc.T) (hW : w.w809109 ^ 10 ≤ sc.T) {w052507 : σ → Type} [∀ α, Fintype (w052507 α)]
    (X : w131897 → ∀ α, w778835 w.D (q α)) (Rx : w131897 → ∀ α, w052507 α) (U : w131897 → ∀ α, w778835 w.D (ST.w166199 α))
    (V₀ : w131897 → ∀ _ : σ, w778835 w.D (ST.h ^ 2)) (H : w131897 → ∀ _ : σ, w778835 w.D ST.h)
    (Lt : w131897 → ∀ α, w778835 w.D (ST.D α)) (Y₀ : w131897 → ∀ α, w778835 w.D (ST.D α))
    (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H Lt))) Y₀))) :
    let w249891 := w180815 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := w708559 (w.v072991 w501155) q ST.w166199 (fun _ => ST.h) ST.D (fun _ => π) X U w249891
    let U₀ : w131897 → ∀ α, w778835 w.D (ST.w166199 α) := fun ω α =>
      U ω α - w909024 (w.v072991 w501155) (ST.w166199 α) (π * w136914 (w.v072991 w501155) (w249891 ω α))
    w369767 (fun ω α => (Z ω α, U₀ ω α, w249891 ω α)) ∧ w369767 U₀ ∧
      (∀ α, w704569 (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, w249891 ω α))) ∧
      (∀ α, w369767 (v908891 (fun ω => X ω α) (fun ω => w249891 ω α))) ∧
      ∀ α, v780494 (fun ω => w.w623945 w501155 (fun ω => X ω α) ω ≠
        w.w623945 w501155 (fun ω => Z ω α) ω + w.w623945 w501155 (fun ω => U₀ ω α) ω) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  intro w249891 Z U₀
  have hT : w369767 (fun ω α => (Z ω α, U₀ ω α, w249891 ω α)) :=
    w163961.w308483 (w.v072991 w501155) π X Rx U V₀ H Lt Y₀ w573381
  have hXY : w369767 (fun ω α => (X ω α, w249891 ω α)) := w163961.w541519 X Rx U V₀ H Lt Y₀ w573381
  have w040044 : w369767 U := w063112.w812984 (w063112.w812984 (w063112.w949131 w573381))
  have k : ∀ ω α, X ω α = Z ω α + w909024 (w.v072991 w501155) (q α) (w136914 (w.v072991 w501155) (U ω α)) -
      w909024 (w.v072991 w501155) (q α) (π * w136914 (w.v072991 w501155) (w249891 ω α)) := by
    intro ω α
    simp only [Z, w708559]
    ring
  refine ⟨hT, ?_, ?_, fun α => (w834876.1 hXY).1 α, ?_⟩
  · let e : (∀ α, w778835 w.D (q α) × w778835 w.D (ST.w166199 α) × w778835 w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, w778835 w.D (ST.w166199 α)) × (∀ α, w778835 w.D (q α) × w778835 w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w063112.w812984 (w063112.w523873 hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, w094317, w679729⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + w909024 (w.v072991 w501155) (ST.w166199 α) (π * w136914 (w.v072991 w501155) (w249891 ω α)) :=
        (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + w909024 (w.v072991 w501155) (ST.w166199 α) (π * w136914 (w.v072991 w501155) (w249891 ω' α)) :=
        (sub_add_cancel _ _).symm
      rw [h1, h2, w094317, w679729]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, w679729]
  · intro α
    obtain ⟨B, hB, hnum⟩ := w515561.w205525 ST w651083 hW α
    have w410157 : w369767 (fun ω => Z ω α) := w063112.w812984 ((w834876.1 hT).1 α)
    have w072843 : w369767 (fun ω => U ω α) := (w834876.1 w040044).1 α
    exact le_trans (w648287.w910103 (w.v072991 w501155) (Z := fun ω => Z ω α) (X := fun ω => X ω α)
      (U := fun ω => U ω α) (t := fun ω => π * w136914 (w.v072991 w501155) (w249891 ω α)) w410157 w072843 (fun ω => k ω α)
      (fun ω => hB (w249891 ω α))) hnum

theorem w842025 (ST : w621322 w sc g w501155 S hi q J p s cS) {w052507 : σ → Type} [∀ α, Fintype (w052507 α)]
    (X : w131897 → ∀ α, w778835 w.D (q α)) (Rx : w131897 → ∀ α, w052507 α) (U : w131897 → ∀ α, w778835 w.D (ST.w166199 α))
    (V₀ : w131897 → ∀ _ : σ, w778835 w.D (ST.h ^ 2)) (H : w131897 → ∀ _ : σ, w778835 w.D ST.h)
    (Lt : w131897 → ∀ α, w778835 w.D (ST.D α)) (Y₀ : w131897 → ∀ α, w778835 w.D (ST.D α))
    (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H Lt))) Y₀))) :
    w369767 (w029214 ST V₀ H Lt) ∧ ∀ α, v780494 (fun ω => w359468 (fun _ => ST.h) ST.D
      (w180815 (fun _ => ST.h) ST.D V₀ Y₀) (w205727 (fun _ => ST.h) ST.D H Lt Y₀) ω α ≠ w029214 ST V₀ H Lt ω α) ≤
        2 * (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hG : w369767 (v908891 U (v908891 V₀ (v908891 H Lt))) := w063112.w812984 (w063112.w949131 w573381)
  refine ⟨w163961.w160575 (n := ST.D) hG, fun α => ?_⟩
  have w121660 : w369767 H := w063112.w812984 (w063112.w949131 (w063112.w949131 hG))
  have hH : w369767 (fun ω => H ω α) := (w834876.1 w121660).1 α
  have hb := w648287.w747847 (n := ST.D α) (V₀ := fun ω => V₀ ω α) (Lt := fun ω => Lt ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  exact le_trans hb (div_le_div_of_nonneg_right (by linarith) hh.le)

theorem w336579 (ST : w621322 w sc g w501155 S hi q J p s cS) {π : 𝓞 L} {w052507 : σ → Type}
    [∀ α, Fintype (w052507 α)] (X : w131897 → ∀ α, w778835 w.D (q α)) (Rx : w131897 → ∀ α, w052507 α)
    (U : w131897 → ∀ α, w778835 w.D (ST.w166199 α)) (V₀ : w131897 → ∀ _ : σ, w778835 w.D (ST.h ^ 2))
    (H : w131897 → ∀ _ : σ, w778835 w.D ST.h) (Lt : w131897 → ∀ α, w778835 w.D (ST.D α)) (Y₀ : w131897 → ∀ α, w778835 w.D (ST.D α))
    (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H Lt))) Y₀))) (w008238 : w328301)
    (w504167 : w205776 w008238 (w708559 (w.v072991 w501155) q ST.w166199 (fun _ => ST.h) ST.D (fun _ => π) X U
        (w180815 (fun _ => ST.h) ST.D V₀ Y₀)) =
      w708559 (w.v072991 w501155) q ST.w166199 (fun _ => ST.h) ST.D (fun _ => π) X U (w180815 (fun _ => ST.h) ST.D V₀ Y₀))
    (w372342 : w205776 w008238 U = U)
    (w485397 : w205776 w008238 (w205727 (fun _ => ST.h) ST.D H Lt Y₀) = w205727 (fun _ => ST.h) ST.D H Lt Y₀)
    (w943716 : w205776 w008238 (w180815 (fun _ => ST.h) ST.D V₀ Y₀) =
      w359468 (fun _ => ST.h) ST.D (w180815 (fun _ => ST.h) ST.D V₀ Y₀) (w205727 (fun _ => ST.h) ST.D H Lt Y₀)) :
    w369767 (fun ω α => (X ω α, w205727 (fun _ => ST.h) ST.D H Lt Y₀ ω α)) ∧
      ∀ α, v780494 (fun ω => w205776 w008238 X ω α ≠ w.w425505 w501155 (fun ω => X ω α)
        (fun ω => -(π * w.w623945 w501155 (fun ω => w205727 (fun _ => ST.h) ST.D H Lt Y₀ ω α) ω)) ω) ≤
          (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨w163961.w930982 X Rx U V₀ H Lt Y₀ w573381, fun α => ?_⟩
  have w742452 : w369767 (fun ω => w180815 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    w063112.w949131 ((w834876.1 (w163961.w541519 X Rx U V₀ H Lt Y₀ w573381)).1 α)
  set w249891 := w180815 (fun _ => ST.h) ST.D V₀ Y₀ with w082042
  set W := w205727 (fun _ => ST.h) ST.D H Lt Y₀ with hW
  set Z := w708559 (w.v072991 w501155) q ST.w166199 (fun _ => ST.h) ST.D (fun _ => π) X U w249891 with w512847
  have k : ∀ ω, X ω α = Z ω α + w909024 (w.v072991 w501155) (q α) (w136914 (w.v072991 w501155) (U ω α)) -
      w909024 (w.v072991 w501155) (q α) (π * w136914 (w.v072991 w501155) (w249891 ω α)) := by
    intro ω
    rw [w512847]
    simp only [w708559]
    ring
  have hX' : ∀ ω, w205776 w008238 X ω α = X ω α + w909024 (w.v072991 w501155) (q α) (π * w136914 (w.v072991 w501155) (w249891 ω α)) -
      w909024 (w.v072991 w501155) (q α) (π * w136914 (w.v072991 w501155)
        (fun j => w249891 ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)))) := by
    intro ω
    have eZ : Z (w008238.1.symm ω) α = Z ω α := congrFun (congrFun w504167 ω) α
    have w094317 : U (w008238.1.symm ω) α = U ω α := congrFun (congrFun w372342 ω) α
    have w679729 : w249891 (w008238.1.symm ω) α = fun j => w249891 ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun w943716 ω) α
    show X (w008238.1.symm ω) α = _
    rw [k (w008238.1.symm ω), eZ, w094317, w679729, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := w648287.w738094 (w.v072991 w501155) π (X := fun ω => X ω α) (X' := fun ω => w205776 w008238 X ω α)
    (Y := fun ω => w249891 ω α) (W := fun ω => W ω α) w742452 hX' hM
  have e : (Fintype.card w.D : ℝ) * (1 / ST.h) = Fintype.card w.D / ST.h := by ring
  exact le_trans hb e.le

end w883580.Field.v690086
