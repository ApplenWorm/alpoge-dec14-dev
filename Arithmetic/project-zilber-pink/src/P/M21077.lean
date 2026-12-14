module

public import P.M53389

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

theorem w191990 {σ Γ : Type} [Fintype σ] [DecidableEq σ] {Z : w131897 → Γ} (w512847 : Loc Z) {N m : ℕ} [NeZero N]
    [NeZero m] (hm : m ≤ N) {X : w131897 → ZMod N} (hX : w369767 X) (hXZ : Indep X Z) {V : σ → w131897 → ℤ}
    (hV : ∀ β, w704569 (V β) Z) {E : σ → w131897 → ZMod m} (hE : w369767 (fun ω β => E β ω)) :
    ∃ E' : Option σ → w131897 → ZMod m, w369767 (fun ω α => E' α ω) ∧
      (∀ β, v780494 (fun ω => E' (some β) ω ≠ w398963 m (V β) ω) ≤ v780494 (fun ω => E β ω ≠ w398963 m (V β) ω)) ∧
      v780494 (fun ω => E' none ω ≠ w398963 m (w136914 X) ω) ≤ m / N := by
  classical
  set w862183 : w131897 → (σ → ZMod m) := fun ω β => E β ω with w553300
  obtain ⟨I, w750698, hXI⟩ := w063112.w334028 w512847 hX.1
  have hci : w917932 Z w862183 Z := by
    refine ⟨w512847, hE.1, w512847, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : v780494 (fun ω => Z ω = c ∧ w862183 ω = z ∧ Z ω = c) = v780494 (fun ω => w862183 ω = z ∧ Z ω = c) :=
        w063112.w262259 fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : v780494 (fun ω => Z ω = c ∧ Z ω = c) = v780494 (fun ω => Z ω = c) :=
        w063112.w262259 fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : v780494 (fun ω => Z ω = c ∧ w862183 ω = z ∧ Z ω = e) = 0 :=
        w063112.w030168 fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : v780494 (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        w063112.w030168 fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, w455624, w090448⟩ := hci.w855205 (fun _ _ h => h) w750698
  set E₁ : w131897 → (σ → ZMod m) := w205776 g w862183 with w371426
  have hT : Indep (w886509 I₁) (v908891 X Z) :=
    w188743 (w063112.w866709 I₁)
      (by simpa using w063112.w020749 hXI w750698) hd.symm
  have w029736 : Indep X (v908891 (w886509 I₁) Z) := (Indep.v084743 hT hXZ).2
  have w240222 : Indep X E₁ :=
    w029736.mono (w063112.w656511 X) fun ω ω' h => w090448 ω ω' (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)
  have w493624 : w369767 E₁ := hE.w205776 g
  have hgV : ∀ β, w205776 g (V β) = V β := fun β => funext fun ω =>
    hV β _ _ (congrFun w455624 ω)
  obtain ⟨w213904, Q, w089491, w997125, hsplit⟩ := w528022 hm hX w240222
  have w982553 : w369767 w213904 := w063112.w812984 w089491
  have w992468 : Indep w213904 E₁ := w997125.mono (w063112.w918754 w213904 Q) (w063112.w656511 E₁)
  have w286148 : w369767 (v908891 w213904 E₁) := w250976.2 ⟨w982553, w493624, w992468⟩
  refine ⟨fun α ω => Option.elim α (w213904 ω) (fun β => E₁ ω β), ?_, fun β => ?_, ?_⟩
  · have h := w063112.w523873 w286148 (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  ·
    have hloc : Loc (fun ω => E β ω ≠ w398963 m (V β) ω) :=
      (Loc.v908891 (hE.1.comp fun t => t β) (w512847.w966344 (hV β))).comp fun p : ZMod m × ℤ => p.1 ≠ (p.2 : ZMod m)
    have : (fun ω => (Option.elim (some β) (w213904 ω) fun β => E₁ ω β) ≠ w398963 m (V β) ω) =
        w205776 g (fun ω => E β ω ≠ w398963 m (V β) ω) := by
      funext ω
      simp only [Option.elim_some, w371426, w205776, Function.comp_apply, w398963, w553300]
      rw [show V β (g.1.symm ω) = V β ω from congrFun (hgV β) ω]
    rw [this, w428642 g hloc]
  ·
    refine le_trans (MeasureTheory.measureReal_mono fun ω (hω : w213904 ω ≠ w398963 m (w136914 X) ω) => ?_) hsplit
    intro h
    apply hω
    simp only [w398963, w136914] at h ⊢
    rw [h]
    push_cast
    simp

end w883580
