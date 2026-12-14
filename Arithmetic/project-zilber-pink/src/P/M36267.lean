module

public import P.M01139

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803.w110713
open _root_.w357961 _root_.w357961.w075803
open w080701

section w369767
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem w523873 {E : w131897 → Γ} (h : w369767 E) (e : Γ ≃ Δ) : w369767 fun ω => e (E ω) :=
  w063112.w523873 h e

theorem w866054 {E : w131897 → Γ} (h : w369767 E) : w369767 fun ω (_ : Unit) => E ω :=
  w523873 h (Equiv.funUnique Unit Γ).symm

theorem w644385 {E : Fin 2 → w131897 → Γ} : (w369767 fun ω α => E α ω) ↔ w369767 (v908891 (E 0) (E 1)) := by
  refine ⟨fun h => w523873 h (piFinTwoEquiv fun _ => Γ), fun h => ?_⟩
  convert w523873 h (piFinTwoEquiv fun _ => Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl

theorem w082672 [AddCommGroup Γ] {A B : w131897 → Γ} (h : w369767 (v908891 A B)) :
    w369767 (v908891 (fun ω => A ω + B ω) B) :=
  w523873 h ((Equiv.prodComm _ _).trans
    ((Equiv.prodShear (Equiv.refl Γ) Equiv.addRight).trans (Equiv.prodComm _ _)))

theorem w856947 {E : w131897 → Γ} (h : w369767 E) (A : Finset Γ) :
    v780494 (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  classical
  refine (w063112.w134808 h fun x : Γ => x ∈ A).trans_le ?_
  unfold w932335.v780494
  gcongr
  exact fun x hx => by simpa using hx

theorem w093035 [AddCommGroup Γ] {Z : w131897 → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [w063112.w507745 hI]
  exact w932335.w340130 _

end w369767

theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := w063112.w814336 A

theorem w344807 {A A' : w131897 → Prop} (h : ∀ ω, A ω → A' ω) : v780494 A ≤ v780494 A' :=
  measureReal_mono fun ω => h ω

theorem w458821 {S : w131897 → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  let C : w131897 → Fin 2 := fun ω => ⟨S ω / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω)⟩
  have hR : Loc fun ω => S ω % q := h.w966344 fun _ _ e => by simp only [e]
  have hC : Loc C := h.w966344 fun _ _ e => by simp only [C, e]
  have h₁ : H S ≤ H (v908891 (fun ω => S ω % q) C) := w899499 (hR.v908891 hC) fun ω ω' e => by
    simp only [v908891, C, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod (S ω) q, e.1, e.2, Nat.div_add_mod]
  have h₂ := w011795 hR hC
  have h₃ : H C ≤ Real.log 2 := by simpa using w093035 hC
  linarith

theorem w340956 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := by
  have hε0 : 0 ≤ ε := h0.trans h
  have hh := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hε0, by linarith⟩ h
  linarith [mul_le_mul h hab ha hε0]

theorem w268089 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : w131897) : w454046 q l ω < q :=
  (ω (v558972 q l)).2.trans_eq (Nat.sub_add_cancel hq)

def w927601 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def v004607 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : w131897) : Fin q := ⟨w454046 q l ω, w268089 hq l ω⟩
theorem w455815 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : w369767 (v908891 (v004607 hq l₁) (v004607 hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have hc := w644385.1 (w750216 hq ⟨![l₁, l₂], by simp [hl]⟩)
  convert w523873 hc ((w927601 q).prodCongr (w927601 q)) using 1
  funext ω
  exact Prod.ext (Fin.ext (ZMod.val_cast_of_lt (w268089 hq l₁ ω)).symm)
    (Fin.ext (ZMod.val_cast_of_lt (w268089 hq l₂ ω)).symm)

def w253430 {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem w836453 {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : w131897 → Γ}
    {X : w131897 → Fin q} {Z : w131897 → Δ} (hu : w369767 (v908891 X Z)) (hi : Indep E (v908891 X Z)) :
    ∃ Y : w131897 → Fin M, w369767 (v908891 Y Z) ∧ Indep E (v908891 Y Z) ∧
      v780494 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have hX := w063112.w812984 hu
  have tail : v780494 (fun ω => M ≤ (X ω : ℕ)) ≤ (q - M : ℕ) / q := by
    classical
    refine (w856947 hX (Finset.univ.filter fun x : Fin q => M ≤ (x : ℕ))).trans_eq' (by simp)
      |>.trans ?_
    rw [Fintype.card_fin]
    gcongr
    refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn).trans
      (Nat.card_Ico M q).le
    simp_all
  have off : ∀ Y : w131897 → Fin M, (∀ ω, (X ω : ℕ) < M → (X ω : ℕ) = Y ω) →
      v780494 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := fun Y hY =>
    (w344807 fun ω w713276 => not_lt.1 fun lt => w713276 (hY ω lt)).trans tail
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · refine ⟨fun _ => 0, w523873 (w063112.w949131 hu) (Equiv.uniqueProd _ (Fin 1)).symm,
      hi.mono (w063112.w656511 E) fun ω ω' e => ?_, off _ fun ω lt => by simp; omega⟩
    simp only [v908891, Prod.mk.injEq] at e
    simp [v908891, e.2]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨I, hE, hXZ⟩ := w063112.w334028 hi.1 hi.2.1
  let k := I.sup Prod.snd + 1
  let U : w131897 → Fin M := fun ω => w927601 M (v724479 M k ω)
  have hU : w369767 U := w523873 (w523873
    (w750216 hM2 ⟨fun _ : Fin 1 => k, fun _ _ _ => Subsingleton.elim _ _⟩)
    (Equiv.funUnique (Fin 1) (ZMod M))) (w927601 M)
  have w116464 : DependsOn U ({v558972 M k} : Finset v642603) := fun ω ω' e => by
    simp only [U, v724479, e (v558972 M k) (by simp)]
  have w821279 : Disjoint I {v558972 M k} := Finset.disjoint_singleton_right.2 fun hn => by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) hn)
  let W := v908891 (v908891 X Z) U
  have hW : w369767 W := w250976.2 ⟨hu, hU, w188743 hXZ w116464 w821279⟩
  have w565702 : Indep E W :=
    ((w188743 w116464 (w063112.w291746 hE hXZ) w821279.symm).v084743 hi).2.mono
      (w063112.w656511 E) fun ω ω' e => by
        simp only [W, v908891, Prod.mk.injEq] at e ⊢
        tauto
  let K : (Fin q × Δ) × Fin M ≃ (Fin M × Δ) × Fin q :=
    { toFun := fun w => (((w253430 h (w.1.1, w.2)).1, w.1.2), (w253430 h (w.1.1, w.2)).2)
      invFun := fun w =>
        ((((w253430 h).symm (w.1.1, w.2)).1, w.1.2), ((w253430 h).symm (w.1.1, w.2)).2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  refine ⟨fun ω => (w253430 h (X ω, U ω)).1, w063112.w812984 (w523873 hW K),
    w565702.mono (w063112.w656511 E) fun ω ω' e => ?_,
    off _ fun ω lt => by simp [w253430, lt]⟩
  simp only [W, v908891, Prod.mk.injEq] at e
  simp only [v908891, e]

theorem w144128 {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q)
    {E : w131897 → Γ} (hi : Indep E (v908891 (w454046 q l₁) (w454046 q l₂))) :
    ∃ Y : w131897 → ℕ, (∀ ω, Y ω < q) ∧ w369767 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (v908891 (fun ω => Y ω / N) (w454046 q l₂)) ∧
      Indep E (v908891 Y (w454046 q l₂)) ∧
      v780494 (fun ω => w454046 q l₁ ω ≠ Y ω) ≤ N / q := by
  have w595136 := NeZero.pos N
  have hM : 0 < q / N * N := Nat.mul_pos (Nat.div_pos hN w595136) w595136
  have hi' : Indep E (v908891 (v004607 hq l₁) (v004607 hq l₂)) :=
    hi.mono (w063112.w656511 E) fun ω ω' e => by
      simp_all [v908891, v004607, w454046]
  obtain ⟨Y, hu, w676859, hpr⟩ := w836453 hM (Nat.div_mul_le_self q N) (w455815 hq hl) hi'
  let F := fun ω => finProdFinEquiv.symm (Y ω)
  have hT : w369767 (v908891 (fun ω => (F ω).2) (v908891 (fun ω => (F ω).1) (v004607 hq l₂))) :=
    w523873 hu
      (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  obtain ⟨hm, -, hind⟩ := w250976.1 hT
  have key : ∀ ω, ((Y ω : ℕ) : ZMod N) = (w927601 N).symm (F ω).2 := fun ω => by
    simp [w927601, F, finProdFinEquiv, ZMod.natCast_mod]
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), ?_, ?_, ?_, ?_⟩
  · simpa only [key] using w523873 hm (w927601 N).symm
  · refine hind.mono (fun ω ω' e => by simp only [key, e]) fun ω ω' e => ?_
    simp_all [v908891, v004607, w454046, F, finProdFinEquiv, Fin.ext_iff]
  · refine w676859.mono (w063112.w656511 E) fun ω ω' e => ?_
    simp_all [v908891, v004607, w454046]
  · refine hpr.trans ?_
    have h₁ := Nat.div_add_mod q N
    have h₂ := Nat.mod_lt q w595136
    rw [mul_comm] at h₁
    gcongr
    omega

end w357961.w534253.w357961.w075803.w110713
