module
public import P.M19487
public import P.M79874
public import P.M01645

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w837589

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

section Equivs

variable {R : Type*} [AddCommGroup R] {σ : Type*} [DecidableEq σ]

def w100443 (s : Finset σ) : (σ → R) × (σ → R) ≃ (σ ⊕ σ → R) where
  toFun q := Sum.elim (fun α => q.1 α + if α ∈ s then q.2 α else 0) q.2
  invFun f := (fun α => f (Sum.inl α) - if α ∈ s then f (Sum.inr α) else 0, fun α => f (Sum.inr α))
  left_inv q := by
    ext α <;> simp
  right_inv f := by
    ext (α | α) <;> simp

end Equivs

def w839386 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun x := w786356 s x
  invFun x := w786356 (-s) x
  left_inv x := by
    simp only [w786356, Matrix.mulVec_mulVec, w700195, neg_add_cancel, w582252, Matrix.one_mulVec]
  right_inv x := by
    simp only [w786356, Matrix.mulVec_mulVec, w700195, add_neg_cancel, w582252, Matrix.one_mulVec]

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

section w329431

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w470670 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w883580.w849085 n (A α))
    (hB : ∀ α, w883580.w849085 n (B α)) (hle : ∀ α j, ∀ μ ∈ v383305 p, A α j μ ≤ B α j μ)
    {X Y : w131897 → σ → ZMod (p ^ n)} (hXY : w369767 fun ω => (X ω, Y ω)) :
    w883580.Cone.v896483 S n A X ⊞₂ w883580.Cone.v896483 S n B Y =
      w883580.Cone.v896483 S n A (fun ω => X ω + Y ω) ⊞₂ w883580.Cone.v896483 S n B Y := by
  have hC : ∀ α, w883580.w849085 n (Sum.elim A B α) := fun α => by
    cases α with
    | inl α => exact hA α
    | inr α => exact hB α
  have hU : ∀ s : Finset σ, w369767 fun ω => w100443 s (X ω, Y ω) := fun s =>
    hXY.comp (w546029 (w100443 s))
  have key : ∀ s : Finset σ,
      w883580.Cone.v896483 S n (Sum.elim A B) (fun ω => w100443 s (X ω, Y ω)) =
        w883580.Cone.v896483 S n (Sum.elim A B) (fun ω => w100443 ∅ (X ω, Y ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s w994966 ih =>
      rw [← ih]
      have w800729 := w883580.Cone.w682671 S hC (α := Sum.inl a) (γ := Sum.inr a) Sum.inl_ne_inr 0
        (fun j μ hμ => by simpa using hle a j μ hμ) 1 1 (hU s)
      rw [← w800729]
      congr 1
      funext ω
      ext (b | b)
      · by_cases hb : b = a
        · subst hb
          simp [w100443, w994966]
        · simp [w100443, Function.update_apply, hb]
      · simp [w100443, Function.update_apply]
  have e0 := w883580.Cone.w333059 S hC (hU ∅)
  have e1 := w883580.Cone.w333059 S hC (hU Finset.univ)
  have w085608 : (fun ω α => w100443 (∅ : Finset σ) (X ω, Y ω) (Sum.inl α)) = X := by
    funext ω α
    simp [w100443]
  have f1 : (fun ω α => w100443 (Finset.univ : Finset σ) (X ω, Y ω) (Sum.inl α)) =
      fun ω => X ω + Y ω := by
    funext ω α
    simp [w100443]
  rw [w085608] at e0
  rw [f1] at e1
  rw [key] at e1
  exact e0.symm.trans e1

end w329431

theorem w708657 {t m : w228079 r} (ht : w192414 n t) (hm : w192414 n m)
    (hle : ∀ i j, ∀ μ ∈ v383305 p, t i j μ ≤ m i j μ) {Z₁ : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w890806 : w369767 fun ω => (Z ω, Z₁ ω)) (u : v617641) :
    w497057 S n t Z u ⊞₂ w497057 S n m Z₁ u = w497057 S n t (fun ω => Z ω + Z₁ ω) u ⊞₂ w497057 S n m Z₁ u := by
  cases u with
  | none =>
    simp only [w497057, w541456]
    exact w470670 S (A := t ∘ Fin.rev) (B := m ∘ Fin.rev) (fun i => ht (Fin.rev i))
      (fun i => hm (Fin.rev i)) (fun i j μ hμ => hle (Fin.rev i) j μ hμ) w890806
  | some v =>
    have hT : w369767 fun ω => (w786356 (v : ZMod (p ^ n)) (Z ω), w786356 (v : ZMod (p ^ n)) (Z₁ ω)) :=
      w890806.comp (w546029 ((w839386 r (v : ZMod (p ^ n))).prodCongr (w839386 r (v : ZMod (p ^ n)))))
    have w081924 : (fun ω => w786356 (v : ZMod (p ^ n)) (Z ω + Z₁ ω)) =
        fun ω => w786356 (v : ZMod (p ^ n)) (Z ω) + w786356 (v : ZMod (p ^ n)) (Z₁ ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    simp only [w497057, w085783]
    rw [w081924]
    exact w470670 S ht hm hle hT

end w920300.w651662.w837589
