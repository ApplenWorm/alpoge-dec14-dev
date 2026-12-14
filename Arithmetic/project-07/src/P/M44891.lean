module

public import P.M42219
public import P.M88508
import P.M55494

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

lemma w629388 {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : w843220 f) (hg : ∀ i, w843220 (g · i)) :
    w843220 fun x => f (g x) :=
  let ⟨i, φ, e⟩ := hf
  let ⟨j, ψ, e'⟩ := hg i
  ⟨j, φ ∘ ψ, fun x => (e _).trans (congrArg φ (e' x))⟩

lemma w379299.w933183 [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (v188849 T → ι → F) → w654877} (H : @w379299 Val.v509967 _ _ _ s α Φ) :
    w379299 s α Φ := w379299.lift' (V := Val.v509967) (fun t => Empty.elim t) H

lemma w188815 (T : ℕ) (A : Type) [Fintype A] : card (v188849 T → A → F) = 2 ^ (card A * 2 ^ T) := by
  simp [pow_mul]

lemma w749330 {D T m : ℕ} {A : Type} [Fintype A] {f : (v188849 T → A → F) → w654877}
    (hf : ∀ u, w225675 D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, w225675 D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  rw [add_comm, add_mul]
  exact w243307 (w188815 T A).le hf

def w589306 (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma w056546 {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (v777704 (a = b) : w654877) = v777704 ((w589306 X S S' a).1 = (w589306 X S S' b).1) *
      v777704 ((w589306 X S S' a).2 = (w589306 X S S' b).2) := by
  rw [w123454, ← Prod.ext_iff, (w589306 X S S').apply_eq_iff_eq]

lemma w876015 [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    w152878 (card S) 0 fun x : v188849 T → κ → F => v777704 ((fun g s => x g (l s)) = fun g s => x g (r s)) :=
  (w379299.v807956 (w624417 fun s : S => w722664 (.v910903 (l s)) (.v910903 (r s)) (.v910903 (r s)) fun a b _ => a = b)).mono
    (by simp) le_rfl fun _ x => by simp only [w781523, funext_iff]

namespace w379601
variable {w196953 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → w654877}

lemma v758983 (H : w379601 w196953 h i k c Φ Φ') (T' : Type) [Fintype T'] :
    w379601 w196953 h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * v777704 (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * v777704 (a.2 = b.2) :=
  ((v586620 (m := 0) (A := Unit) H (fun _ (a b : T') _ => v777704 (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (w849728.v777704 _).f670928) fun _ _ _ => by simpa using w345654 _).v826170 (.prodComm T T')).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma v484508 (H : w379601 w196953 h i k c Φ Φ') (r : Z' → Z) {M : Z' → w654877} (hM : ∀ z, w849728 (M z)) :
    w379601 w196953 h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z :=
  ((v586620 (m := 0) (A := Unit) H (fun z (_ _ : Unit) _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).f670928) fun z _ _ => by simpa using (hM z).w847700).v826170 (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end w379601

end
end w357961.v810778
