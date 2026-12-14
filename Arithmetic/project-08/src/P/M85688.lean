module

public import P.M88508
import P.M70154
import P.M83006

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

@[reducible] def Val.w692204 (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (w733006 (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem w104455 {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (v188849 T → ι → F) → w654877} (hV : V.v364617 D 0 r)
    (h1 : card V.w229600 * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @w379299 V _ _ _ s α Φ) :
    @w379299 (Val.w692204 r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have w030617 : (Val.w692204 r b D).w163708 V ((Val.w692204 (r + 1) b D).φ (0 : Fin (r + 1))) (w791094 b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => w886373 h2 ((hV t).2.2 v)⟩
  exact w379299.w094047 w030617 h1 (Fintype.card_fin _) h

private lemma w456723 {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @w107230 (Val.w692204 (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      w646382 1 (fun x => (sg x : w654877)) ∧
      (∀ k, w646382 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => v777704 (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, w733006 (nb x) ≤ 2 ^ b) ∧ ∀ x, @w107230.ev (Val.w692204 (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((w733006 (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.v509967
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : w733006 (w687516 (b + 1) D) = D := w042790 (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => w687516 (b + 1) D, ?_,
      fun k => w722664 (ι := R ⊕ Unit) (w843220.v910903 (.inr ())) (w843220.const 0) (w843220.const 0)
        fun o _ _ => o = w687516 (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine w987486 (w516496.val (w843220.v910903 (.inl 0)) (w843220.v910903 (.inl 1)) (w843220.v910903 (.inl 2))
        fun p q o => (s ![p, q, o] : w654877)) fun x => ?_
      exact congrArg (fun v => (s v : w654877)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [w107230.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then v758983 (b + 1) (num x) k else w687516 (b + 1) D k,
      w516496.val (w843220.v910903 _) (w843220.v910903 _) (w843220.v910903 _) fun g p q => (sg g p q : w654877),
      fun k => w722664 (ι := R ⊕ Unit) (w843220.v910903 (.inr ())) (w843220.v910903 (.inl (.inl 0)))
        (w082951 (a := fun x => num fun t => x (.inl t)) (fun i => (w843220.v910903 _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else w687516 (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(w885416 b.le_succ _).trans_le (w513146 _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [w107230.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => v758983 (b + 1) (num x) k) = v758983 (b + 1) (num x) from rfl, w885416 b.le_succ]; rfl
      · rw [show (fun k => w687516 (b + 1) D k) = w687516 (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem w099962 {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (v188849 T → ι → F) → w654877} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @w379299 (Val.w692204 r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (v188849 T → ι → F) → ℤ, @w379299 Val.v509967 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : w654877)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * w403448 H r (w555256 (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.v509967
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 w915672 w905775 using w456723 (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, w456038, w475049⟩ := w830823.w897400 (r := r) (V := Val.w692204 (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, w915672⟩ w905775 h
  refine ⟨Ψ, w456038.mono ?_ le_rfl fun _ _ => rfl, w475049⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end w357961.v810778
