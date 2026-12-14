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
    @w379299 (Val.w692204 r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ :=
  w379299.w094047 (W := Val.w692204 r b D) (V := V) (K := Fin (b + 2))
    (dec := @Val.φ (Val.w692204 (r + 1) b D) (0 : Fin (r + 1))) (enc := w791094 b D)
    ⟨fun t => ⟨⟨V.var t, (hV t).2.1⟩, Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => w886373 h2 ((hV t).2.2 v)⟩ h1 (by simp) h

private lemma w456723 {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @w107230 (Val.w692204 (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      w646382 1 (fun x => (sg x : w654877)) ∧
      (∀ k, w646382 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => v777704 (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, w733006 (nb x) ≤ 2 ^ b) ∧ ∀ x, @w107230.ev (Val.w692204 (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((w733006 (nb x) : ℤ) - D)) (sg x : ℤ) := by
  have w573381 : w733006 (w687516 (b + 1) D) = D := w042790 (by have := Nat.one_le_two_pow (n := b); rw [pow_succ]; omega)
  have hc : ∀ c : SignType, (c : w654877) = AddMonoidAlgebra.single 0 (c : ℤ) := by
    intro c; cases c <;> simp [AddMonoidAlgebra.one_def]
  rcases f with s | ⟨t, gt, lits⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => w687516 (b + 1) D, ?_, fun k => ?_,
      fun _ => (le_of_eq w573381).trans h4, fun x => ?_⟩
    · exact w987486 (V₀ := Val.v509967) (w516496.val (V₀ := Val.v509967) (ι := Fin 3 ⊕ Fin (b + 2)) (w843220.v910903 (.inl 0))
        (w843220.v910903 (.inl 1)) (w843220.v910903 (.inl 2)) fun a b c => ((s ![a, b, c] : SignType) : w654877)) fun x =>
          congrArg (fun v => ((s v : SignType) : w654877)) (funext fun i => by fin_cases i <;> rfl)
    · exact w722664 (V₀ := Val.v509967) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (w843220.v910903 (.inr ()))
        (w843220.v910903 (.inr ())) (w843220.v910903 (.inr ())) fun a _ _ => a = w687516 (b + 1) D k
    · show ((s _ : SignType) : w654877) = _
      rw [w573381, sub_self, Finsupp.single_zero, hc]
  · let w468175 : F → F → F → SignType := fun a c d =>
      if gt a = 1 then (if lits 0 c = 0 then 0 else if lits 1 d = 0 then 1 else -1) else 1
    let bits : (Fin 3 ⊕ Fin (b + 2) → F) → Fin b → F := fun y i => lits i.succ.succ (y (.inr i.succ.succ))
    refine ⟨t, fun y => w468175 (y (.inl 0)) (y (.inr 0)) (y (.inr 1)),
      fun y k => if gt (y (.inl 0)) = 1 then v758983 (b + 1) (bits y) k else w687516 (b + 1) D k, ?_, fun k => ?_,
      fun y => ?_, fun y => ?_⟩
    · exact w516496.val (V₀ := Val.v509967) (ι := Fin 3 ⊕ Fin (b + 2)) (w843220.v910903 (.inl 0)) (w843220.v910903 (.inr 0))
        (w843220.v910903 (.inr 1)) fun a c d => ((w468175 a c d : SignType) : w654877)
    · exact w722664 (V₀ := Val.v509967) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (w843220.v910903 (.inr ()))
        (w843220.v910903 (.inl (.inl 0)))
        (@w082951 Val.v509967 _ _ _ _ (fun x i => bits (fun t => x (.inl t)) i)
          (fun i => (w843220.v910903 (Sum.inl (Sum.inr i.succ.succ))).map (lits i.succ.succ)) k)
        fun a g c => a = if gt g = 1 then c else w687516 (b + 1) D k
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@w885416 Val.v509967 _ _ (by omega)]
        exact (w513146 _).le
      · simp only [hg, ite_false]
        exact (le_of_eq w573381).trans h4
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@w885416 Val.v509967 _ _ (by omega)]
        simp only [w107230.ev, Sum.elim_inr, hg, ite_true, mono, w468175]
        rfl
      · simp only [hg, ite_false]
        rw [w573381, sub_self, Finsupp.single_zero]
        simp only [w107230.ev, Sum.elim_inr, hg, ite_false, w468175]
        simp [AddMonoidAlgebra.one_def]

theorem w099962 {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (v188849 T → ι → F) → w654877} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @w379299 (Val.w692204 r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (v188849 T → ι → F) → ℤ, @w379299 Val.v509967 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : w654877)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * w403448 H r (w555256 (Finsupp.single 0 (H 0)) * Φ i x) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  choose j sg nb hsg hnb hle w000881 using fun f => w456723 (r := r) h4 f
  let K : w830823.w331486 (@w107230 (Val.w692204 (r + 1) b D)) (@w574571 (Val.w692204 (r + 1) b D)) (r + 1) (b + 1) (2 ^ b) :=
    ⟨j, sg, nb, hsg, hnb, hle⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := h2 0; simp at this; omega
    · exact hw
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    have : 2 ^ T * (s * 2 ^ b) = s * 2 ^ (b + T) := by rw [pow_add]; ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b + T)]
  obtain ⟨Ψ, hΨ, e⟩ := w830823.w897400 (V := Val.w692204 (r + 1) b D) (w := w) h1 h0 hw hm h4 K w000881 h
  refine ⟨Ψ, w379299.mono (V := Val.v509967) hΨ ?_ le_rfl fun _ _ => rfl, e⟩
  have e1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by nlinarith
  have e2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    have : T + r + 5 ≤ 3 * (T + (r + 1) + 1) := by omega
    calc (r + 1) * (T + r + 5) * (w + 1) ≤ (r + 1) * (3 * (T + (r + 1) + 1)) * (w + (r + 1) + 1) := by gcongr; omega
      _ = _ := by ring
  omega

end
end w357961.v810778
