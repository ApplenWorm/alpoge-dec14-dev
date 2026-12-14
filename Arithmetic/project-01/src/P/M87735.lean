import P.M73222
import P.M47524

namespace w595962.v587365

open w242173.K Matrix w807688 w823596.w686899 IntermediateField

variable {α : Type} [Primcodable α] [Primcodable w340002] [w064767] {g k m r s : α → ℕ} {β δ : α → w340002}
  {C : α → List ℕ} {W V F : α → List (List w340002)} {ν O : α → List w340002} (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] w655541 w500549

theorem w959488 (hν : Computable ν) : ComputablePred fun a => ∀ x y : w529675 (Fin (g a)) 8,
    w500549 (δ a) (v377247 (v813612 (g a) 8) (ν a) x)
      (v377247 (v813612 (g a) 8) (ν a) '' {b' | ∃ t, w561525.up b' = w561525.up y + 2 • t}) := by
  classical
  have c := w103860 hg (const 8)
  have p := w275881 (hg.comp (v206528 (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := w727730 (w174352 (c.comp .fst) p) (v456483 (hν.comp (v206528 .fst)) .snd (const 0))
  have q := w536098 w626293
    (v908891 (hδ.comp (v206528 .fst)) (v908891 (v456483 (hν.comp (v206528 .fst)) .snd (const 0)) (L.comp .fst)))
  refine (w208093 (w208093 q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← w303307 (v813612 _ _), ← w133583 (v813612 _ _), ← w147086, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem w187621 (hk : Computable k) (hm : Computable m) (hr : Computable r) (hs : Computable s)
    (hβ : Computable β) (hC : Computable C) (hV : Computable V) :
    ComputablePred fun a => ∀ l z, (v813612 (g a) (k a) z : ℕ) ∈ C a →
      ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), w561525.up l = r a • (w561525.up z + k a • t) →
        ∀ i j : Fin (m a), w655541 ℚ⟮β a⟯ (δ a)
          (v377247 (v813612 (g a) (s a)) ((V a).getD i []) l / v377247 (v813612 (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := v206528 .fst
  have e : Computable fun x : ((α × ℕ) × ℕ) × ℕ =>
      ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0 :=
    w690624 (v456483 (v456483 (hV.comp (v206528 (v206528 .fst))) (snd .fst) (const [])) (snd (v206528 .fst)) (const 0))
      (v456483 (v456483 (hV.comp (v206528 (v206528 .fst))) .snd (const [])) (snd (v206528 .fst)) (const 0))
  have u := w536098 (w699719 ⟨w064767.add, w064767.mul⟩)
    (v908891 (hβ.comp (v206528 (v206528 .fst))) (v908891 (hδ.comp (v206528 (v206528 .fst))) e))
  have q := w208093 (w208093 u (v377363 (hm.comp π))) (v377363 (hm.comp .fst))
  refine (w208093 (w208093 (w377136 (w132371 .snd (hC.comp π)) (w377136
    (w275881 (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (w536098 q .fst))) ((w103860 hg hk).comp .fst)) (w103860 hg hs)).of_eq fun a => ?_
  simp only [← w303307 (v813612 _ _), ← w303307 (Equiv.refl (Fin (m a))), ← w147086,
    v377247, Equiv.refl_apply, forall_exists_index]

theorem w104554 (hk : Computable k) (hm : Computable m) (hβ : Computable β) (hC : Computable C)
    (hV : Computable V) (hν : Computable ν) : ComputablePred fun a =>
      (w159529 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).w085875 ℚ⟮β a⟯ (δ a) :=
  (w912576 (w959488 hg hδ hν) (w187621 hg hδ hk hm
    (mul (const 4) (w486935 hg hk)) (mul (mul (const 16) hk) (w486935 hg hk)) hβ hC hV)).of_eq
      fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.w442916, h.fixed⟩⟩

end v587365

open v587365 w807688 w823596.w686899 IntermediateField

theorem w664449 (h : ∀ [Primcodable w340002], w196296 → w495676) : w313329 := by
  intro _ c
  classical
  have : w064767 := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := w823596.w046291.w402655
  have π : Computable fun x : (((w340002 × w340002) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := v206528 (snd .fst)
  have T := pow (mul (mul (const 16) (v206528 .snd)) (w486935 π (v206528 .snd))) π
  have H := v377363 (add (snd (Computable.snd (α := (w340002 × w340002) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := w474244 (w758048 H (w758048 H H)) (w032762 π
    (v206528 .snd) (v206528 (snd .snd)) (snd (snd .snd)) (mul T T) (w691891 π (v206528 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((w340002 × w340002) × ℕ) × ℕ × ℕ) × v107705 => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((w340002 × w340002) × ℕ) × ℕ × ℕ) × v107705 =>
      (v338238 x.1.2.1 x.2).v225906 ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    w288351 (h c) (v206528 (snd .fst)) (v206528 (v206528 .snd)) (snd (v206528 .snd)) (snd (v206528 .fst)) (v206528 (v206528 x))
      (v206528 (snd (v206528 x))) (v206528 (snd x)) (snd (snd (snd x))) (snd (snd (v206528 x))) (v206528 (snd (snd x)))
        (v206528 (v206528 (v206528 .fst)))
  have w : ComputablePred fun x : (((w340002 × w340002) × ℕ) × ℕ × ℕ) × v107705 =>
      (v338238 x.1.2.1 x.2).w085875 ℚ⟮x.1.1.1.1⟯ x.1.1.1.2 :=
    w104554 (v206528 (snd .fst)) (snd (v206528 (v206528 .fst))) (v206528 (v206528 .snd)) (snd (v206528 .snd))
      (v206528 (v206528 (v206528 .fst))) (v206528 (v206528 x)) (v206528 (snd x)) (snd (snd (v206528 x)))
  refine ⟨_, w727730 (w174352 L (w912576 (w912576 v w) (w432057 (v563674 (v206528 (snd (snd x)))) (snd (v206528 .snd)))))
    (v908891 (v206528 (snd (snd x))) (w994840 (w691891 (v206528 (snd .fst))
      (v206528 (v206528 .snd))) (snd (v206528 .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v w o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨v, w⟩, l⟩, rfl⟩
    exact ⟨_, _, _, v, w, w634773 l v⟩
  · obtain ⟨y, p, rfl⟩ := v281767 v fun z q => (s H z).2 (o.2 z q)
    have l := (w823596.w454763.w922530.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, ⟨v, w⟩, l⟩,
      w634773 l v⟩

end w595962
