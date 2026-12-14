import P.M87735
import P.M25865

namespace w595962.v587365

open w242173.K Matrix w807688 w823596.w686899 IntermediateField

variable {α : Type} [Primcodable α] {g k m r s c q : α → ℕ}

theorem w681831 {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x)
    (hc : Computable c) : ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • t :=
  (w275881 hg hr hr hx hx hc (const 1)).of_eq fun a =>
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - lift (g a) (r a) (x a), by rwa [one_smul, add_sub_cancel]⟩⟩

variable [Primcodable w340002] [w064767] {β δ : α → w340002} {C : α → List ℕ} {W V F : α → List (List w340002)} {ν O : α → List w340002}
  (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] w655541 w500549

theorem w748270 (hν : Computable ν) (hr : Computable r) (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∀ x y : w529675 (Fin (g a)) (r a), (∃ t, w561525.up x = c a • t) → (∃ t, w561525.up y = c a • t) →
      w500549 (δ a) (v377247 (v813612 (g a) (r a)) (ν a) x)
        (v377247 (v813612 (g a) (r a)) (ν a) '' {b' | ∃ t, w561525.up b' = w561525.up y + q a • t}) := by
  classical
  have n := w103860 hg hr
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := v206528 .fst
  have p := w275881 (hg.comp π) (hr.comp π) (hr.comp π) .snd (snd .fst) (const 1) (hq.comp π)
  have L := w727730 (w174352 (n.comp .fst) p) (v456483 (hν.comp π) .snd (const 0))
  have d := w536098 w626293 (v908891 (hδ.comp π) (v908891 (v456483 (hν.comp π) .snd (const 0)) (L.comp .fst)))
  refine (w208093 (w208093 (w377136 (w681831 (hg.comp π) (hr.comp π) .snd (hc.comp π)) (w377136
    (w681831 (hg.comp π) (hr.comp π) (snd .fst) (hc.comp π)) d)) (n.comp .fst)) n).of_eq fun a => ?_
  simp only [← w303307 (v813612 _ _), ← w133583 (v813612 _ _), ← w147086, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem w980982 (hW : Computable W) (hk : Computable k) (hm : Computable m) (hβ : Computable β)
    (hC : Computable C) (hV : Computable V) : ComputablePred fun a =>
      (w159529 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).w367364 ℚ⟮β a⟯ (δ a) := by
  have N := mul (const 16) hk
  have T := mul N (w486935 hg hk)
  refine (w912576 (w208093 (w377136 (w644993 (hg.comp .fst) (T.comp .fst) .snd)
    (w748270 (hg.comp .fst) (hδ.comp .fst) (v456483 (hW.comp .fst) .snd (const [])) (N.comp .fst)
      ((v964276 N (const 9)).comp .fst) ((v964276 N (const 3)).comp .fst))) (w103860 hg T))
        (w187621 hg hδ hk hm (v964276 (mul (const 16) (w486935 hg hk)) (const 3)) T hβ hC
          hV)).of_eq fun a => ?_
  simp only [← w303307 (v813612 _ _), ← w147086]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.w442916, h.fixed⟩⟩

end v587365

open v587365 w807688 w823596.w686899 IntermediateField

theorem w621248 (h : ∀ [Primcodable w340002], w196296 → w495676) : w258035 := by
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
      (v338238 x.1.2.1 x.2).w085875 ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    w104554 (v206528 (snd .fst)) (w307261 (const 2) (snd (v206528 (v206528 .fst)))) (v206528 (v206528 .snd)) (snd (v206528 .snd))
      (v206528 (v206528 (v206528 .fst))) (v206528 (v206528 x)) (v206528 (snd x)) (snd (snd (v206528 x)))
  have u : ComputablePred fun x : (((w340002 × w340002) × ℕ) × ℕ × ℕ) × v107705 =>
      (v338238 x.1.2.1 x.2).w367364 ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    w980982 (v206528 (snd .fst)) (w307261 (const 3) (snd (v206528 (v206528 .fst)))) (v206528 (snd (v206528 x)))
      (v206528 (v206528 .snd)) (snd (v206528 .snd)) (v206528 (v206528 (v206528 .fst))) (v206528 (v206528 x)) (v206528 (snd x))
  refine ⟨_, w727730 (w174352 L (w912576 (w912576 (w754871 (const 9) (v206528 (v206528 .snd))) (w912576 v (w912576 w u)))
    (w432057 (v563674 (v206528 (snd (snd x)))) (snd (v206528 .snd)))))
    (v908891 (v206528 (snd (snd x))) (w994840 (w691891 (v206528 (snd .fst))
      (v206528 (v206528 .snd))) (snd (v206528 .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c d v w u o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨d, v, w, u⟩, l⟩, rfl⟩
    exact ⟨_, _, _, d, v, w, u, w634773 l v⟩
  · obtain ⟨y, p, rfl⟩ := v281767 v fun z q => (s H z).2 (o.2 z q)
    have l := (w823596.w454763.w922530.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
      ⟨d, v, w, u⟩, l⟩, w634773 l v⟩

end w595962
