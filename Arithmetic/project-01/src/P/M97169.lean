import P.M25460

namespace w595962

open v587365 w807688 w823596.w686899 IntermediateField

variable [Primcodable w340002]

attribute [local irreducible] w838412.w403563 in
theorem w870327 [w064767] : ComputablePred fun x : ((w340002 × ℕ × ℕ) × ℕ) × v107705 × v107705 =>
    (v338238 x.1.2 x.2.1).w403563 (v338238 x.1.2 ((x.2.1.1.1, x.2.2.1.2), x.2.2.2)) ℚ⟮x.1.1.1⟯ x.1.1.2.1 x.1.1.2.2 :=
  have x : Computable fun x : ((w340002 × ℕ × ℕ) × ℕ) × v107705 × v107705 => x.2.1 := v206528 .snd
  have y : Computable fun x : ((w340002 × ℕ × ℕ) × ℕ) × v107705 × v107705 => x.2.2 := snd .snd
  (w928209 (C := fun x => x.2.1.2.1.1) (C' := fun x => x.2.2.2.1.1) (W := fun x => x.2.1.2.1.2.1)
    (W' := fun x => x.2.2.2.1.2.1) (F := fun x => x.2.1.2.2.2.2) (F' := fun x => x.2.2.2.2.2.2)
    (ν := fun x => x.2.1.2.1.2.2) (ν' := fun x => x.2.2.2.1.2.2) (snd .fst) (v206528 (v206528 x)) (snd (v206528 x)) (snd (v206528 y))
    (v206528 (snd (v206528 .fst))) (snd (snd (v206528 .fst))) (v206528 (v206528 .fst)) (v206528 (snd (snd x))) (v206528 (snd (snd y)))
    (v206528 (snd (snd (snd x)))) (v206528 (snd (snd (snd y))))).of_eq fun _ => Iff.rfl

structure v413125 (α δ ζ : w340002) (n g k q R : ℕ) (x : v107705) : Prop where
  exponent : x.1.1 = k
  length : x.2.2.2.1.length = x.1.2
  valid : (v338238 g x).v225906 ℚ⟮α⟯ n
  two : (v338238 g x).w085875 ℚ⟮α⟯ (2 * δ)
  three : (v338238 g x).w367364 ℚ⟮α⟯ (3 * δ)
  w253013 : (v338238 g x).w514595 ζ q R

theorem w262025 (c : w196296) (D : w495676) :
    ∃ L : (((w340002 × w340002) × ℕ) × ℕ × ℕ) × ℕ × w340002 × ℕ × ℕ → List v107705, Computable L ∧ ∀ α δ n g H k ζ q R,
      (∀ x ∈ L ((((α, δ), n), g, H), k, ζ, q, R), v413125 α δ ζ n g k q R x) ∧
      ∀ m (c : w838412 g k m), c.v225906 ℚ⟮α⟯ n → c.w085875 ℚ⟮α⟯ (2 * δ) → c.w367364 ℚ⟮α⟯ (3 * δ) → c.w514595 ζ q R →
        c.v721114 H → ∃ y, ((k, m), y) ∈ L ((((α, δ), n), g, H), k, ζ, q, R) ∧ v338238 g ((k, m), y) = c := by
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
    w288351 D (v206528 (snd .fst)) (v206528 (v206528 .snd)) (snd (v206528 .snd)) (snd (v206528 .fst)) (v206528 (v206528 x))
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
  have L' := w174352 L (w912576 (w912576 v (w912576 w u)) (w432057 (v563674 (v206528 (snd (snd x)))) (snd (v206528 .snd))))
  have y : Computable fun x : ((((w340002 × w340002) × ℕ) × ℕ × ℕ) × ℕ × w340002 × ℕ × ℕ) × v107705 => x.1.2.2 := snd (snd .fst)
  have f : ComputablePred fun x : ((((w340002 × w340002) × ℕ) × ℕ × ℕ) × ℕ × w340002 × ℕ × ℕ) × v107705 => x.2.1.1 ≠ 0 ∧
      (v338238 x.1.1.2.1 x.2).w514595 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 :=
    w460912 (v206528 (snd (v206528 .fst))) (v206528 (v206528 .snd)) (v206528 (snd y)) (snd (snd y)) (v206528 y)
      (v206528 (v206528 (snd .snd))) (v206528 (snd (v206528 (snd .snd))))
  refine ⟨_, w174352 (L'.comp .fst) (w912576 f (w432057 (v206528 (v206528 .snd)) (v206528 (snd .fst)))),
    fun α δ n g H k ζ q R => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun y ⟨⟨_, ⟨v, w, u⟩, l⟩, f, e⟩ => ⟨e, l, v, w, u, f.2⟩, fun m c v w u f o => ?_⟩
  obtain ⟨y, p, rfl⟩ := v281767 v fun z q => (s H z).2 (o.2 z q)
  have l := (w823596.w454763.w922530.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
    (List.mem_product.1 p).2).2).2).1).1
  have := o.1
  exact ⟨_, ⟨⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
    ⟨v, w, u⟩, l⟩, ⟨v.ne_zero, f⟩, trivial⟩, rfl⟩

theorem v991206 (c : w196296) :
    ∃ Z : ℕ → w340002, Computable Z ∧ ∀ N, N ≠ 0 → IsPrimitiveRoot (Z N) N := by
  have : w064767 := ⟨c.1, c.2⟩
  obtain ⟨Z, w512847, z⟩ := w196189 (r := fun (N : ℕ) (ζ : w340002) => ζ ^ N = 1 ∧ ∀ l ∈ List.range N, 0 < l → ¬ ζ ^ l = 1)
    (w912576 (w432057 (w446065 .snd .fst) (const 1)) (w409585 (r := fun (x : ℕ × w340002) l => 0 < l → ¬ x.2 ^ l = 1)
      (w377136 (w919419 (const 0) .snd) (w432057 (w446065 (snd .fst) .snd) (const 1)).not) (v377363 .fst))) fun N => by
    rcases eq_or_ne N 0 with rfl | o
    · exact ⟨1, pow_zero _, by simp⟩
    have := NeZero.mk o
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot w340002 N
    exact ⟨ζ, h.pow_eq_one, fun l m p => h.pow_ne_one_of_pos_of_lt p.ne' (List.mem_range.1 m)⟩
  exact ⟨Z, w512847, fun N o => .mk_of_lt _ o.bot_lt (z N).1 fun l p m => (z N).2 l (List.mem_range.2 m) p⟩

end w595962
