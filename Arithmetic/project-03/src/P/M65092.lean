module
public import P.M75280

@[expose] public section

namespace w439130.v447140.v804606

open Encodable

private lemma w904154 (z : ℤ) :
    encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

private lemma w872373 : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (w904154 z).symm)

private lemma w337635 :
    Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← w904154, Equiv.apply_symm_apply])

private def w735347 (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private def w278893 (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private lemma w847268 : Primrec w735347 := by
  refine (Primrec.sumCasesOn w872373
    (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n => change (n, 0) = (n, (-(n : ℤ)).toNat); simp
  | negSucc n => rfl

private lemma w236979 : Primrec w278893 := by
  have hle : PrimrecPred fun p : ℕ × ℕ => p.2 ≤ p.1 :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  refine (Primrec.ite hle
    (w337635.comp
      (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)))
    (w337635.comp
      (Primrec.sumInr.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [w278893]
  split_ifs with h
  · change ((a - b : ℕ) : ℤ) = _
    push_cast [h]
    ring
  · change Int.negSucc (b - a - 1) = _
    rw [Int.negSucc_eq]
    push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]
    ring

private lemma w220438 : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 := w847268.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := w847268.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (w236979.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
    (Primrec.nat_add.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [w278893, w735347]
  push_cast
  linear_combination hz + hw

private lemma w117494 : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 := w847268.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := w847268.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (w236979.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.snd.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.fst.comp h2))))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [w278893, w735347]
  push_cast
  linear_combination ((w.toNat : ℤ) - ((-w).toNat : ℤ)) * hz + z * hw

private lemma w992667 : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (w220438.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private def w701886 (c w : List ℤ) : ℤ :=
  ((List.range c.length).map fun j => c.getD j 0 * w.getD (c.length - 1 - j) 0).sum

private def w387415 (c w : List ℤ) : List ℤ := w.tail ++ [w701886 c w]

private def w264951 (c u0 : List ℤ) : List ℤ :=
  (List.range c.length).map fun i => u0.getD i 0

private def w716598 (c u0 : List ℤ) (k : ℕ) : ℤ :=
  ((w387415 c)^[k] (w264951 c u0)).getD 0 0

private lemma w314535 (c : List ℤ) (s : Fin c.length → ℤ) :
    w701886 c (List.ofFn s) = ∑ i : Fin c.length, c.get i * s (Fin.rev i) := by
  rw [← List.sum_ofFn, w701886]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.rev, h1,
    show c.length - 1 - j < c.length by omega, show c.length - (j + 1) = c.length - 1 - j by omega]

private lemma w048348 (c : List ℤ) (hN : 0 < c.length) (s : Fin c.length → ℤ) :
    List.ofFn (w240287 c.length (fun i => c.get i) s) = w387415 c (List.ofFn s) := by
  simp only [w387415]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, w240287]
  split_ifs with h <;> dsimp only at h
  · rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [w314535]

private lemma w423284 (c : List ℤ) (hN : 0 < c.length) (k : ℕ)
    (s : Fin c.length → ℤ) :
    (w387415 c)^[k] (List.ofFn s) =
      List.ofFn ((w240287 c.length (fun i => c.get i))^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      w048348 c hN]

private lemma w679693 (k : ℕ) :
    (w387415 [])^[k] [] = [] ∨ (w387415 [])^[k] [] = [0] := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> rfl

private lemma w060557 (c u0 : List ℤ) (k : ℕ) :
    w716598 c u0 k = w242764 c u0 k := by
  rcases Nat.eq_zero_or_pos c.length with h | hN
  · obtain rfl := List.length_eq_zero_iff.1 h
    have : w264951 [] u0 = [] := rfl
    rw [w716598, this, w242764, w449845]
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
    rcases w679693 k with h' | h' <;> rw [h'] <;> rfl
  · have w332889 : w264951 c u0 = List.ofFn fun i : Fin c.length => u0.getD i 0 := by
      apply List.ext_getElem (by simp [w264951])
      intro j h1 h2
      simp [w264951]
    rw [w716598, w332889, w423284 c hN, w242764, w449845]
    simp [List.getD_eq_getElem?_getD, hN]

private lemma w038843 : Primrec₂ w701886 := by
  have hN : Primrec fun p : List ℤ × List ℤ => p.1.length := Primrec.list_length.comp Primrec.fst
  have w220495 : Primrec₂ fun (p : List ℤ × List ℤ) (j : ℕ) =>
      p.1.getD j 0 * p.2.getD (p.1.length - 1 - j) 0 :=
    w117494.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))
  exact w992667.comp (Primrec.list_map (Primrec.list_range.comp hN) w220495)

private lemma w988395 : Primrec₂ w387415 :=
  Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd) w038843

private lemma w765966 : Primrec₂ w264951 :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma w121718 :
    Primrec fun q : (List ℤ × List ℤ) × ℕ => w716598 q.1.1 q.1.2 q.2 :=
  (Primrec.list_getD 0).comp
    (Primrec.nat_iterate Primrec.snd
      (w765966.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (w988395.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const 0)

theorem w623125 : w092997 :=
  (w121718.of_eq fun q => w060557 q.1.1 q.1.2 q.2).to_comp

end w439130.v447140.v804606
