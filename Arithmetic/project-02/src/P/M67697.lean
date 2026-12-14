import P.M72197

namespace w439130.w705092.v256363.w438592.w155833.v875814
open w439130.w705092.Order w439130.w705092.v256363

variable {d : ℕ}

private lemma w196855 (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma w224099 (x : Fin d) (g : v895175 d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, w196855, one_mul]

private lemma w215962 : v333374 ([] : List (Fin d)) = 1 := by simp [v333374]

private lemma w121886 (x : Fin d) (l : List (Fin d)) : v333374 (x :: l) = gen x * v333374 l := by
  simp [v333374]

private lemma w778200 (l m : List (Fin d)) : v333374 (l ++ m) = v333374 l * v333374 m := by
  simp [v333374]

private lemma w647269 (x : Fin d) (l : List (Fin d)) :
    w694462 (x :: l) = v791119 (some x) l.head? + w694462 l := by
  cases l <;> rfl

private def v225764 (a b i : Fin d) : Fin d := if i = a then b else a

private def w425852 (b : Fin d) (o : Option (Fin d)) : ℤ := if o = some b then 1 else 0

private lemma w256115 (b : Fin d) : w425852 b (some b) = 1 := by simp [w425852]

private lemma w084745 {a b : Fin d} (h : a ≠ b) : w425852 b (some a) = 0 := by
  simp [w425852, h]

private lemma w535281 (a b : Fin d) : v225764 a b a = b := by simp [v225764]

private lemma w577797 {a b : Fin d} (h : a ≠ b) : v225764 a b b = a := by
  simp [v225764, Ne.symm h]

private lemma w905392 {a b : Fin d} (hab : (b : ℕ) = a + 1) : v791119 (some a) (some b) = 1 := by
  show Int.sign (((b : ℕ) : ℤ) - (a : ℕ)) = 1
  rw [hab]; push_cast; simp

private lemma w633171 {a b : Fin d} (hab : (b : ℕ) = a + 1) : v791119 (some b) (some a) = -1 := by
  show Int.sign (((a : ℕ) : ℤ) - (b : ℕ)) = -1
  rw [hab]; push_cast; simp

private lemma w727247 {a b : Fin d} (hab : (b : ℕ) = a + 1) (l : List (Fin d)) (h : v035323 l)
    (hp : ∀ i ∈ l, i = a ∨ i = b) : w694462 l = w425852 b l.getLast? - w425852 b l.head? := by
  have w713276 : a ≠ b := fun e => by rw [e] at hab; omega
  induction l with
  | nil => simp [w694462, w425852]
  | cons x t ih =>
    cases t with
    | nil => simp [w694462, w425852]
    | cons y l =>
      have h' := List.isChain_cons_cons.mp h
      rw [w647269, ih h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))]
      simp only [List.head?_cons, List.getLast?_cons_cons]
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [w905392 hab, w256115, w084745 w713276]; ring
      · rw [w633171 hab, w256115, w084745 w713276]; ring
      · exact absurd rfl h'.1

private lemma w712431 {a b : Fin d} (w713276 : a ≠ b) : ∀ l : List (Fin d), v035323 l → (∀ i ∈ l, i = a ∨ i = b) →
    v035323 (l.map (v225764 a b))
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: l, h, hp => by
      have h' := List.isChain_cons_cons.mp h
      have ih := w712431 w713276 (y :: l) h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.map_cons] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [w535281, w577797 w713276]; exact Ne.symm w713276
      · rw [w535281, w577797 w713276]; exact w713276
      · exact absurd rfl h'.1

private lemma w162046 {a b : Fin d} (w713276 : a ≠ b) (l : List (Fin d)) (hp : ∀ i ∈ l, i = a ∨ i = b) :
    ∀ i ∈ l.map (v225764 a b), i = a ∨ i = b := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases hp j hj with h | h <;> rw [h]
  · rw [w535281]; exact Or.inr rfl
  · rw [w577797 w713276]; exact Or.inl rfl

private lemma w612267 {a b : Fin d} (w713276 : a ≠ b) (φ : MulAut (v895175 d)) (ha : φ (gen a) = gen b)
    (hb : φ (gen b) = gen b * gen a * gen b) : ∀ l : List (Fin d), (∀ i ∈ l, i = a ∨ i = b) →
    gen b * φ (v333374 l) * gen b = v333374 (l.map (v225764 a b))
  | [], _ => by simp [w215962, w196855]
  | x :: l, hp => by
      have hx : gen b * φ (gen x) * gen b = gen (v225764 a b x) := by
        rcases hp x (by simp) with h | h <;> rw [h]
        · rw [ha, w535281, mul_assoc, w224099]
        · rw [hb, w577797 w713276]; simp only [mul_assoc, w224099, w196855, mul_one]
      rw [w121886, map_mul, List.map_cons, w121886,
        ← w612267 w713276 φ ha hb l (fun i hi => hp i (List.mem_cons_of_mem _ hi)), ← hx]
      simp only [mul_assoc, w224099]

theorem w773721 (hN : v092584) (hB : v782116) {a b : Fin d}
    (φ : MulAut (Order.v895175 d)) (hφ : w151472 a b φ) (x : Order.v895175 d) (hl : ∀ i ∈ w086941 x, i = a ∨ i = b) :
    ((w086941 x).head? = some b → w077945 (gen b * φ x) = w077945 x + 1 ∧ gen b * φ x ≠ 1) ∧
    ((w086941 x).getLast? = some b → w077945 (φ x * gen b) = w077945 x - 1 ∧ φ x * gen b ≠ 1) ∧
    ((w086941 x).head? = some b → (w086941 x).getLast? = some b →
      w077945 (gen b * φ x * gen b) = w077945 x ∧ gen b * φ x * gen b ≠ 1) := by
  obtain ⟨hab, ha, hb, -⟩ := hφ
  have w713276 : a ≠ b := fun e => by rw [e] at hab; omega
  have hspec : v035323 (w086941 x) ∧ v333374 (w086941 x) = x := Classical.epsilon_spec (hN d x).exists
  have hwx : w077945 x = w694462 (w086941 x) := rfl
  generalize w086941 x = r at hspec hwx hl
  obtain ⟨hr, hx⟩ := hspec
  have w214026 : ∀ l, v035323 l → (∀ i ∈ l, i = a ∨ i = b) →
      w077945 (v333374 l) = w425852 b l.getLast? - w425852 b l.head? := fun l h hp => by
    rw [(hB d).1 l h, w727247 hab l h hp]
  have w313712 : ∀ l : List (Fin d), v035323 l → v333374 l = 1 → l = [] := fun l h hw =>
    (hN d 1).unique ⟨h, hw⟩ ⟨List.isChain_nil, w215962⟩
  have hconj : gen b * φ x * gen b = v333374 (r.map (v225764 a b)) := by rw [← hx]; exact w612267 w713276 φ ha hb r hl
  rw [hwx, w727247 hab r hr hl]
  have hy1 : gen b * φ x = v333374 (r.map (v225764 a b)) * gen b := by
    rw [← hconj, mul_assoc _ (gen b) (gen b), w196855, mul_one]
  have hy2 : φ x * gen b = gen b * v333374 (r.map (v225764 a b)) := by
    rw [← hconj]; simp only [mul_assoc, w224099]
  have w670618 := w712431 w713276 r hr hl
  have hmp := w162046 w713276 r hl
  refine ⟨fun hh => ?_, fun hl' => ?_, fun hh hl' => ?_⟩
  · rw [hy1]
    rcases hlast : r.getLast? with _ | z
    · rw [List.getLast?_eq_none_iff] at hlast; simp [hlast] at hh
    obtain ⟨w575353, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr0 : w575353 ≠ [] := by rintro rfl; simp at hh; exact w713276 hh
      have hc := List.isChain_append.mp hr
      have hp0 : ∀ i ∈ w575353, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have w590068 : w575353.getLast? = some b := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr0)
        rw [hw]
        rcases hp0 w (List.mem_of_getLast? hw) with e | e
        · exact absurd e (hc.2.2 w (by simp [hw]) z (by simp))
        · rw [e]
      have w115648 : w575353.head? = some b := by
        cases w575353 with
        | nil => exact absurd rfl hr0
        | cons w t => simpa using hh
      rw [List.map_append, w778200, List.map_singleton, w535281, mul_assoc, w121886, w215962,
        mul_one, w196855, mul_one]
      have hm0 := w712431 w713276 w575353 hc.1 hp0
      refine ⟨?_, fun e => ?_⟩
      · rw [w214026 _ hm0 (w162046 w713276 w575353 hp0), List.getLast?_map, List.head?_map, w590068, w115648]
        simp only [hh, Option.map_some, w577797 w713276, w256115, w084745 w713276]
        norm_num
      · exact (List.map_eq_nil_iff.mp (w313712 _ hm0 e)) |> hr0
    ·
      have w418967 : v035323 ((w575353 ++ [z]).map (v225764 a z) ++ [z]) := by
        refine List.isChain_append.mpr ⟨w670618, List.isChain_singleton _, fun p hp q hq => ?_⟩
        rw [List.getLast?_map, hlast] at hp
        simp only [Option.map_some, w577797 w713276, Option.mem_def, Option.some.injEq] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        rw [← hp, ← hq]; exact w713276
      have hw := w214026 _ w418967 (fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact hmp i h
        · exact Or.inr (List.mem_singleton.mp h))
      rw [w778200, w121886, w215962, mul_one] at hw
      refine ⟨?_, fun e => ?_⟩
      · rw [hw]
        simp only [hh, List.getLast?_concat, List.head?_append, List.head?_map, Option.map_some,
          w577797 w713276, Option.some_or, w256115, w084745 w713276]
        norm_num
      · have e' : v333374 ((w575353 ++ [z]).map (v225764 a z) ++ [z]) = 1 := by
          rw [w778200, w121886, w215962, mul_one]; exact e
        simpa using w313712 _ w418967 e'
  · rw [hy2]
    rcases hhead : r.head? with _ | z
    · rw [List.head?_eq_none_iff] at hhead; simp [hhead] at hl'
    obtain ⟨r1, rfl⟩ := List.head?_eq_some_iff.mp hhead
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr1 : r1 ≠ [] := by rintro rfl; simp at hl'; exact w713276 hl'
      have hc := List.isChain_cons.mp hr
      have hp1 : ∀ i ∈ r1, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have w125301 : r1.head? = some b := by
        cases r1 with
        | nil => exact absurd rfl hr1
        | cons w t =>
          rcases hp1 w (by simp) with e | e
          · exact absurd e.symm (hc.1 w (by simp))
          · rw [e]; rfl
      have w475931 : r1.getLast? = some b := by
        rw [List.getLast?_cons] at hl'
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr1)
        rw [hw] at hl' ⊢; simpa using hl'
      rw [List.map_cons, w535281, w121886, w224099]
      have hm1 := w712431 w713276 r1 hc.2 hp1
      refine ⟨?_, fun e => ?_⟩
      · rw [w214026 _ hm1 (w162046 w713276 r1 hp1), List.getLast?_map, List.head?_map, w475931, w125301]
        simp only [hl', Option.map_some, w577797 w713276, w256115, w084745 w713276]
        norm_num
      · exact (List.map_eq_nil_iff.mp (w313712 _ hm1 e)) |> hr1
    ·
      have w418967 : v035323 (z :: (z :: r1).map (v225764 a z)) := by
        refine List.isChain_cons.mpr ⟨fun q hq => ?_, w670618⟩
        simp only [List.map_cons, List.head?_cons, w577797 w713276, Option.mem_def, Option.some.injEq] at hq
        rw [← hq]; exact Ne.symm w713276
      refine ⟨?_, fun e => ?_⟩
      · rw [← w121886, (hB d).1 _ w418967, w647269, w727247 hab _ w670618 hmp, List.getLast?_map, List.head?_map]
        simp only [hl', hhead, Option.map_some, w577797 w713276, w633171 hab,
          w256115, w084745 w713276]
        norm_num
      · rw [← w121886] at e
        simpa using w313712 _ w418967 e
  · rw [hconj]
    have hw := w214026 _ w670618 hmp
    refine ⟨?_, fun e => ?_⟩
    · rw [hw, List.getLast?_map, List.head?_map]
      simp only [hh, hl', Option.map_some, w577797 w713276, w084745 w713276, w256115]
      norm_num
    · have := w313712 _ w670618 e
      rw [List.map_eq_nil_iff] at this
      simp [this] at hh

end w439130.w705092.v256363.w438592.w155833.v875814
