import P.M72197
import P.M29480

noncomputable section

namespace w439130.w705092.v256363
open w439130.w705092.Order Equiv w817163

variable {d : ℕ} {V : Type} [DecidableEq V]

section Cut
variable [Fintype V] {a b : Fin (d + 2)}

private def w201301 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))) (w : V) (t : Order.v895175 (d + 2)) :
    List (Fin (d + 2)) :=
  w086941 (v809484 E w (ψ t))

private def w073686 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))) :
    List (V × Order.v895175 (d + 2) × Fin (d + 2)) → List (Fin (d + 2))
  | [] => []
  | (w, t, x) :: s => w073686 E ψ s ++ w201301 E ψ w t ++ [x]

private def w416909 (ε : Fin (d + 2) → Sym2 V) (v : V) : V → List (V × Order.v895175 (d + 2) × Fin (d + 2)) → Prop
  | w, [] => w = v
  | w, (w₀, t₀, x) :: s => w = v388146 (ε x) (v380217 ε w₀ t₀) ∧ w416909 ε v w₀ s

private def v916798 (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.v895175 (d + 2))
    (s : List (V × Order.v895175 (d + 2) × Fin (d + 2))) (w : V) (t : Order.v895175 (d + 2)) : Prop :=
  t ∈ v121055 {a, b} ∧ (∀ e ∈ s, e.2.1 ∈ v121055 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) ∧ w416909 ε v w s ∧
    v380217 ε v g = v380217 ε w t

private def w759776 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))) (v : V) (g : Order.v895175 (d + 2))
    (s : List (V × Order.v895175 (d + 2) × Fin (d + 2))) (w : V) (t : Order.v895175 (d + 2)) : Prop :=
  v809484 E v (ψ g) = v333374 (w073686 E ψ s ++ w201301 E ψ w t) ∧ v035323 (w073686 E ψ s ++ w201301 E ψ w t)

private def w928325 (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) : V → List (Fin (d + 2)) → ℤ
  | _, [] => 0
  | v, i :: l => (if i = a ∨ i = b then u (v388146 (ε i) v) - u v else 0) + w928325 a b ε u (v388146 (ε i) v) l

private def w133692 (a b : Fin (d + 2)) (ε E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))) : Prop :=
  (∀ w g, v380217 E w (ψ g) = v380217 ε w g) ∧ (∀ t ∈ v121055 {a, b}, ψ t ∈ v121055 {a, b}) ∧
    (∀ x, x ≠ a → x ≠ b → ψ (gen x) = gen x ∧ E x = ε x) ∧
    ∀ w, ∀ t ∈ v121055 {a, b}, (v809484 E w (ψ t) = 1 ↔ v809484 ε w t = 1)

private def w320475 (a b : Fin (d + 2)) (o : Option (Fin (d + 2))) : Prop := ∀ x, o = some x → x ≠ a ∧ x ≠ b

private def w335156 (a b : Fin (d + 2)) (o o' : Option (Fin (d + 2))) : Prop :=
  (o = o' ∧ w320475 a b o) ∨ ∃ p q, o = some p ∧ o' = some q ∧ (p = a ∨ p = b) ∧ (q = a ∨ q = b)

omit [Fintype V] in
private lemma w474209 (ε : Fin (d + 2) → Sym2 V) : w133692 a b ε ε 1 :=
  ⟨fun _ _ => rfl, fun _ ht => ht, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩

omit [Fintype V] in
private lemma w942883 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2)))
    (s : List (V × Order.v895175 (d + 2) × Fin (d + 2))) : (w073686 E ψ s).getLast? = s.head?.map fun e => e.2.2 := by
  cases s with
  | nil => rfl
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [w073686]

omit [Fintype V] in
private lemma w044234 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2)))
    (s : List (V × Order.v895175 (d + 2) × Fin (d + 2))) : w073686 E ψ s = [] ↔ s = [] := by
  cases s with
  | nil => simp [w073686]
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [w073686]

omit [Fintype V] in
private lemma w730384 (hN : v092584) (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))) (w : V)
    (t : Order.v895175 (d + 2)) : v333374 (w201301 E ψ w t) = v809484 E w (ψ t) :=
  (w753337 hN _).2

private lemma w647640 (hw : w014962) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.v895175 (d + 2))}
    (hc : w133692 a b ε E ψ) {w : V} {t : Order.v895175 (d + 2)} (ht : t ∈ v121055 {a, b}) :
    ∀ x ∈ w201301 E ψ w t, x = a ∨ x = b := by
  intro x hx
  have := (w015454 hw E (v := w) (hc.2.1 t ht)).2 x hx
  simpa using this

omit [Fintype V] in
private lemma w810248 (hN : v092584) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.v895175 (d + 2))}
    (hc : w133692 a b ε E ψ) {w : V} {t : Order.v895175 (d + 2)} (ht : t ∈ v121055 {a, b}) :
    w201301 E ψ w t = [] ↔ v809484 ε w t = 1 := by
  rw [← hc.2.2.2 w t ht]
  constructor
  · intro h
    rw [← w730384 hN E ψ w t, h]
    simp [v333374]
  · intro h
    simp only [w201301, h, w437052 hN]

private lemma w308906 {i : Fin (d + 2)} (hi : i = a ∨ i = b) : gen i ∈ v121055 ({a, b} : Finset (Fin (d + 2))) :=
  Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

omit [Fintype V] in
private lemma w774439 {E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.v895175 (d + 2))}
    {s : List (V × Order.v895175 (d + 2) × Fin (d + 2))}
    (hs : ∀ e ∈ s, e.2.1 ∈ v121055 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) :
    ∀ x ∈ (w073686 E ψ s).getLast?, x ≠ a ∧ x ≠ b := by
  intro x hx
  rw [w942883] at hx
  cases s with
  | nil => simp at hx
  | cons e s =>
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (hs e (by simp)).2

private lemma w365440 {P R : List (Fin (d + 2))} (h : v035323 (P ++ R)) : v035323 P :=
  (List.isChain_append.mp h).1

private lemma w154128 {P R : List (Fin (d + 2))} (hP : v035323 P)
    (w430147 : ∀ x ∈ P.getLast?, x ≠ a ∧ x ≠ b) (hR : v035323 R) (w621664 : ∀ y ∈ R, y = a ∨ y = b) : v035323 (P ++ R) := by
  refine List.isChain_append.mpr ⟨hP, hR, fun x hx y hy => ?_⟩
  have h1 := w430147 x hx
  have h2 := w621664 y (List.mem_of_mem_head? hy)
  rcases h2 with rfl | rfl
  · exact h1.1
  · exact h1.2

section w175802
variable (hN : v092584) (hw : w014962) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.v895175 (d + 2))}
  (hc : w133692 a b ε E ψ) {v : V} {g : Order.v895175 (d + 2)} {s : List (V × Order.v895175 (d + 2) × Fin (d + 2))}
  {w : V} {t : Order.v895175 (d + 2)} (hB : v916798 a b ε v g s w t) (hG : w759776 E ψ v g s w t) {i : Fin (d + 2)}
include hN hw hc hB hG

private lemma w308276 (hi : i = a ∨ i = b) : w759776 E ψ v (g * gen i) s w (t * gen i) := by
  have hd : v380217 E v (ψ g) = v380217 E w (ψ t) := by rw [hc.1, hc.1, hB.2.2.2]
  have ht' : t * gen i ∈ v121055 {a, b} := mul_mem hB.1 (w308906 hi)
  refine ⟨?_, ?_⟩
  · rw [w778200, w730384 hN, map_mul, map_mul, w033457 hw, w033457 hw, hG.1, w778200, w730384 hN, hd,
      mul_assoc]
  · exact w154128 (w365440 hG.2) (w774439 hB.2.1) (w753337 hN _).1 (w647640 hw hc ht')

omit hN in
private lemma w346435 (hia : i ≠ a) (hib : i ≠ b) (hy : v380217 ε w t ∉ ε i) : w759776 E ψ v (g * gen i) s w t := by
  have hψ := hc.2.2.1 i hia hib
  refine ⟨?_, hG.2⟩
  rw [map_mul, w033457 hw, hψ.1, w800310 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false hy), mul_one, hG.1]

private lemma w845016 (hia : i ≠ a) (hib : i ≠ b) (hy : v380217 ε w t ∈ ε i)
    (hn : ¬(v809484 ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i)) :
    w759776 E ψ v (g * gen i) ((w, t, i) :: s) (v388146 (ε i) (v380217 ε w t)) 1 := by
  have hψ := hc.2.2.1 i hia hib
  have w921649 : w201301 E ψ (v388146 (ε i) (v380217 ε w t)) 1 = [] := by
    simp only [w201301, map_one, w240869 hw, w437052 hN]
  have hL : w073686 E ψ ((w, t, i) :: s) ++ w201301 E ψ (v388146 (ε i) (v380217 ε w t)) 1 =
      (w073686 E ψ s ++ w201301 E ψ w t) ++ [i] := by
    rw [w921649, List.append_nil]
    rfl
  unfold w759776
  rw [hL]
  refine ⟨?_, ?_⟩
  · rw [map_mul, w033457 hw, hψ.1, w800310 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hG.1, w778200 (_ ++ _)]
    simp [v333374]
  · refine List.isChain_append.mpr ⟨hG.2, List.isChain_singleton _, fun x hx y hy' => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
    subst hy'
    by_cases hr : w201301 E ψ w t = []
    · have h1 : v809484 ε w t = 1 := (w810248 hN hc hB.1).mp hr
      rw [hr, List.append_nil, w942883] at hx
      intro hxi
      subst hxi
      exact hn ⟨h1, hx⟩
    · rw [List.getLast?_append_of_ne_nil _ hr] at hx
      rcases w647640 hw hc hB.1 x (List.mem_of_getLast? hx) with rfl | rfl
      · exact fun h => hia h.symm
      · exact fun h => hib h.symm

private lemma w710714 (hia : i ≠ a) (hib : i ≠ b) (hy : v380217 ε w t ∈ ε i) (h1 : v809484 ε w t = 1) {w₀ : V}
    {t₀ : Order.v895175 (d + 2)} {s₀ : List (V × Order.v895175 (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    w759776 E ψ v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  have hψ := hc.2.2.1 i hia hib
  have hr : w201301 E ψ w t = [] := (w810248 hN hc hB.1).mpr h1
  have w417284 := hG.1
  have w688451 := hG.2
  simp only [w073686, hr, List.append_nil] at w417284 w688451
  refine ⟨?_, w365440 w688451⟩
  rw [map_mul, w033457 hw, hψ.1, w800310 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), w417284, w778200 (_ ++ _)]
  simp [v333374, mul_assoc, w196855]

end w175802

section w607102
variable (hw : w014962) {ε : Fin (d + 2) → Sym2 V} {v : V} {g : Order.v895175 (d + 2)}
  {s : List (V × Order.v895175 (d + 2) × Fin (d + 2))} {w : V} {t : Order.v895175 (d + 2)} (hB : v916798 a b ε v g s w t)
  {i : Fin (d + 2)}
include hw hB

private lemma w858188 (hi : i = a ∨ i = b) : v916798 a b ε v (g * gen i) s w (t * gen i) := by
  refine ⟨mul_mem hB.1 (w308906 hi), hB.2.1, hB.2.2.1, ?_⟩
  rw [w784523 hw, w784523 hw, hB.2.2.2]

private lemma w516607 (hy : v380217 ε w t ∉ ε i) : v916798 a b ε v (g * gen i) s w t := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rw [w784523 hw, w788426 hw, hB.2.2.2, w449007 hy]

private lemma w258309 (hia : i ≠ a) (hib : i ≠ b) :
    v916798 a b ε v (g * gen i) ((w, t, i) :: s) (v388146 (ε i) (v380217 ε w t)) 1 := by
  refine ⟨one_mem _, ?_, ⟨rfl, hB.2.2.1⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hB.1, hia, hib⟩
    · exact hB.2.1 e he
  · rw [w784523 hw, w788426 hw, hB.2.2.2, w413248 hw]

private lemma w894831 (h1 : v809484 ε w t = 1) {w₀ : V} {t₀ : Order.v895175 (d + 2)}
    {s₀ : List (V × Order.v895175 (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    v916798 a b ε v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  obtain ⟨hw0, hch⟩ := hB.2.2.1
  have he := hB.2.1 (w₀, t₀, i) (by simp)
  refine ⟨he.1, fun e w681963 => hB.2.1 e (List.mem_cons_of_mem _ w681963), hch, ?_⟩
  rw [w784523 hw, w788426 hw, hB.2.2.2, w460566 hw ε h1, hw0, w817163.v828228]

end w607102

private lemma w118665 {m n : ℤ} (h : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0)) :
    Int.sign m = Int.sign n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]

private lemma w888871 (hab : (b : ℕ) = a + 1) {o o' r : Option (Fin (d + 2))} (h : w335156 a b o o')
    (hr : w320475 a b r) : v791119 o r = v791119 o' r := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases r with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := hr x rfl
    have w322756 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have w291390 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((x : ℕ) : ℤ) - (p : ℕ)) = Int.sign (((x : ℕ) : ℤ) - (q : ℕ))
    apply w118665
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma w633058 (hab : (b : ℕ) = a + 1) {o r r' : Option (Fin (d + 2))} (ho : w320475 a b o)
    (h : w335156 a b r r') : v791119 o r = v791119 o r' := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := ho x rfl
    have w322756 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have w291390 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((p : ℕ) : ℤ) - (x : ℕ)) = Int.sign (((q : ℕ) : ℤ) - (x : ℕ))
    apply w118665
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma w443231 (w816854 : v782116) (L : List (Fin (d + 2))) (i : Fin (d + 2)) :
    w694462 (L ++ [i]) = w694462 L + v791119 L.getLast? (some i) := by
  rw [(w816854 (d + 2)).2.1 L [i]]
  rw [List.head?_cons, show w694462 [i] = 0 from rfl, add_zero]

private lemma w844206 (hN : v092584) (hw : w014962) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.v895175 (d + 2))} (hc : w133692 a b ε E ψ) {w : V} {t : Order.v895175 (d + 2)}
    (ht : t ∈ v121055 {a, b}) : w335156 a b (w201301 ε 1 w t).head? (w201301 E ψ w t).head? := by
  by_cases h : v809484 ε w t = 1
  · rw [(w810248 hN (w474209 ε) ht).mpr h, (w810248 hN hc ht).mpr h]
    exact Or.inl ⟨rfl, fun x hx => by cases hx⟩
  · rcases hr : w201301 ε 1 w t with _ | ⟨p, L⟩
    · exact absurd ((w810248 hN (w474209 ε) ht).mp hr) h
    rcases hr' : w201301 E ψ w t with _ | ⟨q, L'⟩
    · exact absurd ((w810248 hN hc ht).mp hr') h
    refine Or.inr ⟨p, q, rfl, rfl, w647640 hw (w474209 ε) ht p (by rw [hr]; simp),
      w647640 hw hc ht q (by rw [hr']; simp)⟩

private lemma w513659 (hN : v092584) (hw : w014962) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.v895175 (d + 2))} (hc : w133692 a b ε E ψ) {v : V} {g : Order.v895175 (d + 2)}
    {s : List (V × Order.v895175 (d + 2) × Fin (d + 2))} {w : V} {t : Order.v895175 (d + 2)} (hB : v916798 a b ε v g s w t) :
    w335156 a b (w073686 ε 1 s ++ w201301 ε 1 w t).getLast? (w073686 E ψ s ++ w201301 E ψ w t).getLast? := by
  have ht := hB.1
  by_cases h : v809484 ε w t = 1
  · rw [(w810248 hN (w474209 ε) ht).mpr h, (w810248 hN hc ht).mpr h, List.append_nil,
      List.append_nil, w942883, w942883]
    refine Or.inl ⟨rfl, fun x hx => ?_⟩
    cases s with
    | nil => cases hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  · have h1 : w201301 ε 1 w t ≠ [] := fun h' => h ((w810248 hN (w474209 ε) ht).mp h')
    have h2 : w201301 E ψ w t ≠ [] := fun h' => h ((w810248 hN hc ht).mp h')
    rw [List.getLast?_append_of_ne_nil _ h1, List.getLast?_append_of_ne_nil _ h2,
      List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast h2]
    exact Or.inr ⟨_, _, rfl, rfl, w647640 hw (w474209 ε) ht _ (List.getLast_mem h1),
      w647640 hw hc ht _ (List.getLast_mem h2)⟩

private lemma w844634 (hw : w014962) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) (l m : List (Fin (d + 2))) (v : V) :
    w928325 a b ε u v (l ++ m) = w928325 a b ε u v l + w928325 a b ε u (v380217 ε v (v333374 l)) m := by
  induction l generalizing v with
  | nil => simp [w928325, v333374, w413248 hw]
  | cons i l ih =>
    rw [List.cons_append]
    simp only [w928325]
    rw [ih, w121886, w784523 hw, w788426 hw]
    ring

end Cut

section Main
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.v895175 (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

private lemma w329897 (w816854 : v782116) (hab : (b : ℕ) = a + 1) {L L' : List (Fin (d + 2))} {i : Fin (d + 2)}
    (h : w335156 a b L.getLast? L'.getLast?) (hia : i ≠ a) (hib : i ≠ b) :
    w694462 (L' ++ [i]) - w694462 (L ++ [i]) = w694462 L' - w694462 L := by
  rw [w443231 w816854, w443231 w816854,
    w888871 hab h (fun x hx => by cases hx; exact ⟨hia, hib⟩)]
  ring

private lemma w053929 (hN : v092584) (hw : w014962) (w816854 : v782116) (hab : (b : ℕ) = a + 1)
    (hc : w133692 a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ v121055 {a, b}, w077945 (v809484 ε' w (φ t)) = w077945 (v809484 ε w t) + u (v380217 ε w t) - u w)
    {v : V} {g : Order.v895175 (d + 2)} {s : List (V × Order.v895175 (d + 2) × Fin (d + 2))} {w : V}
    {t : Order.v895175 (d + 2)} (hB : v916798 a b ε v g s w t) {i : Fin (d + 2)} (hi : i = a ∨ i = b) :
    w694462 (w073686 ε' φ s ++ w201301 ε' φ w (t * gen i)) - w694462 (w073686 ε 1 s ++ w201301 ε 1 w (t * gen i)) =
      w694462 (w073686 ε' φ s ++ w201301 ε' φ w t) - w694462 (w073686 ε 1 s ++ w201301 ε 1 w t) +
        (u (v388146 (ε i) (v380217 ε w t)) - u (v380217 ε w t)) := by
  have hout : w320475 a b (w073686 ε 1 s).getLast? := by
    rw [w942883]
    intro x hx
    cases s with
    | nil => simp at hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  have hti : t * gen i ∈ v121055 {a, b} :=
    mul_mem hB.1 (Subgroup.subset_closure ⟨i, by rcases hi with rfl | rfl <;> simp, rfl⟩)
  have hl : (w073686 ε' φ s).getLast? = (w073686 ε 1 s).getLast? := by rw [w942883, w942883]
  have w038255 : ∀ t', w694462 (w201301 ε 1 w t') = w077945 (v809484 ε w t') := fun t' => rfl
  have w342257 : ∀ t', w694462 (w201301 ε' φ w t') = w077945 (v809484 ε' w (φ t')) := fun t' => rfl
  have hsplit : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))) (t' : Order.v895175 (d + 2)),
      w694462 (w073686 E ψ s ++ w201301 E ψ w t') = w694462 (w073686 E ψ s) + v791119 (w073686 E ψ s).getLast? (w201301 E ψ w t').head? +
        w694462 (w201301 E ψ w t') := fun E ψ t' => (w816854 (d + 2)).2.1 _ _
  rw [hsplit, hsplit, hsplit, hsplit, hl,
    ← w633058 hab hout (w844206 hN hw hc hti), ← w633058 hab hout (w844206 hN hw hc hB.1),
    w038255, w038255, w342257, w342257, hu w _ hti, hu w _ hB.1, w784523 hw, w788426 hw]
  ring

private lemma w836453 (hN : v092584) (hw : w014962) (w816854 : v782116) (hab : (b : ℕ) = a + 1)
    (hc : w133692 a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ v121055 {a, b}, w077945 (v809484 ε' w (φ t)) = w077945 (v809484 ε w t) + u (v380217 ε w t) - u w)
    (v : V) (l : List (Fin (d + 2))) : ∃ s w t, v916798 a b ε v (v333374 l) s w t ∧ w759776 ε 1 v (v333374 l) s w t ∧
      w759776 ε' φ v (v333374 l) s w t ∧
      w694462 (w073686 ε' φ s ++ w201301 ε' φ w t) - w694462 (w073686 ε 1 s ++ w201301 ε 1 w t) = w928325 a b ε u v l := by
  induction l using List.reverseRecOn with
  | nil =>
    have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))), w201301 E ψ v 1 = [] := by
      intro E ψ
      simp [w201301, w240869 hw, w437052 hN]
    refine ⟨[], v, 1, ⟨one_mem _, by simp, rfl, by simp [v333374]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [w073686, hr, v333374, w240869 hw]
    · simp [w073686, hr, v035323]
    · simp [w073686, hr, v333374, w240869 hw]
    · simp [w073686, hr, v035323]
    · simp [w073686, hr, w928325, w694462]
  | append_singleton l i ih =>
    obtain ⟨s, w, t, hB, w417284, w688451, hT⟩ := ih
    have w601594 : v333374 (l ++ [i]) = v333374 l * gen i := by rw [w778200]; simp [v333374]
    have w378312 : w928325 a b ε u v (l ++ [i]) = w928325 a b ε u v l +
        (if i = a ∨ i = b then u (v388146 (ε i) (v380217 ε w t)) - u (v380217 ε w t) else 0) := by
      rw [w844634 hw, hB.2.2.2]
      simp [w928325]
    rw [w601594, w378312]
    by_cases hi : i = a ∨ i = b
    · refine ⟨s, w, t * gen i, w858188 hw hB hi, w308276 hN hw (w474209 ε) hB w417284 hi,
        w308276 hN hw hc hB w688451 hi, ?_⟩
      rw [w053929 hN hw w816854 hab hc u hu hB hi, hT]
      simp only [hi, ↓reduceIte]
    simp only [hi, ↓reduceIte, add_zero]
    have hia : i ≠ a := fun h => hi (Or.inl h)
    have hib : i ≠ b := fun h => hi (Or.inr h)
    by_cases hy : v380217 ε w t ∈ ε i
    · by_cases hp : v809484 ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i
      · obtain ⟨h1, hs⟩ := hp
        cases s with
        | nil => simp at hs
        | cons e s₀ =>
          obtain ⟨w₀, t₀, x⟩ := e
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
          subst hs
          have hB' := w894831 hw hB h1 rfl
          refine ⟨s₀, w₀, t₀, hB', w710714 hN hw (w474209 ε) hB w417284 hia hib hy h1 rfl,
            w710714 hN hw hc hB w688451 hia hib hy h1 rfl, ?_⟩
          rw [← hT, w073686, w073686, (w810248 hN (w474209 ε) hB.1).2 h1, (w810248 hN hc hB.1).2 h1,
            List.append_nil, List.append_nil, w329897 w816854 hab (w513659 hN hw hc hB') hia hib]
      · refine ⟨(w, t, i) :: s, v388146 (ε i) (v380217 ε w t), 1, w258309 hw hB hia hib,
          w845016 hN hw (w474209 ε) hB w417284 hia hib hy hp, w845016 hN hw hc hB w688451 hia hib hy hp, ?_⟩
        have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))) (w' : V), w201301 E ψ w' 1 = [] := by
          intro E ψ w'
          simp [w201301, w240869 hw, w437052 hN]
        rw [← hT, w073686, w073686, hr, hr, List.append_nil, List.append_nil,
          w329897 w816854 hab (w513659 hN hw hc hB) hia hib]
    · exact ⟨s, w, t, w516607 hw hB hy, w346435 hw (w474209 ε) hB w417284 hia hib hy,
        w346435 hw hc hB w688451 hia hib hy, hT⟩

end Main

theorem w642083 : w608494 := by
  intro hN w816854 hS hw hSB d V _ _ ε a b φ ε' hφ hb ha ho
  obtain ⟨u, hu⟩ := hSB d V ε a b φ ε' hφ hb ha
  have hab : (b : ℕ) = a + 1 := hφ.1
  have w519863 := w132500 hN hw hφ hb ha ho
  have hle : v121055 {a, b} ≤ (v121055 {a, b}).comap φ.toMonoidHom := by
    rw [v121055, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hga : gen a ∈ v121055 {a, b} := Subgroup.subset_closure ⟨a, by simp, rfl⟩
    have hgb : gen b ∈ v121055 {a, b} := Subgroup.subset_closure ⟨b, by simp, rfl⟩
    rcases hx with rfl | rfl
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.1]
      exact hgb
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.2.1]
      exact mul_mem (mul_mem hgb hga) hgb
  have hc : w133692 a b ε ε' φ :=
    ⟨w519863, fun t ht => hle ht, fun x h1 h2 => ⟨hφ.2.2.2 x h1 h2, ho x h1 h2⟩, fun w t ht => (hu w t ht).2.1⟩
  have w214026 : ∀ w, ∀ t ∈ v121055 {a, b}, w077945 (v809484 ε' w (φ t)) = w077945 (v809484 ε w t) + u (v380217 ε w t) - u w :=
    fun w t ht => (hu w t ht).2.2
  have hD : ∀ v l, w077945 (v809484 ε' v (φ (v333374 l))) - w077945 (v809484 ε v (v333374 l)) = w928325 a b ε u v l := by
    intro v l
    obtain ⟨s, w, t, -, w417284, w688451, hT⟩ := w836453 hN hw w816854 hab hc u w214026 v l
    have h1 := w417284.1
    simp only [MulAut.one_apply] at h1
    rw [w688451.1, h1, w564611 hN w688451.2, w564611 hN w417284.2, hT]
  have w313712 : ∀ v g, (v809484 ε' v (φ g) = 1 ↔ v809484 ε v g = 1) := by
    intro v g
    obtain ⟨s, w, t, hB, w417284, w688451, -⟩ := w836453 hN hw w816854 hab hc u w214026 v (w086941 g)
    rw [(w753337 hN g).2] at hB w417284 w688451
    have key : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.v895175 (d + 2))), w133692 a b ε E ψ →
        w759776 E ψ v g s w t → (v809484 E v (ψ g) = 1 ↔ s = [] ∧ v809484 ε w t = 1) := by
      intro E ψ hc' hG
      rw [hG.1, ← w044234 E ψ s, ← w810248 hN hc' hB.1, ← List.append_eq_nil_iff]
      exact ⟨w025317 hN hG.2, fun h => by rw [h]; simp [v333374]⟩
    have w456038 := key ε 1 (w474209 ε) w417284
    simp only [MulAut.one_apply] at w456038
    rw [key ε' φ hc w688451, w456038]
  refine ⟨?_, fun v g => ⟨w519863 v g, w313712 v g, fun h => ?_⟩⟩
  · rw [((hS (d + 2) a b).2 φ hφ).1 Finset.univ (fun _ => Finset.mem_univ _), Finset.map_univ_equiv]
  · have e1 : v809484 ε v h = v809484 ε v g * v809484 ε (v380217 ε v g) (g⁻¹ * h) := by
      rw [← w033457 hw, mul_inv_cancel_left]
    have e2 : v809484 ε' v (φ h) = v809484 ε' v (φ g) * v809484 ε' (v380217 ε v g) (φ (g⁻¹ * h)) := by
      rw [← w519863 v g, ← w033457 hw, ← map_mul, mul_inv_cancel_left]
    have m1 : (v809484 ε v g)⁻¹ * v809484 ε v h = v809484 ε (v380217 ε v g) (g⁻¹ * h) := by
      rw [e1, inv_mul_cancel_left]
    have w066881 : (v809484 ε' v (φ g))⁻¹ * v809484 ε' v (φ h) = v809484 ε' (v380217 ε v g) (φ (g⁻¹ * h)) := by
      rw [e2, inv_mul_cancel_left]
    unfold w939607
    rw [m1, w066881]
    have Dg := hD v (w086941 g)
    have w861256 := hD (v380217 ε v g) (w086941 (g⁻¹ * h))
    have w475032 := hD v (w086941 g ++ w086941 (g⁻¹ * h))
    rw [(w753337 hN g).2] at Dg
    rw [(w753337 hN (g⁻¹ * h)).2] at w861256
    rw [w844634 hw, w778200, (w753337 hN g).2, (w753337 hN (g⁻¹ * h)).2, mul_inv_cancel_left] at w475032
    linarith

end w439130.w705092.v256363
