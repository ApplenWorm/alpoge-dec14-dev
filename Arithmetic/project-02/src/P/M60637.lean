import P.M92280

namespace w439130.w824234

namespace w506876

open MvPolynomial V.w052580

theorem w748205 {R : Type} [CommRing R] (x : ℕ → R) (p : v107705) :
    p.val x = aeval x (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [v107705.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem w867021 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) :
    v918387 T x l = if h : l < T.length then x T[l] else 0 := by
  unfold v918387
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

def w681095 (T : List ℕ) : List v107705 := T.map fun j => [(false, [j])]

theorem w580815 : Primrec w681095 :=
  Primrec.list_map .id (Primrec.list_cons.comp (Primrec.pair (Primrec.const false)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))) (Primrec.const [])).to₂

theorem w799751 (T : List ℕ) (l : ℕ) : ((w681095 T).getD l []).val (X : ℕ → MvPolynomial ℕ ℤ) = v918387 T (X : ℕ → MvPolynomial ℕ ℤ) l := by
  rw [w867021]
  split_ifs with h
  · simp [w681095, List.getD_eq_getElem?_getD, h, v107705.val]
  · simp [w681095, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), v107705.val]

theorem w914898 (w686387 : w323431) {α : Type} [Primcodable α] {T : α → List ℕ} (hT : Computable T) :
    w557926 fun b : α × v107705 => aeval (fun l => v918387 (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) :=
  w686387.subst (p := fun b : α × v107705 => b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) (q := fun p => v918387 (T p.1.1) (X : ℕ → MvPolynomial ℕ ℤ) p.2)
    ⟨Prod.snd, Computable.snd, fun _ => rfl⟩
    ⟨fun p => (w681095 (T p.1.1)).getD p.2 [], (Primrec.list_getD []).to_comp.comp
      (w580815.to_comp.comp (hT.comp (Computable.fst.comp .fst))) Computable.snd,
      fun _ => w799751 _ _⟩

theorem w127388 {R : Type} [CommRing R] (T : List ℕ) (D : v107705) (x : ℕ → R) :
    aeval x (aeval (fun l => v918387 T (X : ℕ → MvPolynomial ℕ ℤ) l) (D.val (X : ℕ → MvPolynomial ℕ ℤ))) = D.val (v918387 T x) := by
  rw [w748205 (v918387 T x), aeval_eq_bind₁, aeval_bind₁]
  congr 1
  congr 1
  funext l
  rw [w867021, w867021]
  split_ifs <;> simp

theorem w844896 (E : List v107705) :
    (∀ z : ℕ → ℂ, ∃ c ∈ E, c.val z ≠ 0) ↔ ∀ x, ¬ v922859 E x := by
  constructor
  · rintro h x ⟨y, hy⟩
    obtain ⟨c, hc, w713276⟩ := h (w392675 x y)
    exact w713276 (hy c hc)
  · intro h z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    refine h (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩
    have : w392675 (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := funext fun i => by
      unfold w392675
      split_ifs with hi
      · dsimp only
        rw [show 2 * (i / 2) = i by have := Nat.div_add_mod i 2; omega]
      · dsimp only
        rw [show 2 * (i / 2) + 1 = i by have := Nat.div_add_mod i 2; omega]
    rw [this]
    exact hz c hc

end w506876

end w439130.w824234
