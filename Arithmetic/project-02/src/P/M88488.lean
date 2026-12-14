import P.M20117

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 Encodable w525255

namespace w955207

variable {α β : Type} [Primcodable α] [Primcodable β]

def bound (c : v107705) : ℕ := (c.map fun m => m.2.sum).sum + 1

def w883245 (L : List ℕ) : v107705 := (false, [0]) :: L.map fun e => (true, [2 * e + 1])

def w566154 (L : List ℕ) : v107705 := [(false, [0]), (true, L.map fun e => 2 * e + 1)]

def w140197 (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun i => (List.range m).map fun j => (i, j)

theorem w278937 (c : v107705) (m : Bool × List ℕ) (hm : m ∈ c) (i : ℕ) (hi : i ∈ m.2) : i < bound c := by
  have h1 : i ≤ m.2.sum := List.le_sum_of_mem hi
  have h2 : m.2.sum ≤ (c.map fun m => m.2.sum).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
  unfold bound
  omega

theorem w282254 (c : v107705) {y y' : ℕ → ℂ} (h : ∀ m ∈ c, ∀ i ∈ m.2, y i = y' i) : c.val y = c.val y' := by
  unfold v107705.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

theorem w937861 {S : Type} [CommRing S] (g : ℕ → S) (c : v107705) :
    aeval (R := ℤ) g (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val g := by
  have h := w806261 (R := MvPolynomial ℕ ℤ) (S := S) (aeval (R := ℤ) g).toRingHom c X
  simpa [Function.comp_def] using h

theorem w062913 (c : v107705) (z : ℕ → ℂ) :
    aeval (R := ℤ) z (aeval (R := ℤ) (fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)) (c.val X)) =
      c.val fun i => z (2 * i + 1) := by
  have h1 := w806261 (R := MvPolynomial ℕ ℤ) (S := MvPolynomial ℕ ℤ)
    (aeval (R := ℤ) fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)).toRingHom c X
  have h2 := w806261 (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) z).toRingHom c fun i => X (2 * i + 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, aeval_X] at h1 h2
  rw [h1]
  exact h2

theorem w041489 (L : List ℕ) (z : ℕ → ℂ) :
    (w883245 L).val z = z 0 - (L.map fun e => z (2 * e + 1)).sum := by
  induction L with
  | nil => simp [w883245, v107705.val]
  | cons e L ih =>
    simp only [w883245, v107705.val, List.map_cons, List.map_nil, List.sum_cons, List.prod_cons, List.prod_nil,
      Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, neg_mul] at ih ⊢
    linear_combination ih

theorem w704502 (L : List ℕ) (z : ℕ → ℂ) :
    (w566154 L).val z = z 0 - (L.map fun e => z (2 * e + 1)).prod := by
  simp [w566154, v107705.val, List.map_map, Function.comp_def, sub_eq_add_neg]

theorem eval_det (m : ℕ) (z : ℕ → ℂ) :
    aeval z (Matrix.of fun i j : Fin m => (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det =
      (Matrix.of fun i j : Fin m => z (2 * encode ((i : ℕ), (j : ℕ)) + 1)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

theorem w420307 {m i j : ℕ} (hi : i < m) (hj : j < m) : (i, j) ∈ w140197 m :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

theorem w927777 (l : List ℕ) (g : ℕ → ℂ) (k : ℕ) :
    (l.map g).getD k 0 = if k < l.length then g (l.getD k 0) else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

section Computability

theorem w931091 {c : α → v107705} (hc : Computable c) : Computable fun a => bound (c a) := by
  unfold bound
  exact Computable.succ.comp (w823596.w686899.w980339 (w823596.w686899.map hc (h := fun _ m => m.2.sum)
    (w823596.w686899.w980339 (Computable.snd.comp Computable.snd))))

theorem w924055 {l : α → List β} (hl : Computable l) :
    Computable fun a => w883245 ((l a).map encode) := by
  unfold w883245
  exact w823596.w686899.v189870 (w823596.w686899.map (w823596.w686899.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
    (h := fun _ e => (true, [2 * e + 1]))
    ((Computable.const true).pair (w823596.w686899.v189870 (Computable.const []) (by fun_prop)))) (Computable.const _)

theorem w731319 {l : α → List β} (hl : Computable l) :
    Computable fun a => w566154 ((l a).map encode) := by
  unfold w566154
  exact w823596.w686899.v189870 (w823596.w686899.v189870 (Computable.const []) ((Computable.const true).pair
    (w823596.w686899.map (w823596.w686899.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => 2 * e + 1) (by fun_prop)))) (Computable.const _)

theorem w328617 {n : α → ℕ} (hn : Computable n) : Computable fun a => w140197 (n a) := by
  unfold w140197
  exact w823596.w686899.v622743 (w823596.w686899.v377363 hn) (h := fun a i => (List.range (n a)).map fun j => (i, j))
    (w823596.w686899.map (w823596.w686899.v377363 (hn.comp Computable.fst)) (h := fun p j => (p.2, j))
      ((Computable.snd.comp Computable.fst).pair Computable.snd))

end Computability

end w955207

end w439130.w824234
