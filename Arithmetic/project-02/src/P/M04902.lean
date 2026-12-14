import P.M40020

noncomputable section

open Filter Equiv

namespace w439130.w705092.Order

variable {d : ℕ}

private abbrev w824388 (d j : ℕ) : Type := {l : List (Fin d) // v035323 l ∧ l.length ≤ j}

private lemma w595841 (d j : ℕ) : Finite (w824388 d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | v035323 l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def w655210 (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma w822308 {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : v035323 l ∧ l.length ≤ j) :
    v035323 (w655210 j i l) ∧ (w655210 j i l).length ≤ j := by
  unfold w655210
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy w265220
    subst w265220
    exact h1 hy
  · exact h

private lemma w833945 {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : v035323 l ∧ l.length ≤ j) :
    w655210 j i (w655210 j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [w655210, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [w655210, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [w655210, ha, hj]

private def w900323 (j : ℕ) (i : Fin d) : Perm (w824388 d j) :=
  Function.Involutive.toPerm (fun l => ⟨w655210 j i l.1, w822308 i l.2⟩)
    fun l => Subtype.ext (w833945 i l.2)

private def w597276 (d j : ℕ) : v895175 d →* Perm (w824388 d j) :=
  PresentedGroup.toGroup (f := w900323 j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [w900323]
    exact Subtype.ext (w833945 i l.2))

private lemma w859076 (j : ℕ) (i : Fin d) : w597276 d j (gen i) = w900323 j i :=
  PresentedGroup.toGroup.of _

private lemma w121886 (a : Fin d) (w : List (Fin d)) : v333374 (a :: w) = gen a * v333374 w := by
  simp [v333374]

private def w035540 (d j : ℕ) : w824388 d j := ⟨[], by simp [v035323], by simp⟩

private lemma w073699 {j : ℕ} :
    ∀ w : List (Fin d), v035323 w → w.length ≤ j → (w597276 d j (v333374 w) (w035540 d j)).1 = w
  | [], _, _ => by simp [v333374, w035540]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := w073699 w hw.tail hlen.le
    rw [w121886, map_mul, Perm.mul_apply, w859076]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [w900323, Function.Involutive.coe_toPerm, w655210, ih]
    simp [hhead, hlen]

private lemma w828331 (L : Type) [Finite L] : Finite (v895175 d →* Perm L) :=
  Finite.of_injective (fun f i => f (gen i)) fun _ _ h => PresentedGroup.ext fun i => congrFun h i

private def w382808 (L : Type) : MulAut (v895175 d) →* Perm (v895175 d →* Perm L) where
  toFun φ :=
    { toFun := fun f => f.comp φ.symm.toMonoidHom
      invFun := fun f => f.comp φ.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun g => by simp
      right_inv := fun f => MonoidHom.ext fun g => by simp }
  map_one' := Equiv.ext fun f => MonoidHom.ext fun g => rfl
  map_mul' _ _ := Equiv.ext fun f => MonoidHom.ext fun g => rfl

theorem w223406 : w968513 := by
  intro w581550 d
  refine ⟨fun j => (w382808 (d := d) (w824388 d j)).ker, fun j => ?_, ?_⟩
  · have := w595841 d j
    have := w828331 (d := d) (w824388 d j)
    exact ⟨inferInstance, inferInstance⟩
  intro φ hφ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ g := by
    by_contra! h
    exact hφ (MulEquiv.ext h)
  obtain ⟨w, ⟨hw, w316762⟩, -⟩ := w581550 d (g⁻¹ * φ g)
  have w713276 : w ≠ [] := by
    rintro rfl
    rw [v333374, List.map_nil, List.prod_nil] at w316762
    exact hg (inv_mul_eq_one.1 w316762.symm).symm
  refine eventually_atTop.2 ⟨w.length, fun j hj hmem => w713276 ?_⟩
  have hfix : (w597276 d j).comp φ.symm.toMonoidHom = w597276 d j :=
    congrArg (· (w597276 d j)) (MonoidHom.mem_ker.1 hmem)
  have hφg : w597276 d j (φ g) = w597276 d j g := by
    simpa using (DFunLike.congr_fun hfix (φ g)).symm
  have h := w073699 w hw hj
  rw [w316762, map_mul, hφg, map_inv, inv_mul_cancel, Perm.one_apply] at h
  exact h.symm

end w439130.w705092.Order
