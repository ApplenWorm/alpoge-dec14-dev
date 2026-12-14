import P.M72197

noncomputable section

open Filter Equiv

namespace w439130.w705092.v256363
open _root_.w439130.w705092.Order

section w318131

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

private def w597276 (d j : ℕ) : Order.v895175 d →* Perm (w824388 d j) :=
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

private lemma w944811 (w581550 : v092584) {x : Order.v895175 d}
    (hx : ∀ j, w597276 d j x = 1) : x = 1 := by
  obtain ⟨w, ⟨hw, rfl⟩, -⟩ := w581550 d x
  have h := w073699 w hw le_rfl
  rw [hx, Perm.one_apply] at h
  rw [← h]
  rfl

end w318131

section Cocycle

variable {d : ℕ} {V : Type} [DecidableEq V]

private def w719283 (ε : Fin d → Sym2 V) (L : Type) : Set (V → Order.v895175 d → Perm L) :=
  {c | (∀ v g h, c v (g * h) = c v g * c (v380217 ε v g) h) ∧ ∀ v g h, v809484 ε v g = v809484 ε v h → c v g = c v h}

private lemma w135037 [Fintype V] (carry : w108579) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {ψ : MulAut (Order.v895175 (d + 2))} (hψ : w891620 ψ ε ε) {c : V → Order.v895175 (d + 2) → Perm L} (hc : c ∈ w719283 ε L) :
    (fun v g => c v (ψ g)) ∈ w719283 ε L := by
  refine ⟨fun v g h => ?_, fun v g h hgh => hc.2 v _ _ ?_⟩
  · dsimp only
    rw [map_mul, hc.1, (hψ.2 v g).1]
  · exact ((((carry d V ε).2.1 ψ ε hψ).2.2 v g).1 h).2 hgh

private lemma w084050 [Fintype V] (w631696 : w014962) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c : V → Order.v895175 (d + 2) → Perm L} (hc : c ∈ w719283 ε L) (v : V) : c v 1 = 1 := by
  have h := hc.1 v 1 1
  rw [mul_one, (w631696 d V ε v).2.1] at h
  exact mul_eq_left.1 h.symm

private lemma w395863 [Fintype V] (w631696 : w014962) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c c' : V → Order.v895175 (d + 2) → Perm L} (hc : c ∈ w719283 ε L) (hc' : c' ∈ w719283 ε L)
    (h : ∀ v i, c v (gen i) = c' v (gen i)) : ∀ (l : List (Fin (d + 2))) v, c v (v333374 l) = c' v (v333374 l)
  | [], v => by
    rw [show v333374 ([] : List (Fin (d + 2))) = 1 by simp [v333374], w084050 w631696 hc, w084050 w631696 hc']
  | i :: l, v => by rw [w121886, hc.1, hc'.1, h, w395863 w631696 hc hc' h l]

private lemma w118077 [Fintype V] (w581550 : v092584) (w631696 : w014962) {d : ℕ}
    (ε : Fin (d + 2) → Sym2 V) (L : Type) [Finite L] : Finite (w719283 ε L) := by
  refine Finite.of_injective (fun c : w719283 ε L => fun v i => c.1 v (gen i)) fun c c' w626819 => ?_
  refine Subtype.ext (funext fun v => funext fun g => ?_)
  obtain ⟨l, ⟨-, rfl⟩, -⟩ := w581550 (d + 2) g
  exact w395863 w631696 c.2 c'.2 (fun v i => congrFun (congrFun w626819 v) i) l v

private def w079036 [Fintype V] (carry : w108579) {d : ℕ} (ε : Fin (d + 2) → Sym2 V)
    (H : Subgroup (MulAut (Order.v895175 (d + 2)))) (hH : ∀ φ ∈ H, w891620 φ ε ε) (L : Type) :
    H →* Perm (w719283 ε L) where
  toFun φ :=
    { toFun := fun c => ⟨fun v g => c.1 v (φ.1⁻¹ g), w135037 carry (hH _ (H.inv_mem φ.2)) c.2⟩
      invFun := fun c => ⟨fun v g => c.1 v (φ.1 g), w135037 carry (hH _ φ.2) c.2⟩
      left_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp)
      right_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp) }
  map_one' := Equiv.ext fun c => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun c => Subtype.ext rfl

end Cocycle

theorem w445467 : w469333 := by
  intro w581550 w631696 carry d V _ _ ε H hH
  let K : ℕ → Subgroup H := fun j => (w079036 carry ε H hH (w824388 (d + 2) j)).ker
  have hK : ∀ j, (K j).Normal ∧ (K j).FiniteIndex := fun j => by
    have := w595841 (d + 2) j
    have := w118077 w581550 w631696 ε (w824388 (d + 2) j)
    exact ⟨(w079036 carry ε H hH (w824388 (d + 2) j)).normal_ker,
      inferInstanceAs (w079036 carry ε H hH (w824388 (d + 2) j)).ker.FiniteIndex⟩
  refine ⟨fun j => ⨅ k : Fin (j + 1), K k, fun j j' hjj' => ?_, fun j => ?_, fun φ => ?_⟩
  · exact le_iInf fun k => iInf_le (fun k : Fin (j' + 1) => K k) ⟨k, by omega⟩
  · exact ⟨Subgroup.normal_iInf_normal fun k => (hK k).1, Subgroup.finiteIndex_iInf fun k => (hK k).2⟩
  constructor
  · intro hfix j
    refine Subgroup.mem_iInf.2 fun k => MonoidHom.mem_ker.2 (Equiv.ext fun c => Subtype.ext ?_)
    funext v g
    refine c.2.2 v _ _ ?_
    simpa [MulAut.apply_inv_self] using (hfix v (φ.1⁻¹ g)).symm
  · intro hmem v g
    have w812574 : ∀ j, (fun v g => w597276 (d + 2) j (v809484 ε v g)) ∈ w719283 ε (w824388 (d + 2) j) :=
      fun j => ⟨fun v g h => by dsimp only; rw [(((w631696 d V ε v).2.2.2.2 g).1 h).2, map_mul],
        fun v g h hgh => by dsimp only; rw [hgh]⟩
    have key : ∀ j, w597276 (d + 2) j (v809484 ε v g) = w597276 (d + 2) j (v809484 ε v (φ.1 g)) := by
      intro j
      have hj : φ ∈ K j := Subgroup.mem_iInf.1 (hmem j) ⟨j, Nat.lt_succ_self j⟩
      have := congrArg (fun c : w719283 ε (w824388 (d + 2) j) => c.1 v (φ.1 g))
        (DFunLike.congr_fun (MonoidHom.mem_ker.1 hj) ⟨_, w812574 j⟩)
      simpa [w079036, MulAut.inv_apply_self] using this
    have h1 := w944811 w581550 (x := (v809484 ε v (φ.1 g))⁻¹ * v809484 ε v g) fun j => by
      rw [map_mul, map_inv, key, inv_mul_cancel]
    exact inv_mul_eq_one.1 h1

end w439130.w705092.v256363
