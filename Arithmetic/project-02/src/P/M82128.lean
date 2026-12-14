import P.M94889

namespace w439130.w705092.w494574.w459383
open _root_.w439130.w705092.Order _root_.w439130.w705092.v256363 Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma w329575 (hW : w014962) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.v895175 (d + 2)))
    (h : ∀ v i, v380217 ε v (φ (gen i)) = v380217 ε' v (φ (gen i))) (v : V) (g : Order.v895175 (d + 2)) :
    v380217 ε v g = v380217 ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.v895175 (d + 2)),
      v380217 η w (x * y) = v380217 η (v380217 η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have w313712 : ∀ (η : Fin (d + 2) → Sym2 V) w, v380217 η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, w313712, w313712]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc v380217 ε v (φ x)⁻¹ = v380217 ε' (v380217 ε' (v380217 ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, w313712]
      _ = v380217 ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, w313712]

omit [Fintype V] in
private lemma w048324 {e : Sym2 V} {x : V} (hx : x ∉ e) : v388146 e x = x := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.mem_iff, not_or] at hx
    change swap p q x = x
    exact swap_apply_of_ne_of_ne hx.1 hx.2

omit [Fintype V] in
private lemma w050131 {e : Sym2 V} (h : e.IsDiag) : v388146 e = 1 := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    change swap p p = 1
    rw [swap_self]
    rfl

omit [Fintype V] in
private lemma w023573 {e : Sym2 V} (h : v388146 e = 1) : e.IsDiag := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff]
    have hp : swap p q p = p := by
      have := congrArg (fun σ : Perm V => σ p) h
      exact this
    rw [swap_apply_left] at hp
    exact hp.symm

omit [DecidableEq V] [Fintype V] in
private lemma w684581 {e : Sym2 V} {x : V} (h : e.IsDiag) (hx : x ∈ e) : e = s(x, x) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    rw [Sym2.mem_iff, or_self] at hx
    rw [hx]

private lemma w348148 (hC : w108579) {e e' : Sym2 V} (he : ¬e.IsDiag)
    (h : v388146 e' = v388146 e) : e' = e :=
  congrFun ((hC 0 V fun _ => e).2.2 (fun _ => e') (fun _ => he) fun _ => h) 0

private lemma w129951 (hW : w014962) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.v895175 (d + 2)) (k : Fin (d + 2)) (hx : v388146 (η k) (v380217 η v c⁻¹) = v380217 η v c⁻¹) :
    v380217 η v (c⁻¹ * gen k * c) = v := by
  have hmul : ∀ w (x y : Order.v895175 (d + 2)), v380217 η w (x * y) = v380217 η (v380217 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, ((hW d V η _).2.2.2.1 k).1, hx, ← hmul,
    inv_mul_cancel, (hW d V η v).2.1]

private lemma w540118 (hW : w014962) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.v895175 (d + 2)) (k : Fin (d + 2)) (hx : v380217 η v c⁻¹ ∉ η k) :
    v809484 η v (c⁻¹ * gen k * c) = 1 := by
  have hmul : ∀ w (x y : Order.v895175 (d + 2)),
      v809484 η w (x * y) = v809484 η w x * v809484 η (v380217 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).2
  have w519863 : ∀ w (x y : Order.v895175 (d + 2)), v380217 η w (x * y) = v380217 η (v380217 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hk := (hW d V η (v380217 η v c⁻¹)).2.2.2.1 k
  have h1 : v809484 η (v380217 η v c⁻¹) (gen k) = 1 := by simp [hk.2, hx]
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, h1, one_mul, hk.1,
    w048324 hx, ← hmul, inv_mul_cancel, (hW d V η v).2.2.1]

theorem w365245 : w112167 := by
  intro w395860 d V _ _ ε π φ ε' hφ w519863 w139471
  have hW := w395860.w631696
  have hC := w395860.w940264
  have w664639 := w395860.w091234
  have hSC := w395860.w806804
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', w076961 π ψ ∧ w891620 ψ ε ε'' := by
    refine w395860.w367329 (d + 2) _ ⟨1, ε, ?_, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [v394181, v333374]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, w120650⟩
      obtain ⟨σ, hσ⟩ := (w664639 (d + 2) a b).1 hab
      have w713276 : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (v388146 (ε'' a))),
        ((w664639 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_⟩
      refine ((hC d V ε).2.1 ψ ε'' w120650).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
      · rw [Function.update_of_ne w713276.symm, Function.update_self]
      · rw [Function.update_self]
      · intro i hia hib
        rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, w120650⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have w234761 : ∀ v g, v380217 ε' v g = v380217 ε'' v g := by
    refine w329575 hW φ fun v i => ?_
    rw [w519863 v i, (w120650.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have w702202 : ∀ i, v388146 (ε' i) = v388146 (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, w234761]
  suffices w107963 : ∀ i, ε' (π i) = ε'' (π i) by
    have : ε' = ε'' := funext fun k => by simpa using w107963 (π⁻¹ k)
    rw [this]
    exact w120650
  intro i
  by_cases hnd : (ε'' (π i)).IsDiag
  swap
  · exact w348148 hC hnd (w702202 _)
  have w005494 : (ε' (π i)).IsDiag := by
    by_contra h
    rw [w348148 hC h (w702202 _).symm] at hnd
    exact h hnd
  obtain ⟨c, w096076⟩ : ∃ c, φ (gen i) = c⁻¹ * gen (π i) * c := ⟨_, hφ i⟩
  have hdi : (ε i).IsDiag := by
    apply w023573
    ext v
    rw [Perm.coe_one, id_eq, ← ((hW d V ε v).2.2.2.1 i).1, ← (w120650.2 v (gen i)).1, w096076]
    refine w129951 hW ε'' v c (π i) ?_
    rw [w050131 hnd, Perm.coe_one, id_eq]
  obtain ⟨w, hwi⟩ : ∃ w, w ∈ ε i := by
    induction h : ε i using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left p q⟩
  have h' := w139471 i hdi w hwi
  have hgen : gen i ≠ (1 : Order.v895175 (d + 2)) := by
    intro h
    rw [h, map_one, (hW d V ε' w).2.2.1] at h'
    exact h' rfl
  have h'' : v809484 ε'' w (φ (gen i)) ≠ 1 := by
    intro h
    have := ((w120650.2 w (gen i)).2.1).1 h
    simp only [((hW d V ε w).2.2.2.1 i).2, hwi, ↓reduceIte] at this
    exact hgen this
  have hx'' : v380217 ε'' w c⁻¹ ∈ ε'' (π i) := by
    by_contra hx
    exact h'' (w096076 ▸ w540118 hW ε'' w c (π i) hx)
  have hx' : v380217 ε'' w c⁻¹ ∈ ε' (π i) := by
    rw [← w234761]
    by_contra hx
    exact h' (w096076 ▸ w540118 hW ε' w c (π i) hx)
  rw [w684581 hnd hx'', w684581 w005494 hx']

end w439130.w705092.w494574.w459383
