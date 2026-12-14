import P.M72197

namespace w439130.w705092.v256363
open w439130.w705092.Order Equiv MulOpposite

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem w196855 (i : Fin d) : gen i * gen i = (1 : v895175 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem w420163 (i : Fin d) : (gen i)⁻¹ = (gen i : v895175 d) :=
  inv_eq_of_mul_eq_one_right (w196855 i)

private theorem w121886 (i : Fin d) (l : List (Fin d)) : v333374 (i :: l) = gen i * v333374 l := by
  simp [v333374]

private theorem w778200 (l m : List (Fin d)) : v333374 (l ++ m) = v333374 l * v333374 m := by
  simp [v333374]

private theorem w493148 (l : List (Fin d)) : v333374 l.reverse = (v333374 l)⁻¹ := by
  induction l with
  | nil => simp [v333374]
  | cons i l ih =>
    rw [List.reverse_cons, w778200, ih, w121886 i l, mul_inv_rev, w420163]
    simp [v333374]

private theorem w931298 (e : Sym2 V) : v388146 e * v388146 e = 1 := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [v388146, Sym2.lift_mk]
  exact swap_mul_self p q

private theorem w048324 {e : Sym2 V} {v : V} (h : v ∉ e) : v388146 e v = v := by
  revert h
  refine Sym2.ind (fun p q h => ?_) e
  rw [Sym2.mem_iff, not_or] at h
  simp only [v388146, Sym2.lift_mk]
  exact swap_apply_of_ne_of_ne h.1 h.2

private theorem w020461 (e : Sym2 V) (v : V) : v388146 e v ∈ e ↔ v ∈ e := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [v388146, Sym2.lift_mk, Sym2.mem_iff]
  by_cases hp : v = p
  · subst hp
    simp [swap_apply_left]
  · by_cases hq : v = q
    · subst hq
      simp [swap_apply_right]
    · simp [swap_apply_of_ne_of_ne hp hq, hp, hq]

private def w101482 (ε : Fin d → Sym2 V) (i : Fin d) (v : V) : v895175 d := if v ∈ ε i then gen i else 1

private def v791119 (ε : Fin d → Sym2 V) (i : Fin d) (x : V × v895175 d) : V × v895175 d :=
  (v388146 (ε i) x.1, x.2 * w101482 ε i x.1)

private theorem w568058 (ε : Fin d → Sym2 V) (i : Fin d) : Function.Involutive (v791119 ε i) := by
  rintro ⟨v, w⟩
  have h1 : v388146 (ε i) (v388146 (ε i) v) = v := by
    rw [← Perm.mul_apply, w931298, Perm.one_apply]
  have h2 : w101482 ε i (v388146 (ε i) v) = w101482 ε i v := by
    simp only [w101482, w020461]
  have h3 : w101482 ε i v * w101482 ε i v = 1 := by
    unfold w101482
    split_ifs <;> simp [w196855]
  show (v388146 (ε i) (v388146 (ε i) v), w * w101482 ε i v * w101482 ε i (v388146 (ε i) v)) = (v, w)
  rw [h1, h2, mul_assoc, h3, mul_one]

private def w947083 (ε : Fin d → Sym2 V) (i : Fin d) : Perm (V × v895175 d) :=
  Function.Involutive.toPerm (v791119 ε i) (w568058 ε i)

private theorem w873973 (ε : Fin d → Sym2 V) (i : Fin d) : w947083 ε i * w947083 ε i = 1 := by
  ext1 x
  rw [Perm.mul_apply, Perm.one_apply]
  exact w568058 ε i x

private def w503006 (ε : Fin d → Sym2 V) : v895175 d →* (Perm V)ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (v388146 (ε i))) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, w931298, op_one])

private def w867089 (ε : Fin d → Sym2 V) : v895175 d →* (Perm (V × v895175 d))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (w947083 ε i)) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, w873973, op_one])

private theorem w020051 (ε : Fin d → Sym2 V) (i : Fin d) : w503006 ε (gen i) = op (v388146 (ε i)) :=
  PresentedGroup.toGroup.of _

private theorem w360281 (ε : Fin d → Sym2 V) (i : Fin d) : w867089 ε (gen i) = op (w947083 ε i) :=
  PresentedGroup.toGroup.of _

private theorem w618918 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (w503006 ε (v333374 l)).unop v = (w649264 ε v l).1 := by
  induction l generalizing v with
  | nil => simp [v333374, w649264]
  | cons i l ih =>
    rw [w121886, map_mul, unop_mul, Perm.mul_apply, w020051, unop_op, ih]
    by_cases w573381 : v ∈ ε i
    · simp [w649264, w573381]
    · simp [w649264, w573381, w048324 w573381]

private theorem w647593 (ε : Fin d → Sym2 V) (v : V) (w : v895175 d) (l : List (Fin d)) :
    (w867089 ε (v333374 l)).unop (v, w) = ((w649264 ε v l).1, w * v333374 (w649264 ε v l).2) := by
  induction l generalizing v w with
  | nil => simp [v333374, w649264]
  | cons i l ih =>
    rw [w121886, map_mul, unop_mul, Perm.mul_apply, w360281, unop_op]
    show (w867089 ε (v333374 l)).unop (v388146 (ε i) v, w * w101482 ε i v) = _
    rw [ih]
    by_cases w573381 : v ∈ ε i
    · simp [w649264, w573381, w101482, w121886, mul_assoc]
    · simp [w649264, w573381, w101482, w048324 w573381]

private theorem w100288 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    List.Sublist (w649264 ε v l).2 l := by
  induction l generalizing v with
  | nil => simp [w649264]
  | cons i l ih =>
    by_cases w573381 : v ∈ ε i
    · simp only [w649264, w573381, ↓reduceIte]
      exact List.Sublist.cons_cons i (ih _)
    · simp only [w649264, w573381, ↓reduceIte]
      exact List.Sublist.cons i (ih v)

private theorem w241433 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    w649264 ε v (w649264 ε v l).2 = w649264 ε v l := by
  induction l generalizing v with
  | nil => simp [w649264]
  | cons i l ih =>
    by_cases w573381 : v ∈ ε i
    · simp only [w649264, w573381, ↓reduceIte, ih]
    · simp only [w649264, w573381, ↓reduceIte, ih]

private theorem w559971 (l : List (Fin d)) :
    ∃ l', v035323 l' ∧ v333374 l' = v333374 l ∧ l'.length ≤ l.length ∧ ∀ i ∈ l', i ∈ l := by
  induction l with
  | nil => exact ⟨[], List.isChain_nil, rfl, le_rfl, fun _ h => h⟩
  | cons i l ih =>
    obtain ⟨l', hr, hw, hlen, hmem⟩ := ih
    rcases l' with _ | ⟨j, r⟩
    · refine ⟨[i], List.isChain_singleton i, ?_, by simp, by simp⟩
      rw [w121886, w121886, ← hw]
    · by_cases hij : i = j
      · subst hij
        refine ⟨r, hr.tail, ?_, ?_, ?_⟩
        · rw [w121886, ← hw, w121886, ← mul_assoc, w196855, one_mul]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          exact List.mem_cons_of_mem _ (hmem x (List.mem_cons_of_mem _ hx))
      · refine ⟨i :: j :: r, List.isChain_cons_cons.2 ⟨hij, hr⟩, ?_, ?_, ?_⟩
        · rw [w121886, hw, w121886]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem x hx)

private theorem w123961 {S : Finset (Fin d)} {l : List (Fin d)} (h : ∀ i ∈ l, i ∈ S) :
    v333374 l ∈ v121055 S := by
  induction l with
  | nil => simp [v333374, (v121055 S).one_mem]
  | cons i l ih =>
    rw [w121886]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem w135792 {S : Finset (Fin d)} {g : v895175 d} (hg : g ∈ v121055 S) :
    ∃ l : List (Fin d), (∀ i ∈ l, i ∈ S) ∧ v333374 l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp [v333374]⟩
  | one => exact ⟨[], by simp, by simp [v333374]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    exact ⟨l ++ m, fun i hi => (List.mem_append.1 hi).elim (hl i) (hm i), w778200 l m⟩
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l.reverse, fun i hi => hl i (List.mem_reverse.1 hi), w493148 l⟩

private theorem w753337 (hn : v092584) (g : v895175 d) : v035323 (w086941 g) ∧ v333374 (w086941 g) = g :=
  Classical.epsilon_spec (p := fun l => v035323 l ∧ v333374 l = g) (hn d g).exists

private theorem w864287 (hn : v092584) {l : List (Fin d)} (hl : v035323 l) : w086941 (v333374 l) = l :=
  (hn d (v333374 l)).unique (w753337 hn (v333374 l)) ⟨hl, rfl⟩

private theorem w130372 (hn : v092584) (ε : Fin d → Sym2 V) (v : V) (g : v895175 d) :
    v380217 ε v g = (w503006 ε g).unop v := by
  have h := w618918 ε v (w086941 g)
  rw [(w753337 hn g).2] at h
  exact h.symm

private theorem w868180 (hn : v092584) (ε : Fin d → Sym2 V) (v : V) (w g : v895175 d) :
    (w867089 ε g).unop (v, w) = (v380217 ε v g, w * v809484 ε v g) := by
  have h := w647593 ε v w (w086941 g)
  rw [(w753337 hn g).2] at h
  exact h

theorem w866129 : w836053 := by
  intro hn
  unfold w014962 v783589
  intro d V _ _ ε v
  have w601594 : ∀ l, v380217 ε v (v333374 l) = (w649264 ε v l).1 ∧ v809484 ε v (v333374 l) = v333374 (w649264 ε v l).2 := by
    intro l
    have h := (w868180 hn ε v 1 (v333374 l)).symm.trans (w647593 ε v 1 l)
    simp only [Prod.mk.injEq, one_mul] at h
    exact h
  have w313712 := w868180 hn ε v 1 1
  simp only [map_one, unop_one, Perm.one_apply, one_mul, Prod.mk.injEq] at w313712
  have w223204 : ∀ g, v809484 ε v (v809484 ε v g) = v809484 ε v g := by
    intro g
    show v809484 ε v (v333374 (w649264 ε v (w086941 g)).2) = v333374 (w649264 ε v (w086941 g)).2
    rw [(w601594 _).2, w241433]
  refine ⟨w601594, w313712.1.symm, w313712.2.symm, fun i => ?_, fun g => ⟨fun h => ?_, ?_, w223204 g, ?_, ?_, fun S hg => ?_⟩⟩
  · have hi : v333374 [i] = gen i := by simp [v333374]
    obtain ⟨h1, h2⟩ := w601594 [i]
    rw [hi] at h1 h2
    rw [h1, h2]
    by_cases w573381 : v ∈ ε i
    · simp [w649264, w573381, v333374]
    · simp [w649264, w573381, v333374, w048324 w573381]
  · have h3 := w868180 hn ε v 1 (g * h)
    rw [map_mul, unop_mul, Perm.mul_apply, w868180 hn, w868180 hn] at h3
    simp only [one_mul, Prod.mk.injEq] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  · show v380217 ε v (v333374 (w649264 ε v (w086941 g)).2) = (w649264 ε v (w086941 g)).1
    rw [(w601594 _).1, w241433]
  · have hsub := w100288 ε v (w086941 (v809484 ε v g))
    have hw : v333374 (w649264 ε v (w086941 (v809484 ε v g))).2 = v809484 ε v g := w223204 g
    obtain ⟨l', hl', w785386, hlen, -⟩ := w559971 (w649264 ε v (w086941 (v809484 ε v g))).2
    have w581550 : w086941 (v809484 ε v g) = l' := by rw [← hw, ← w785386, w864287 hn hl']
    exact hsub.eq_of_length_le ((congrArg List.length w581550).trans_le hlen)
  · rw [w130372 hn, map_pow, unop_pow, ← Fintype.card_perm, pow_card_eq_one, Perm.one_apply]
  · obtain ⟨l, w604852, rfl⟩ := w135792 hg
    obtain ⟨l', hl', w785386, -, hmem⟩ := w559971 l
    have w581550 : w086941 (v333374 l) = l' := by rw [← w785386, w864287 hn hl']
    have hS : ∀ i ∈ w086941 (v333374 l), i ∈ S := by
      rw [w581550]
      exact fun i hi => w604852 i (hmem i hi)
    exact ⟨w123961 (l := (w649264 ε v (w086941 (v333374 l))).2) fun i hi => hS i ((w100288 ε v _).subset hi), hS⟩

end w439130.w705092.v256363
