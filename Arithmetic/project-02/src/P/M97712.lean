import P.M94889

namespace w439130.w705092.w494574.w459383
open w439130.w705092.Order w439130.w705092.v256363 Function

variable {d D : ℕ} {V : Type} [DecidableEq V]

private theorem w196855 {n : ℕ} (i : Fin n) : gen i * gen i = (1 : Order.v895175 n) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin n => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem w121886 {n : ℕ} (i : Fin n) (l : List (Fin n)) : v333374 (i :: l) = gen i * v333374 l := by
  simp [v333374]

private def w717276 {m n : ℕ} (f : Fin m → Order.v895175 n) (hf : ∀ i, f i * f i = 1) :
    Order.v895175 m →* Order.v895175 n :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private theorem w539080 {m n : ℕ} (f : Fin m → Order.v895175 n) (hf : ∀ i, f i * f i = 1)
    (i : Fin m) : w717276 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private theorem w213118 {m n : ℕ} (φ : Order.v895175 m →* Order.v895175 n) (l : List (Fin m)) :
    φ (v333374 l) = (l.map fun p => φ (gen p)).prod := by
  induction l with
  | nil => simp [v333374]
  | cons p l ih => rw [w121886, map_mul, ih]; simp

private theorem w146985 {n : ℕ} (w581550 : v092584) (g : Order.v895175 n) : ∃ l, v333374 l = g :=
  ((w581550 n g).exists).imp fun _ h => h.2

private theorem w140548 {e : Sym2 V} (he : e.IsDiag) : v256363.v388146 e = 1 := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    ext v
    simp [v256363.v388146]

private noncomputable def w641659 (j : Fin d ↪o Fin D) (p : Fin D) : Order.v895175 d :=
  ((partialInv j p).map gen).getD 1

private theorem w315690 (j : Fin d ↪o Fin D) (p : Fin D) : w641659 j p * w641659 j p = 1 := by
  unfold w641659
  cases partialInv j p <;> simp [w196855]

private theorem w472607 (j : Fin d ↪o Fin D) (l : List (Fin D)) :
    (l.map (w641659 j)).prod = v333374 (l.filterMap (partialInv j)) := by
  induction l with
  | nil => simp [v333374]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    unfold w641659
    rcases hp : partialInv j p with _ | i
    · rw [List.filterMap_cons_none hp]; simp
    · rw [List.filterMap_cons_some hp, w121886]; simp

private theorem w754379 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : w024565 j ε ε') (l : List (Fin D)) (v : V) :
    w649264 ε v (l.filterMap (partialInv j)) =
      ((w649264 ε' v l).1, (w649264 ε' v l).2.filterMap (partialInv j)) := by
  induction l generalizing v with
  | nil => simp [w649264]
  | cons p l ih =>
    rcases hp : partialInv j p with _ | i
    · have hpr : p ∉ Set.range j := by
        rintro ⟨i, rfl⟩
        rw [partialInv_left j.injective] at hp
        exact absurd hp (by simp)
      have w702202 := w140548 (h.2 p hpr)
      rw [List.filterMap_cons_none hp, ih]
      by_cases w573381 : v ∈ ε' p <;> simp [w649264, w573381, w702202, hp]
    · have hji : j i = p := (j.injective.isPartialInv i p).1 hp
      subst hji
      rw [List.filterMap_cons_some hp]
      have he := (h.1 i).1
      by_cases w573381 : v ∈ ε i
      · have hv' : v ∈ ε' (j i) := he ▸ w573381
        simp [w649264, w573381, he, ih, hp]
      · have hv' : v ∉ ε' (j i) := he ▸ w573381
        simp [w649264, w573381, hv', ih]

private theorem w438206 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : w024565 j ε ε') (l : List (Fin d)) (v : V) :
    w649264 ε' v (l.map j) = ((w649264 ε v l).1, (w649264 ε v l).2.map j) := by
  induction l generalizing v with
  | nil => simp [w649264]
  | cons i l ih =>
    have he := (h.1 i).1
    by_cases w573381 : v ∈ ε i
    · have hv' : v ∈ ε' (j i) := he ▸ w573381
      simp [w649264, w573381, he, ih]
    · have hv' : v ∉ ε' (j i) := he ▸ w573381
      simp [w649264, w573381, hv', ih]

private theorem w906265 (j : Fin d ↪o Fin D) (S : Finset (Fin D)) :
    ((List.finRange D).filter (· ∈ S)).filterMap (partialInv j) =
      (List.finRange d).filter (· ∈ ({i | j i ∈ S} : Finset (Fin d))) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · refine List.Pairwise.filterMap _ ?_ ((List.pairwise_lt_finRange D).filter _)
    intro p q hpq i hi i' hi'
    rw [← (j.injective.isPartialInv _ _).1 hi, ← (j.injective.isPartialInv _ _).1 hi'] at hpq
    exact j.lt_iff_lt.1 hpq
  · exact (List.pairwise_lt_finRange d).filter _
  · intro i
    simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨p, hp, hpi⟩
      exact (j.injective.isPartialInv _ _).1 hpi ▸ hp
    · intro hi
      exact ⟨j i, hi, partialInv_left j.injective i⟩

theorem w521179 : w268245 := by
  intro w395860 d D V _ _ j ε ε' h
  let π := w717276 (w641659 j) (w315690 j)
  let σ := w717276 (fun i => gen (j i)) fun i => w196855 (j i)
  have hπ : ∀ l, π (v333374 l) = v333374 (l.filterMap (partialInv j)) := by
    intro l
    rw [w213118, ← w472607]
    simp only [π, w539080]
  have hσ : ∀ l, σ (v333374 l) = v333374 (l.map j) := by
    intro l
    rw [w213118]
    simp only [σ, w539080, v333374, List.map_map]
    rfl
  have hw := w395860.w631696 (d := d) V ε
  have hw' := w395860.w631696 (d := D) V ε'
  refine ⟨π, σ, fun i => ⟨?_, ?_⟩, fun p hp => ?_, fun S => ?_, fun v => ⟨fun g => ?_, fun g => ?_⟩⟩
  · simp only [π, w539080, w641659, partialInv_left j.injective, Option.map_some, Option.getD_some]
  · simp only [σ, w539080]
  · have hn : partialInv j p = none := by
      rcases hq : partialInv j p with _ | i
      · rfl
      · exact absurd ⟨i, (j.injective.isPartialInv i p).1 hq⟩ hp
    simp only [π, w539080, w641659, hn, Option.map_none, Option.getD_none]
  · rw [v394181, v394181, hπ, w906265]
  · obtain ⟨l, rfl⟩ := w146985 w395860.normalForm g
    rw [hπ, ((hw v).1 _).1, ((hw v).1 _).2, ((hw' v).1 l).1, ((hw' v).1 l).2, hπ,
      w754379 j ε ε' h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, rfl⟩ := w146985 w395860.normalForm g
    rw [hσ, ((hw' v).1 _).1, ((hw' v).1 _).2, ((hw v).1 l).1, ((hw v).1 l).2, hσ,
      w438206 j ε ε' h]
    exact ⟨rfl, rfl⟩

end w439130.w705092.w494574.w459383
