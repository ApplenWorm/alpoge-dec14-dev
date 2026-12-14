import Mathlib
import R.M43716
import R.M66304
import R.M73645
import R.M97060
import R.M29553
import R.M88987
import R.M49967
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w885447 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) :
    ((D.comap π).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  simp

theorem w746250 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ((w138317 π Z D).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  refine subset_trans ?_ (w885447 π D)
  intro x hx
  have h1 : w787969 (w138317 π Z D) x ≠ ⊤ :=
    (w784718 (w138317 π Z D) x).mp hx
  have h2 : w787969 (D.comap π) x ≤ w787969 (w138317 π Z D) x :=
    w249284 (w828430 π Z D) x
  have h3 : w787969 (D.comap π) x ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff] at h2
    exact h1 h2
  exact (w784718 (D.comap π) x).mpr h3

section Base

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

@[simp]
theorem w624375.w255930 {U : X.Opens} {n : ℕ} (c : w624375 p U n)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.v243971 hVU).map = X.homOfLE hVU ≫ c.map :=
  c.v720014 hVU

theorem w624375.w447795 {U : X.Opens} {n : ℕ} (c : w624375 p U n)
    {V : X.Opens} (hVU : V ≤ U) (S : Finset (Fin n)) :
    (c.v243971 hVU).w230504 S = (c.w230504 S).comap (X.homOfLE hVU) := by
  rw [w624375.w165618, w624375.w165618, c.v720014 hVU]
  simp only [Scheme.IdealSheafData.comap_comp]

private theorem w913382.{v} {α : Type v} (L₂ : List α) :
    ∀ (L₁ : List α) (i : ℕ), (L₁ ++ L₂)[L₁.length + i]? = L₂[i]? := by
  intro L₁
  induction L₁ with
  | nil => intro i; simp
  | cons b L ih =>
      intro i
      have hlen : (b :: L).length + i = (L.length + i) + 1 := by
        simp only [List.length_cons]; omega
      rw [List.cons_append, hlen, List.getElem?_cons_succ]
      exact ih i

private theorem w570420.{v} {α : Type v} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < L₂.length) (hi' : L₁.length + i < (L₁ ++ L₂).length) :
    (L₁ ++ L₂)[L₁.length + i]'hi' = L₂[i]'hi := by
  have h1 := w913382 L₂ L₁ i
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1

theorem w537593.w657660 {Z : X.IdealSheafData} {L₁ L₂ : List X.IdealSheafData}
    (h : w537593 p Z (L₁ ++ L₂)) : w537593 p Z L₂ := by
  refine w954014 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, w512847⟩ := h.w196662 hx
  refine ⟨U, hxU, m, c, fun i => a (L₁.length + i), S, ?_, ?_, ?_, w512847⟩
  · intro i hi j hj t hti w271128
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have hj' : L₁.length + j < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have heq := hinj _ hi' _ hj' t hti w271128
    omega
  · intro i hi hni
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hnone _ hi' hni
    rwa [w570420 L₁ L₂ i hi hi'] at h2
  · intro i hi t hti
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hsome _ hi' t hti
    rwa [w570420 L₁ L₂ i hi hi'] at h2

private theorem w519445 {Z : X.IdealSheafData}
    {M : List X.IdealSheafData} (h : w537593 p Z M) {D : X.IdealSheafData}
    (hD : (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    w537593 p Z (D :: M) := by
  refine w954014 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := h.w196662 hx
  have hxD : x ∉ (D.support : Set ↥X) := by
    intro hxD
    have hmem : x ∈ (D.support : Set ↥X) ∩ (Z.support : Set ↥X) := ⟨hxD, hx⟩
    rw [hD] at hmem
    exact hmem
  obtain ⟨V, hVU, hxV, w415589⟩ :
      ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ ∀ y : ↥X, y ∈ V → y ∉ D.support := by
    refine ⟨⟨(U : Set ↥X) ∩ ((D.support : Set ↥X))ᶜ,
        U.2.inter D.support.2.isOpen_compl⟩, ?_, ⟨hxU, hxD⟩, ?_⟩
    · intro y hy
      exact hy.1
    · intro y hy
      exact hy.2
  refine ⟨V, hxV, m, c.v243971 hVU, fun i => if i = 0 then none else a (i - 1), S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti w271128
    cases i with
    | zero => simp at hti
    | succ i' =>
      cases j with
      | zero => simp at w271128
      | succ j' =>
        have hi' : i' < M.length := by
          simp only [List.length_cons] at hi
          omega
        have hj' : j' < M.length := by
          simp only [List.length_cons] at hj
          omega
        have w829122 : a i' = some t := by simpa using hti
        have w062661 : a j' = some t := by simpa using w271128
        have heq := hinj i' hi' j' hj' t w829122 w062661
        omega
  · intro i hi hni
    cases i with
    | zero =>
      refine (w914894 _ V).mpr ?_
      intro y hy
      exact w415589 y hy
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = none := by simpa using hni
      have key : w360251 (M[i']'hi') U = ⊤ := hnone i' hi' ha
      show w360251 (M[i']'hi') V = ⊤
      rw [w125619 _ hVU, key]
      simp
  · intro i hi t hti
    cases i with
    | zero => simp at hti
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = some t := by simpa using hti
      have key : w360251 (M[i']'hi') U = c.w230504 {t} := hsome i' hi' t ha
      show w360251 (M[i']'hi') V = (c.v243971 hVU).w230504 {t}
      rw [w125619 _ hVU, key, w624375.w447795]
  · rw [w125619 _ hVU, hZU, w624375.w447795]

theorem w537593.w105388 {Z : X.IdealSheafData} {N : List X.IdealSheafData}
    (h : w537593 p Z N) {L : List X.IdealSheafData}
    (hL : ∀ D ∈ L, (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    w537593 p Z (L ++ N) := by
  revert hL
  induction L with
  | nil =>
      intro _
      exact h
  | cons D L ih =>
      intro hL
      exact w519445
        (ih fun E hE => hL E (List.mem_cons.mpr (Or.inr hE)))
        (hL D (List.mem_cons.mpr (Or.inl rfl)))

end Base

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem v187345 (u : w519411 p I m E) (t : ℕ) (ht : t ≤ u.length) :
    (u.boundary t).length = E.length + t := by
  revert ht
  induction t with
  | zero =>
      intro _
      simp [u.boundary_zero]
  | succ j ih =>
      intro ht
      have hj : j < u.length := ht
      rw [u.w014886 j hj, List.length_append, List.length_map, ih (le_of_lt hj)]
      simp only [List.length_cons, List.length_nil]
      omega

theorem w882035 (u : w519411 p I m E) {t : ℕ} (ht : t ≤ u.length)
    {i : ℕ} (hi : i < E.length) : i < (u.boundary t).length := by
  rw [u.v187345 t ht]
  omega

theorem w106787 (u : w519411 p I m E) {t : ℕ} (ht : t < u.length)
    (n : ℕ) (hn : n ≤ (u.boundary t).length) :
    (u.boundary (t + 1)).drop n =
      ((u.boundary t).drop n).map (w138317 (u.map t) (u.center t)) ++
        [w642662 (u.map t) (u.center t)] := by
  have hlen : n ≤ ((u.boundary t).map (w138317 (u.map t) (u.center t))).length := by
    rw [List.length_map]
    exact hn
  rw [u.w014886 t ht, List.drop_append_of_le_length hlen, ← List.map_drop]

theorem w469671 (u : w519411 p I m E)
    (hN : ∀ i ≤ u.length, IsLocallyNoetherian (u.obj i)) {t : ℕ} (ht : t < u.length) :
    ⇑(u.map t) ⁻¹' (⋃ D ∈ u.boundary t, (D.support : Set ↥(u.obj t))) ⊆
      ⋃ D ∈ u.boundary (t + 1), (D.support : Set ↥(u.obj (t + 1))) := by
  have w854536 : IsLocallyNoetherian (u.obj (t + 1)) := hN (t + 1) ht
  intro x hx
  obtain ⟨D, hD, w102005⟩ := Set.mem_iUnion₂.mp (Set.mem_preimage.mp hx)
  have hxD : ⇑(u.map t) x ∈ ((D.support : Set ↥(u.obj t))) := w102005
  by_cases hc : ⇑(u.map t) x ∈ ((u.center t).support : Set ↥(u.obj t))
  · have hmem : w642662 (u.map t) (u.center t) ∈ u.boundary (t + 1) := by
      rw [u.w014886 t ht, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)
    have h2 : x ∈ ((w642662 (u.map t) (u.center t)).support : Set ↥(u.obj (t + 1))) := by
      rw [w319826]
      have w214820 : ((((u.center t).comap (u.map t)).support) : Set ↥(u.obj (t + 1)))
          = ⇑(u.map t) ⁻¹' ((u.center t).support : Set ↥(u.obj t)) := by
        simp
      rw [w214820]
      exact hc
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩
  · have hmem : w138317 (u.map t) (u.center t) D ∈ u.boundary (t + 1) := by
      rw [u.w014886 t ht, List.mem_append]
      refine Or.inl ?_
      rw [List.mem_map]
      exact ⟨D, hD, rfl⟩
    have h2 : x ∈ ((w138317 (u.map t) (u.center t) D).support : Set ↥(u.obj (t + 1))) := by
      rw [w805578 (u.map t) (u.center t) D]
      exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hxD hc))
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩

private theorem w626114 {Y Y' : Scheme.{u}} {π : Y' ⟶ Y}
    {Z : Y.IdealSheafData} (h : w718279 π Z) (n : ℕ) {A B : Y'.IdealSheafData}
    (e : w642662 π Z ^ n * A = w642662 π Z ^ n * B) : A = B := by
  rw [w319826] at e
  exact w919331 h.1 n e

private theorem w371424 (u : w519411 p I m E) (i : ℕ) :
    u.proj i = u.tow389887.proj i := by
  induction i with
  | zero => rw [u.proj_zero, w389887.v161519]
  | succ j ih => rw [u.w375097 j, w389887.w375097, ih]

private theorem w686529 (u : w519411 p I m E) :
    ∀ i, i ≤ u.length → u.tow389887.w512112 E i = u.boundary i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [w389887.w388749, u.boundary_zero]
  | succ j ih =>
      intro hj
      have w350317 : j < u.length := hj
      rw [w389887.w107889, ih (le_of_lt w350317), u.w014886 j w350317]

private theorem w552358 (u : w519411 p I m E) :
    ∀ i, i ≤ u.length → u.tow389887.w152738 I m i = u.ideal i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [w389887.w987355, u.w263128]
  | succ j ih =>
      intro hj
      have w350317 : j < u.length := hj
      have w213212 : u.tow389887.w152738 I m j = u.ideal j := ih (le_of_lt w350317)
      have hex : ∃ B : (u.obj (j + 1)).IdealSheafData,
          w642662 (u.map j) (u.center j) ^ m * B =
            (u.tow389887.w152738 I m j).comap (u.map j) := by
        refine ⟨u.ideal (j + 1), ?_⟩
        rw [w213212]
        exact u.w723795 j w350317
      have key := u.tow389887.w212573 I m j hex
      refine w626114 (u.w422292 j w350317) m ?_
      rw [key, w213212]
      exact (u.w723795 j w350317).symm

theorem w729752 (u : w519411 p I m E) : u.tow389887.w817765 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨u.ideal (i + 1), ?_⟩
    rw [w552358 u i (le_of_lt hi)]
    exact u.w723795 i hi
  · intro i hi
    rw [w552358 u i (le_of_lt hi)]
    exact u.w425098 i hi
  · intro i hi
    have h := u.w402044 i hi
    rwa [w371424 u i] at h
  · intro i hi
    have h := u.w164846 i hi
    rwa [w371424 u i, ← w686529 u i (le_of_lt hi)] at h

private theorem w729385.{v, w} {α : Type v} {β : Type w} (f : α → β) (T : List β) :
    ∀ (L : List α) (i : ℕ), i < L.length → (List.map f L ++ T)[i]? = Option.map f (L[i]?) := by
  intro L
  induction L with
  | nil =>
      intro i hi
      simp at hi
  | cons a L ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < L.length := by
            simp only [List.length_cons] at hi
            omega
          simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ]
          exact ih j hj

private theorem w036656.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (L : List α) (T : List β) (i : ℕ) (hi : i < L.length)
    (hi' : i < (List.map f L ++ T).length) :
    (List.map f L ++ T)[i]'hi' = f (L[i]'hi) := by
  have h := w729385 f T L i hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h
  simpa using h

theorem w658467 (u : w519411 p I m E)
    (hdesc : ∀ t < u.length,
      w185976 (u.ideal (t + 1)) m ⊆ ⇑(u.map t) ⁻¹' w185976 (u.ideal t) m)
    {i : ℕ} (hi : i < E.length) {r : ℕ} (hr : r ≤ u.length)
    (hsep : w185976 (u.ideal r) m ∩
        ((((u.boundary r)[i]'(u.w882035 hr hi)).support :
          Set ↥(u.obj r))) = ∅) :
    ∀ t, r ≤ t → ∀ ht : t ≤ u.length,
      w185976 (u.ideal t) m ∩
        ((((u.boundary t)[i]'(u.w882035 ht hi)).support :
          Set ↥(u.obj t))) = ∅ := by
  intro t w098450
  induction t, w098450 using Nat.le_induction with
  | base =>
      intro ht
      exact hsep
  | succ t w098450 ih =>
      intro ht
      have w714513 : t < u.length := ht
      have ihy := ih (le_of_lt w714513)
      have hxl : i < (u.boundary t).length :=
        u.w882035 (le_of_lt w714513) hi
      have w369614 : i < (List.map (w138317 (u.map t) (u.center t)) (u.boundary t)
          ++ [w642662 (u.map t) (u.center t)]).length := by
        rw [List.length_append, List.length_map]
        omega
      have w155652 : (u.boundary (t + 1))[i]'(u.w882035 ht hi)
          = w138317 (u.map t) (u.center t) ((u.boundary t)[i]'hxl) := by
        refine Eq.trans (List.getElem_of_eq (u.w014886 t w714513)
          (u.w882035 ht hi)) ?_
        exact w036656 (w138317 (u.map t) (u.center t))
          (u.boundary t) [w642662 (u.map t) (u.center t)] i hxl w369614
      refine Set.eq_empty_of_subset_empty ?_
      rintro x ⟨hx1, hx2⟩
      rw [w155652] at hx2
      have w132172 : ⇑(u.map t) x ∈ w185976 (u.ideal t) m :=
        Set.mem_preimage.mp (hdesc t w714513 hx1)
      have w108158 : ⇑(u.map t) x ∈ ((((u.boundary t)[i]'hxl).support : Set ↥(u.obj t))) :=
        Set.mem_preimage.mp
          (w746250 (u.map t) (u.center t)
            ((u.boundary t)[i]'hxl) hx2)
      have hfalse : (⇑(u.map t) x) ∈ (∅ : Set ↥(u.obj t)) := by
        rw [← ihy]
        exact Set.mem_inter w132172 w108158
      simp at hfalse

end w519411

end w947660

end
