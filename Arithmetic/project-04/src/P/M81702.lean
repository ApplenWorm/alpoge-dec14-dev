module

public import P.M24813
public import P.M19577

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w502092 {J : Type} [Fintype J] (X : J → M.Sub ι) :
    w553964 (M := M) (v747052.Sub.v361912 X) = ∑ j, w553964 (X j) := by
  classical
  have key : ∀ s : Finset J, w553964 (M := M) (v747052.Sub.v361912 fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, w553964 (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w629957]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, w361357 (w996693 R fun i => (i, j))]
      congr 2
      · refine w998530 fun y => ?_
        simp only [w708436, v089462]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine w998530 fun x => ?_
        simp only [v695908, v089462, w336600, v860310]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, v860310] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem w707609 (e : κ ≃ ι) (X : M.Sub κ) : w553964 (M := M) (X.v663963 (w996693 R e)) = w553964 X := by
  rw [w361357 (w996693 R e)]
  have h₁ : (X.v663963 (w996693 R e)).map (w996693 R e) = X := w998530 fun y => by
    simp only [w708436, w336600]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.v663963 (w996693 R e) ⊓ v747052.Sub.v663963 (w996693 R e) ⊥ = ⊥ := bot_unique fun x hx => v860310.2 <| by
    have : x ∘ e = 0 := v860310.1 (w336600.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, w629957, add_zero]

namespace w392143
variable (C : M.w392143)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := v747052.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := v747052.Sub.pow ι (C.c j.succ)
theorem w361292 (j : Fin C.n) : C.low ι j ≤ C.up ι j := w671133 (C.anti j.castSucc_lt_succ.le)

def v382616 (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem w576138 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.v382616 j S := le_sup_right
theorem w117285 (j : Fin C.n) (S : M.Sub ι) : C.v382616 j S ≤ C.up ι j := sup_le inf_le_right (C.w361292 j)
theorem w872841 (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.v382616 j S ≤ C.v382616 j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem w258452 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.v382616 j S = S := by
  rw [v382616, inf_eq_left.2 h', sup_eq_left.2 h]
theorem w096818 (j : Fin C.n) (S : M.Sub ι) : C.v382616 j (C.v382616 j S) = C.v382616 j S :=
  C.w258452 (C.w576138 j S) (C.w117285 j S)
theorem w946685 {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.v382616 j S = C.up ι j := by
  rw [v382616, inf_eq_right.2 h, sup_eq_left.2 (C.w361292 j)]
theorem w328341 {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.v382616 j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
theorem w570403 (j : Fin C.n) (S : M.Sub ι) :
    w553964 (C.v382616 j S) - w553964 (C.low ι j) = w553964 (S ⊓ C.up ι j) - w553964 (S ⊓ C.low ι j) := by
  have := w863387 (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.w361292 j)] at this
  rw [v382616]; linarith

abbrev v764731 : Type u := (v747052.Sub.v361912 fun j : Fin C.n => C.c j.castSucc).1
def v500975 (ι : Type) : (ι → C.v764731) →ₗ[R] (ι → C.w779923.W) :=
  LinearMap.compLeft ((v747052.Sub.v361912 fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def w683382 (ι : Type) (j : Fin C.n) : (ι → C.v764731) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem w576980 : Function.Surjective (C.v500975 ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem w264926 (x : ι → C.v764731) (j : Fin C.n) : C.w683382 ι j x ∈ (C.up ι j).1 :=
  v998217.2 fun i => v089462.1 (x i).2 j
theorem w503276 (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.w683382 ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, v089462.2 fun j => v998217.1 (hy j) i⟩, fun _ => rfl⟩
theorem w001036 (x x' : ι → C.v764731) :
    C.v500975 ι x = C.v500975 ι x' ↔ ∀ j, C.w683382 ι j x - C.w683382 ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, v998217]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact v089462
omit [Fintype κ] in
theorem w386374 (t : Matrix κ ι R) (x : ι → C.v764731) : C.v500975 κ (v089970 C.v764731 t x) = v089970 C.w779923.W t (C.v500975 ι x) := by
  funext k
  simp only [w830422]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem w101859 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.v764731) :
    C.w683382 κ j (v089970 C.v764731 t x) = v089970 M.W t (C.w683382 ι j x) := by
  funext k
  simp [w683382, w830422]

def w372835 (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.w779923.W) :=
  (⨅ j, (C.v382616 j (S j)).1.comap (C.w683382 ι j)).map (C.v500975 ι)
theorem w159276 (S : Fin C.n → M.Sub ι) (x : ι → C.v764731) :
    C.v500975 ι x ∈ C.w372835 S ↔ ∀ j, C.w683382 ι j x ∈ (C.v382616 j (S j)).1 := by
  simp only [w372835, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.w576138 j (S j) ((C.w001036 x' x).1 e j))
def v498322 (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem w734143 (S : Fin C.n → M.Sub ι) : v747052.w542747 _ _ (C.w372835 S) =
    ((v747052.Sub.v361912 fun j => C.v382616 j (S j)).v663963 (w996693 R (C.v498322 ι))).1 := by
  ext x
  rw [w336600, v089462]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.w159276 S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (v747052.Sub.v361912 fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      v089462.2 fun j => v998217.1 (C.w117285 j _ (hx j)) i
    exact ⟨h, (C.w159276 S fun i => ⟨_, h i⟩).2 hx⟩
theorem w043435 (S : Fin C.n → M.Sub ι) : C.w372835 S ∈ C.w779923.D ι := by
  change v747052.w542747 _ _ (C.w372835 S) ∈ M.D _
  rw [w734143]
  exact Subtype.property _
def v205952 (S : Fin C.n → M.Sub ι) : C.w779923.Sub ι := ⟨C.w372835 S, C.w043435 S⟩
theorem v185704 {S : Fin C.n → M.Sub ι} {x : ι → C.v764731} :
    C.v500975 ι x ∈ (C.v205952 S).1 ↔ ∀ j, C.w683382 ι j x ∈ (C.v382616 j (S j)).1 := C.w159276 S x
theorem w325695 {A B : C.w779923.Sub ι} (h : ∀ x, C.v500975 ι x ∈ A.1 → C.v500975 ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.w576980 z
  exact h x hz
theorem w374412 {A B : C.w779923.Sub ι} (h : ∀ x, C.v500975 ι x ∈ A.1 ↔ C.v500975 ι x ∈ B.1) : A = B :=
  le_antisymm (C.w325695 fun x => (h x).1) (C.w325695 fun x => (h x).2)

theorem w403093 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.v382616 j (S j) ≤ C.v382616 j (S' j)) :
    C.v205952 S ≤ C.v205952 S' := C.w325695 fun _ hx => C.v185704.2 fun j => h j (C.v185704.1 hx j)
theorem w841606 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.v382616 j (S j) = C.v382616 j (S' j)) :
    C.v205952 S = C.v205952 S' := le_antisymm (C.w403093 fun j => (h j).le) (C.w403093 fun j => (h j).ge)
theorem w517017 (S : Fin C.n → M.Sub ι) : C.v205952 (fun j => C.v382616 j (S j)) = C.v205952 S :=
  C.w841606 fun j => C.w096818 j _
theorem w670333 {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.v205952 S = ⊤ :=
  top_unique (C.w325695 fun x _ => C.v185704.2 fun j => C.w946685 (h j) ▸ C.w264926 x j)
theorem w061100 {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.v205952 S = ⊥ :=
  bot_unique (C.w325695 fun x hx => v860310.2 <| by
    rw [← (C.v500975 ι).map_zero, w001036]
    intro j
    simpa [C.w328341 (h j)] using C.v185704.1 hx j)

theorem w907942 (S : M.Sub ι) : C.w911254 ι S = C.v205952 fun _ => S := C.w374412 fun x => by
  have h := (C.w473766 ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [v185704]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem w689100 (S : Fin C.n → M.Sub ι) :
    w553964 (M := C.w779923) (C.v205952 S) = ∑ j, (w553964 (C.v382616 j (S j)) - w553964 (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨v747052.w542747 _ _ (C.v205952 T).1, (C.v205952 T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (v747052.Sub.v361912 fun j => C.v382616 j (T j)).v663963 (w996693 R (C.v498322 ι)) := fun T => Subtype.ext (C.w734143 T)
  rw [w553964, ← C.w061100 (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨v747052.w542747 _ _ (C.v205952 S).1, (C.v205952 S).2⟩
    ⟨v747052.w542747 _ _ (C.v205952 (C.low ι)).1, (C.v205952 (C.low ι)).2⟩).toReal = _
  simp only [e, C.w328341 le_rfl]
  rw [w462199 (v698166 _ (v571246 fun j => C.w576138 j _)), w707609, w707609,
    w502092, w502092, Finset.sum_sub_distrib]

theorem v519519 (S S' : Fin C.n → M.Sub ι) :
    C.v205952 S ⊓ C.v205952 S' = C.v205952 fun j => C.v382616 j (S j) ⊓ C.v382616 j (S' j) := C.w374412 fun x => by
  have e : ∀ j, C.v382616 j (C.v382616 j (S j) ⊓ C.v382616 j (S' j)) = C.v382616 j (S j) ⊓ C.v382616 j (S' j) := fun j =>
    C.w258452 (le_inf (C.w576138 _ _) (C.w576138 _ _)) (inf_le_left.trans (C.w117285 _ _))
  simp only [v695908, v185704, e, forall_and]

theorem v359667 (S S' : Fin C.n → M.Sub ι) :
    C.v205952 S ⊔ C.v205952 S' = C.v205952 fun j => C.v382616 j (S j) ⊔ C.v382616 j (S' j) := by
  have e : ∀ j, C.v382616 j (C.v382616 j (S j) ⊔ C.v382616 j (S' j)) = C.v382616 j (S j) ⊔ C.v382616 j (S' j) := fun j =>
    C.w258452 ((C.w576138 _ _).trans le_sup_left) (sup_le (C.w117285 _ _) (C.w117285 _ _))
  refine le_antisymm (sup_le (C.w403093 fun j => (e j).symm ▸ le_sup_left)
    (C.w403093 fun j => (e j).symm ▸ le_sup_right)) (C.w325695 fun x hx => ?_)
  simp only [v185704, e, v041526] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.w503276 y fun j => C.w117285 j _ (hy j)
  refine v041526.2 ⟨C.v500975 ι y', C.v185704.2 fun j => hy' j ▸ hy j, C.v500975 ι (x - y'), C.v185704.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem w263249 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.v205952 S).map t = C.v205952 fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.v382616 j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [v382616, inf_eq_left.2 ((v146988 t inf_le_right).trans (w458927 t _))]
  refine le_antisymm (w122697.2 (C.w325695 fun x hx => ?_)) (C.w325695 fun x hx => ?_)
  · rw [v205885, ← w386374, v185704]
    intro j
    have : (C.v382616 j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [v382616, v747052.Sub.v732127]
      exact sup_le_sup_left (w458927 t _) _
    rw [w101859, e]
    exact this ⟨_, C.v185704.1 hx j, rfl⟩
  · simp only [v185704, e, v041526, v501117] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.w503276 w fun j => (hw j).2
    refine ⟨C.v500975 ι w', C.v185704.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.v382616 j (S j)) (hw j), ?_⟩
    rw [← w386374, eq_comm, w001036]
    intro j
    rw [w101859, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem w613775 (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.v205952 S).v663963 t = C.v205952 fun j => (C.v382616 j (S j)).v663963 t := C.w374412 fun x => by
  rw [v205885, ← w386374, v185704, v185704]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.v382616 j (S j)).v663963 t := w122697.1 ((w458927 t _).trans (C.w576138 j _))
  have e : C.v382616 j ((C.v382616 j (S j)).v663963 t) = (C.v382616 j (S j)).v663963 t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.w361292 j))
  rw [w101859, e]
  exact ⟨fun h => ⟨h, C.w264926 x j⟩, fun h => h.1⟩

theorem w993810 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.v382616 j (S.w530411 T) = (C.v382616 j S).w530411 (C.v382616 j T) := by
  simp only [v382616, up, low, w016701, w353628, w264073]

def w187784 : w976979 M C.w779923 where
  w779923 ι _ := C.w911254 ι
  w554937 ι _ := (C.w473766 ι).choose_spec.1
  w572680 ι _ := (C.w473766 ι).choose_spec.2.1
  map_le t A := by
    rw [w907942, w907942, w263249]
    exact C.w403093 fun j => C.w872841 j (v146988 t inf_le_left)
  le_comap t B := by
    rw [w907942, w907942, w613775]
    refine C.w403093 fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (w122697.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((v146988 t inf_le_left).trans (v142627 t B))
      ((v146988 t inf_le_right).trans (w458927 t _)))
  w718561 A B := C.w374412 fun x => by
    rw [w907942, w907942, w907942, w509559, v185704]
    simp only [w993810, w509559, forall_and]
    exact and_congr (C.v185704 (x := fun i => x (.inl i))).symm (C.v185704 (x := fun i => x (.inr i))).symm

theorem w611596 (S : M.Sub ι) : w553964 (M := C.w779923) (C.w911254 ι S) = w553964 S := (C.w473766 ι).choose_spec.1 S
theorem w619036 : C.w911254 ι ⊤ = ⊤ := (C.w473766 ι).choose_spec.2.1
theorem w868912 : C.w911254 ι ⊥ = ⊥ := by rw [w907942]; exact C.w061100 fun _ => bot_le
theorem w432600 : C.w779923.v296260 = M.v296260 := by rw [v296260, ← w619036, w611596, v296260]

end w392143
end w322504
end w357961
