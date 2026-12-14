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
    w553964 (M := M) (v747052.Sub.v361912 X) = ∑ j, w553964 (X j) := w476142 X

theorem w707609 (e : κ ≃ ι) (X : M.Sub κ) : w553964 (M := M) (X.v663963 (w996693 R e)) = w553964 X := by
  have hm : (X.v663963 (w996693 R e)).map (w996693 R e) = X := v747052.Sub.ext fun y => by
    rw [w708436]
    have he : (y ∘ e.symm) ∘ e = y := funext fun k => congrArg y (e.symm_apply_apply k)
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ w336600.1 hx, fun hy => ⟨_, w336600.2
        (by rw [he]; exact hy), he⟩⟩
  have hk : (⊥ : M.Sub κ).v663963 (w996693 R e) = ⊥ := v747052.Sub.ext fun x => by
    rw [w336600, v254729, v254729, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by subst h; rfl⟩
  rw [w361357 (w996693 R e) (X.v663963 (w996693 R e)), hm, hk, inf_bot_eq, w629957, add_zero]

namespace w392143
variable (C : M.w392143)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := v747052.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := v747052.Sub.pow ι (C.c j.succ)
theorem w361292 (j : Fin C.n) : C.low ι j ≤ C.up ι j := w671133 (C.anti j.castSucc_le_succ)

def v382616 (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem w576138 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.v382616 j S := le_sup_right
theorem w117285 (j : Fin C.n) (S : M.Sub ι) : C.v382616 j S ≤ C.up ι j := sup_le inf_le_right (C.w361292 j)
theorem w872841 (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.v382616 j S ≤ C.v382616 j S' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem w258452 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.v382616 j S = S := by rw [v382616, inf_eq_left.2 h', sup_eq_left.2 h]
theorem w096818 (j : Fin C.n) (S : M.Sub ι) : C.v382616 j (C.v382616 j S) = C.v382616 j S := C.w258452 (C.w576138 j S) (C.w117285 j S)
theorem w946685 {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.v382616 j S = C.up ι j := by rw [v382616, inf_eq_right.2 h, sup_eq_left.2 (C.w361292 j)]
theorem w328341 {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.v382616 j S = C.low ι j := by rw [v382616, sup_eq_right.2 (inf_le_left.trans h)]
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
theorem w576980 : Function.Surjective (C.v500975 ι) := fun y => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
  exact ⟨x, funext hx⟩
theorem w264926 (x : ι → C.v764731) (j : Fin C.n) : C.w683382 ι j x ∈ (C.up ι j).1 := v998217.2 fun i => v089462.1 (x i).2 j
theorem w503276 (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.w683382 ι j x = y j := ⟨fun i => ⟨fun p => y p.2 i, v089462.2 fun j => v998217.1 (hy j) i⟩, fun _ => rfl⟩
theorem w001036 (x x' : ι → C.v764731) :
    C.v500975 ι x = C.v500975 ι x' ↔ ∀ j, C.w683382 ι j x - C.w683382 ι j x' ∈ (C.low ι j).1 := by
  constructor
  · intro h j
    refine v998217.2 fun i => ?_
    have e : Submodule.Quotient.mk (p := (v747052.Sub.v361912 fun j : Fin C.n => C.c j.succ).1.comap
        (Submodule.subtype _))
      (x i) = Submodule.Quotient.mk (x' i) := congrFun h i
    have e' := (Submodule.Quotient.eq _).1 e
    exact v089462.1 e' j
  · intro h
    funext i
    exact (Submodule.Quotient.eq _).2 (v089462.2 fun j => v998217.1 (h j) i)
omit [Fintype κ] in
theorem w386374 (t : Matrix κ ι R) (x : ι → C.v764731) : C.v500975 κ (v089970 C.v764731 t x) = v089970 C.w779923.W t (C.v500975 ι x) := by
  funext k
  change Submodule.Quotient.mk (v089970 C.v764731 t x k) = ∑ i, t k i • Submodule.Quotient.mk (x i)
  rw [w830422, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]
omit [Fintype κ] in
theorem w101859 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.v764731) :
    C.w683382 κ j (v089970 C.v764731 t x) = v089970 M.W t (C.w683382 ι j x) := by
  funext k; simp [w683382, w830422, Finset.sum_apply]

def w372835 (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.w779923.W) :=
  (⨅ j, (C.v382616 j (S j)).1.comap (C.w683382 ι j)).map (C.v500975 ι)
theorem w159276 (S : Fin C.n → M.Sub ι) (x : ι → C.v764731) :
    C.v500975 ι x ∈ C.w372835 S ↔ ∀ j, C.w683382 ι j x ∈ (C.v382616 j (S j)).1 := by
  refine ⟨fun ⟨y, hy, e⟩ j => ?_, fun h => ⟨x, (Submodule.mem_iInf _).2 fun j =>
      Submodule.mem_comap.2 (h j), rfl⟩⟩
  have hy := Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hy j)
  have := (C.v382616 j (S j)).1.sub_mem hy (C.w576138 j (S j) ((C.w001036 y x).1 e j))
  simpa only [sub_sub_cancel] using this
def v498322 (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem w734143 (S : Fin C.n → M.Sub ι) : v747052.w542747 _ _ (C.w372835 S) =
    ((v747052.Sub.v361912 fun j => C.v382616 j (S j)).v663963 (w996693 R (C.v498322 ι))).1 := by
  ext x
  rw [w336600, v089462]
  constructor
  · rintro ⟨h, hx⟩ j
    exact (C.w159276 S fun i => ⟨_, h i⟩).1 hx j
  · intro h
    have hu : ∀ i, (fun k => x (i, k)) ∈ (v747052.Sub.v361912 fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      v089462.2 fun j => v998217.1 (C.w117285 j (S j) (h j)) i
    exact ⟨hu, (C.w159276 S fun i => ⟨_, hu i⟩).2 h⟩
theorem w043435 (S : Fin C.n → M.Sub ι) : C.w372835 S ∈ C.w779923.D ι := by
  have := ((v747052.Sub.v361912 fun j => C.v382616 j (S j)).v663963 (w996693 R (C.v498322 ι))).2
  rw [← C.w734143] at this
  exact this
def v205952 (S : Fin C.n → M.Sub ι) : C.w779923.Sub ι := ⟨C.w372835 S, C.w043435 S⟩
theorem v185704 {S : Fin C.n → M.Sub ι} {x : ι → C.v764731} :
    C.v500975 ι x ∈ (C.v205952 S).1 ↔ ∀ j, C.w683382 ι j x ∈ (C.v382616 j (S j)).1 := C.w159276 S x
theorem w325695 {A B : C.w779923.Sub ι} (h : ∀ x, C.v500975 ι x ∈ A.1 → C.v500975 ι x ∈ B.1) : A ≤ B := fun y hy => by
  obtain ⟨x, rfl⟩ := C.w576980 y
  exact h x hy
theorem w374412 {A B : C.w779923.Sub ι} (h : ∀ x, C.v500975 ι x ∈ A.1 ↔ C.v500975 ι x ∈ B.1) : A = B := le_antisymm (C.w325695 fun x => (h x).1) (C.w325695 fun x => (h x).2)

theorem w403093 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.v382616 j (S j) ≤ C.v382616 j (S' j)) :
    C.v205952 S ≤ C.v205952 S' := C.w325695 fun _ hx => C.v185704.2 fun j => h j (C.v185704.1 hx j)
theorem w841606 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.v382616 j (S j) = C.v382616 j (S' j)) :
    C.v205952 S = C.v205952 S' := le_antisymm (C.w403093 fun j => (h j).le) (C.w403093 fun j => (h j).ge)
theorem w517017 (S : Fin C.n → M.Sub ι) : C.v205952 (fun j => C.v382616 j (S j)) = C.v205952 S := C.w841606 fun j => C.w096818 j (S j)
theorem w670333 {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.v205952 S = ⊤ := top_le_iff.1 <| C.w325695 fun x _ => C.v185704.2 fun j => by
  rw [C.w946685 (h j)]; exact C.w264926 x j
theorem w061100 {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.v205952 S = ⊥ := le_bot_iff.1 <| C.w325695 fun x hx => by
  have e := (C.w001036 x 0).2 fun j => by
    rw [map_zero, sub_zero, ← C.w328341 (h j)]; exact C.v185704.1 hx j
  show C.v500975 ι x ∈ (⊥ : Submodule R _)
  rw [e, map_zero]; exact zero_mem _

private theorem w340480 (S : Fin C.n → M.Sub ι) :
    w961244.lift (C.v205952 S) = (v747052.Sub.v361912 fun j => C.v382616 j (S j)).v663963 (w996693 R (C.v498322 ι)) :=
  Subtype.ext (C.w734143 S)
private theorem w859884 (S : Fin C.n → M.Sub ι) :
    w553964 (M := M) (w961244.lift (C.v205952 S)) = ∑ j, w553964 (C.v382616 j (S j)) := by
  rw [C.w340480, w707609, w502092]

theorem w907942 (S : M.Sub ι) : C.w911254 ι S = C.v205952 fun _ => S := by
  refine w961244.v503235 ((v747052.Sub.ext fun x => ?_).trans (C.w340480 _).symm)
  rw [C.w463369, w336600, v089462]
  exact Iff.rfl

theorem w689100 (S : Fin C.n → M.Sub ι) :
    w553964 (M := C.w779923) (C.v205952 S) = ∑ j, (w553964 (C.v382616 j (S j)) - w553964 (C.low ι j)) := by
  have hl : ∀ j, C.v382616 j ⊥ = C.low ι j := fun j => C.w328341 bot_le
  have h0 : w553964 (M := M) (w961244.lift (⊥ : C.w779923.Sub ι)) = ∑ j, w553964 (C.low ι j) := by
    rw [← C.w061100 (S := fun _ => ⊥) fun _ => bot_le, C.w859884]; simp only [hl]
  have h1 : w553964 (M := C.w779923) (C.v205952 S) = (M.rel (w961244.lift (C.v205952 S)) (w961244.lift (⊥ : C.w779923.Sub
      ι))).toReal := by
    exact (w961244.w262762 (C.v205952 S)).trans
      (congrArg (fun X => (M.rel (w961244.lift (C.v205952 S)) X).toReal) w961244.v693254.symm)
  have e : w553964 (M := M) (w961244.lift (C.v205952 S)) =
      (M.rel (w961244.lift (C.v205952 S)) (w961244.lift (⊥ : C.w779923.Sub ι))).toReal + w553964 (M := M) (w961244.lift (⊥
          : C.w779923.Sub ι)) := by
    rw [w553964, w553964, M.rel_add bot_le (w961244.v391976.2 (bot_le : ⊥ ≤ C.v205952 S)),
      ENNReal.toReal_add (w306537 _ _) (w306537 _ _)]
  rw [Finset.sum_sub_distrib, ← C.w859884]; linarith

theorem v519519 (S S' : Fin C.n → M.Sub ι) :
    C.v205952 S ⊓ C.v205952 S' = C.v205952 fun j => C.v382616 j (S j) ⊓ C.v382616 j (S' j) := C.w374412 fun x => by
  rw [v105341, Submodule.mem_inf, C.v185704, C.v185704, C.v185704, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [C.w258452 (le_inf (C.w576138 j _) (C.w576138 j _)) (inf_le_left.trans
      (C.w117285 j _)),
    v105341, Submodule.mem_inf]

theorem v359667 (S S' : Fin C.n → M.Sub ι) :
    C.v205952 S ⊔ C.v205952 S' = C.v205952 fun j => C.v382616 j (S j) ⊔ C.v382616 j (S' j) := by
  have hc : ∀ j, C.v382616 j (C.v382616 j (S j) ⊔ C.v382616 j (S' j)) = C.v382616 j (S j) ⊔ C.v382616 j (S'
      j) := fun j =>
    C.w258452 (le_sup_of_le_left (C.w576138 j _)) (sup_le (C.w117285 j _)
        (C.w117285 j _))
  refine le_antisymm (sup_le (C.w403093 fun j => ?_) (C.w403093 fun j => ?_)) (C.w325695
      fun x hx => ?_)
  · rw [hc]; exact le_sup_left
  · rw [hc]; exact le_sup_right
  have hx' : ∀ j, C.w683382 ι j x ∈ (C.v382616 j (S j)).1 ⊔ (C.v382616 j (S' j)).1 := fun j => by
    rw [← v836936, ← hc]; exact C.v185704.1 hx j
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (hx' j)
  obtain ⟨y, hy⟩ := C.w503276 a fun j => C.w117285 j _ (ha j)
  obtain ⟨z, hz⟩ := C.w503276 b fun j => C.w117285 j _ (hb j)
  have : C.v500975 ι x = C.v500975 ι (y + z) := (C.w001036 _ _).2 fun j => by
    rw [map_add, hy, hz, e, sub_self]; exact zero_mem _
  rw [this, map_add, v836936]
  exact Submodule.add_mem_sup (C.v185704.2 fun j => by rw [hy]; exact ha j)
    (C.v185704.2 fun j => by rw [hz]; exact hb j)

theorem w263249 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.v205952 S).map t = C.v205952 fun j => (S j ⊓ C.up ι j).map t := by
  have hc : ∀ j, C.v382616 j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι
      j).map t ⊔ C.low κ j := fun j => by
    rw [v382616, inf_eq_left.2 ((v146988 t inf_le_right).trans (w458927 t _))]
  refine C.w374412 fun y => ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨x, rfl⟩ := C.w576980 z
    rw [← C.w386374, C.w001036] at e
    refine C.v185704.2 fun j => ?_
    rw [hc]
    have le : (C.v382616 j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [v382616, v747052.Sub.v732127]; exact sup_le_sup_left (w458927 t _) _
    have h1 : C.w683382 κ j (v089970 C.v764731 t x) ∈ ((S j ⊓ C.up ι j).map t ⊔ C.low κ j).1 := by
      rw [C.w101859]; exact le ⟨_, C.v185704.1 hz j, rfl⟩
    have := Submodule.sub_mem _ h1 ((le_sup_right : C.low κ j ≤ _) (e j))
    simpa only [sub_sub_cancel] using this
  · have hy' : ∀ j, C.w683382 κ j y ∈ ((S j ⊓ C.up ι j).map t).1 ⊔ (C.low κ j).1 := fun j => by
      rw [← v836936, ← hc]; exact C.v185704.1 hy j
    choose a ha b hb e using fun j => Submodule.mem_sup.1 (hy' j)
    choose w hw w784294 using fun j => Submodule.mem_map.1 (ha j)
    obtain ⟨x, hx⟩ := C.w503276 w fun j => (inf_le_right : S j ⊓ C.up ι j ≤ _) (hw j)
    refine ⟨C.v500975 ι x, C.v185704.2 fun j => ?_, ?_⟩
    · rw [hx]; exact (le_sup_left : S j ⊓ C.up ι j ≤ C.v382616 j (S j)) (hw j)
    · rw [← C.w386374, C.w001036]; intro j
      rw [C.w101859, hx, w784294, ← e, sub_add_cancel_left]; exact neg_mem (hb j)

theorem w613775 (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.v205952 S).v663963 t = C.v205952 fun j => (C.v382616 j (S j)).v663963 t := by
  have hc : ∀ j, C.v382616 j ((C.v382616 j (S j)).v663963 t) = (C.v382616 j (S
      j)).v663963 t ⊓ C.up ι j := fun j =>
    sup_eq_left.2 (le_inf (w122697.1 ((w458927 t _).trans (C.w576138 j _))) (C.w361292
        j))
  refine C.w374412 fun x => ?_
  rw [v205885, ← C.w386374, C.v185704, C.v185704]
  refine forall_congr' fun j => ?_
  rw [hc, v105341, Submodule.mem_inf, C.w101859]
  exact ⟨fun h => ⟨h, C.w264926 x j⟩, fun h => h.1⟩

theorem w993810 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.v382616 j (S.w530411 T) = (C.v382616 j S).w530411 (C.v382616 j T) := by
  simp only [v382616, up, low, v747052.Sub.w016701, v747052.Sub.w353628, v747052.Sub.w264073]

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
    exact and_congr (C.v185704 (x := fun i => x (.inl i))).symm (C.v185704 (x := fun i => x
        (.inr i))).symm

theorem w611596 (S : M.Sub ι) : w553964 (M := C.w779923) (C.w911254 ι S) = w553964 S := (C.w473766 ι).choose_spec.1 S
theorem w619036 : C.w911254 ι ⊤ = ⊤ := (C.w473766 ι).choose_spec.2.1
theorem w868912 : C.w911254 ι ⊥ = ⊥ := by rw [w907942]; exact C.w061100 fun _ => bot_le
theorem w432600 : C.w779923.v296260 = M.v296260 := by
  show w553964 (⊤ : C.w779923.Sub Unit) = w553964 (⊤ : M.Sub Unit)
  rw [← C.w619036, C.w611596]

end w392143
end w322504
end w357961
