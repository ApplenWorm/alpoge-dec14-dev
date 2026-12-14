import Mathlib
import P.M33870

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

private def w147150 (ι : Type*) (v : ι → ZMod 2) : ι → ℤˣ := fun i => if v i = 0 then 1 else -1

private def w344779 (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private noncomputable def w107972 (z : ℂ) : ZMod 2 := if z = 1 then 0 else 1

private theorem w553700 (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem w436866 (a b : ZMod 2) : w344779 (a + b) = w344779 a * w344779 b := by
  rcases w553700 a with rfl | rfl <;> rcases w553700 b with rfl | rfl <;>
    simp [w344779]
  all_goals decide

private theorem w614723 (ι : Type*) (s : Finset ι) (t : ι → ZMod 2) :
    w344779 (∑ i ∈ s, t i) = ∏ i ∈ s, w344779 (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w344779]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, w436866, ih]

private theorem w429022 (ι : Type*) (v w : ι → ZMod 2) :
    w147150 ι (v + w) = w147150 ι v * w147150 ι w := by
  funext i
  simp only [w147150, Pi.add_apply, Pi.mul_apply]
  have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  exact key _ _

private theorem w054609 (ι : Type*) : w147150 ι 0 = 1 := by
  funext i
  simp [w147150]

private theorem w777950 (z : ℂ) (hz : z = 1 ∨ z = -1) : w344779 (w107972 z) = z := by
  rcases hz with rfl | rfl
  · simp [w344779, w107972]
  · have : (-1 : ℂ) ≠ 1 := by norm_num
    simp [w344779, w107972, this]

private theorem w246022 (a b : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    w107972 (a * b) = w107972 a + w107972 b := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [w107972, h1]
  all_goals decide

private theorem w822662 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) :
    (f x : ℂ) = 1 ∨ (f x : ℂ) = -1 := by
  have hx : x * x = 1 := Subtype.ext (funext fun i => Int.units_mul_self _)
  have h2 : (f x : ℂ) * (f x : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, hx, map_one, Units.val_one]
  exact mul_self_eq_one_iff.mp h2

private def W (ι : Type*) (S : Subgroup (ι → ℤˣ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | w147150 ι v ∈ S}
  add_mem' := by
    intro v w w573381 hw
    simp only [Set.mem_ofPred_eq] at *
    rw [w429022]
    exact S.mul_mem w573381 hw
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, w054609]
    exact S.one_mem
  smul_mem' := by
    intro c v w573381
    rcases w553700 c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq, w054609]
      exact S.one_mem
    · simpa using w573381

private noncomputable def w389865 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) : ZMod 2 :=
  w107972 (f x : ℂ)

private theorem w532109 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x y : S) :
    w389865 ι S f (x * y) = w389865 ι S f x + w389865 ι S f y := by
  simp only [w389865, map_mul, Units.val_mul]
  exact w246022 _ _ (w822662 ι S f x) (w822662 ι S f y)

private theorem w518076 (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    w389865 ι S f 1 = 0 := by
  simp [w389865, w107972]

private noncomputable def L (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) : W ι S →ₗ[ZMod 2] ZMod 2 where
  toFun w := w389865 ι S f ⟨w147150 ι w, w.2⟩
  map_add' v w := by
    have e : (⟨w147150 ι ((v + w : W ι S) : ι → ZMod 2), (v + w).2⟩ : S) =
        ⟨w147150 ι v, v.2⟩ * ⟨w147150 ι w, w.2⟩ := Subtype.ext (by
          simp only [Submodule.coe_add, w429022, Subgroup.coe_mul])
    rw [e, w532109]
  map_smul' c w := by
    rcases w553700 c with rfl | rfl
    · have e : (⟨w147150 ι (((0 : ZMod 2) • w : W ι S) : ι → ZMod 2), ((0 : ZMod 2) • w).2⟩ : S)
          = 1 := Subtype.ext (by simp [w054609])
      rw [e, w518076, RingHom.id_apply, zero_smul]
    · simp only [one_smul, RingHom.id_apply]

theorem w942792 {ι : Type*} [Fintype ι] (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    ∃ A : Finset ι, ∀ x : S, (f x : ℂ) = ∏ i ∈ A, ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (L ι S f)
  refine ⟨Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), ?_⟩
  intro x
  set v : ι → ZMod 2 := fun i => if (x : ι → ℤˣ) i = 1 then 0 else 1 with w826706
  have w573381 : w147150 ι v = (x : ι → ℤˣ) := by
    funext i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [w147150, v, h]
    · simp [w147150, v, h]
  have w651042 : v ∈ W ι S := by
    show w147150 ι v ∈ S
    rw [w573381]
    exact x.2
  have w964064 : (⟨w147150 ι v, w651042⟩ : S) = x := Subtype.ext w573381
  have key : g v = w389865 ι S f x := by
    have h := congrArg (fun F => F ⟨v, w651042⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    show w389865 ι S f ⟨w147150 ι v, w651042⟩ = w389865 ι S f x
    rw [w964064]
  have w613870 : ∀ i, w344779 (v i) = ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
    intro i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [w344779, v, h]
    · simp [w344779, v, h]
  calc (f x : ℂ) = w344779 (w389865 ι S f x) := (w777950 _ (w822662 ι S f x)).symm
    _ = w344779 (g v) := by rw [key]
    _ = w344779 (∑ i, v i * g (fun j => if i = j then 1 else 0)) := by
        rw [LinearMap.pi_apply_eq_sum_univ g v]
        simp only [smul_eq_mul]
    _ = ∏ i, w344779 (v i * g (fun j => if i = j then 1 else 0)) := w614723 ι _ _
    _ = ∏ i ∈ Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), w344779 (v i) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rcases w553700 (g (fun j => if i = j then 1 else 0)) with h | h
        · rw [h]
          simp [w344779]
        · rw [h]
          simp
    _ = _ := Finset.prod_congr rfl (fun i _ => w613870 i)

end v043024

end w507089

end v648205
