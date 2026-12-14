module

public import P.M24813
public import P.M38654

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def w869914 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def w762154 : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem w434194 {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ w762154 A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem w808179 (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => v089970 W (w869914 κ t) x (j, k)) = v089970 (κ → W) t fun i k => x (i, k) := by
  funext j k
  classical
  simp [w830422, w869914, Finset.sum_apply, Fintype.sum_prod_type, ite_smul]

theorem w450560 (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    w762154 (B.comap (v089970 (κ → W) t)) = (w762154 B).comap (v089970 W (w869914 κ t)) := by
  ext x
  simp only [w434194, Submodule.mem_comap, w808179]

theorem w701988 (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    w762154 (A.map (v089970 (κ → W) t)) = (w762154 A).map (v089970 W (w869914 κ t)) := by
  ext x
  simp only [w434194, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨fun p => y p.1 p.2, hy, funext fun (j, k) =>
      congrFun (congrFun ((w808179 t fun p => y p.1 p.2).trans hyx) j) k⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (w808179 t z).symm⟩
end Module

namespace v747052
variable (M : v747052.{u} R) (κ : Type) [Fintype κ]

theorem w082569 : w520108 R (κ → M.W) fun ι => {A | w762154 A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by simpa using M.bot_mem _
  inf_mem hA hB := by simpa using M.inf_mem hA hB
  sup_mem hA hB := by simpa using M.sup_mem hA hB
  map_mem t _ hA := by simpa [w701988] using M.map_mem _ hA
  w570603 t _ hB := by simpa [w450560] using M.w570603 _ hB

def v440608 : v747052.{u} R := v376620 (κ → M.W) (fun ι => {A | w762154 A ∈ M.D (ι × κ)}) (w082569 M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.v440608 κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨w762154 (W := M.W) A.1, A.2⟩
  invFun B := ⟨(w762154 (W := M.W)).symm B.1, 
    (congrArg (· ∈ M.D _) (w762154.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext (w762154.symm_apply_apply A.1)
  right_inv B := Subtype.ext (w762154.apply_symm_apply B.1)
  map_rel_iff' := w762154.le_iff_le

theorem w799330 {A : (M.v440608 κ).Sub ι} {x : ι × κ → M.W} :
    x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 := Iff.rfl

theorem w542783 {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.v440608 κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  simpa using (w799330 (A := flat.symm B) (x := fun p : ι × κ => x p.1 p.2)).symm

theorem w933898 (t : Matrix ι' ι R) (A : (M.v440608 κ).Sub ι) :
    flat (A.map t) = (flat A).map (w869914 κ t) :=
  Subtype.ext (w701988 t A.1)

theorem w624433 (t : Matrix ι' ι R) (B : (M.v440608 κ).Sub ι') :
    flat (B.v663963 t) = (flat B).v663963 (w869914 κ t) :=
  Subtype.ext (w450560 t B.1)

def w476076 (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.v440608 κ).Sub ι :=
  flat.symm (Sub.v361912 fun _ : κ => A)

theorem w575722 (A : M.Sub ι) : flat (w476076 κ A) = Sub.v361912 fun _ : κ => A :=
  flat.apply_symm_apply _

theorem w290976 {A : M.Sub ι} {x : ι → κ → M.W} :
    x ∈ (w476076 κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 := by
  rw [w476076, w542783, Sub.v089462]

omit [Fintype κ] [Fintype ι'] in
theorem w421732 (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => v089970 (κ → M.W) t x j k) = v089970 M.W t fun i => x i k := by
  funext j
  simp only [w830422, Finset.sum_apply, Pi.smul_apply]

theorem w478350 (t : Matrix ι' ι R) (B : M.Sub ι') :
    w476076 κ (B.v663963 t) = (w476076 κ B).v663963 t := by
  ext x
  exact w290976.trans ((Sub.v205885.trans w290976).trans (forall_congr' fun k =>
    (congrArg (· ∈ B.1) (w421732 t x k)).to_iff.trans Sub.v205885.symm)).symm

theorem w838430 (t : Matrix ι' ι R) (A : M.Sub ι) :
    w476076 κ (A.map t) = (w476076 κ A).map t := by
  refine Sub.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · choose y hy hyx using fun k => Sub.v501117.mp (w290976.mp h k)
    refine Sub.v501117.mpr ⟨fun i k => y k i, w290976.mpr hy, ?_⟩
    exact funext fun j => funext fun k =>
      (congrFun (w421732 t (fun i k => y k i) k) j).trans (congrFun (hyx k) j)
  · obtain ⟨z, hz, rfl⟩ := Sub.v501117.mp h
    exact w290976.mpr fun k =>
      Sub.v501117.mpr ⟨_, w290976.mp hz k, (w421732 t z k).symm⟩

def w034649 (M : v747052.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.v440608 κ) where
  app _ _ :=
    { toFun := w476076 κ
      map_sup' A B := flat.injective <| by simp [w575722, Sub.w875400]
      map_inf' A B := flat.injective <| by simp [w575722, Sub.w110780]
      map_top' := flat.injective <| by simp [w575722]
      map_bot' := flat.injective <| by simp [w575722] }
  w169061 := w838430
  w884161 := w478350
end v747052

namespace w322504
variable (M : w322504.{u} R) (κ : Type) [Fintype κ]
open v747052

theorem w389171 : w433160 (M.tov747052.v440608 κ) fun A B => M.rel (flat A) (flat B) where
  w644840 h := M.w644840 (flat.monotone h)
  w961613 A B := by simpa using M.w961613 (flat A) (flat B)
  rel_add hCB hBA := M.rel_add (flat.monotone hCB) (flat.monotone hBA)
  rel_map t A B := by simpa [w933898, w624433] using M.rel_map (w869914 κ t) (flat A) (flat B)

theorem w979949 :
    w788805 (w924590.v376620 (M.tov747052.v440608 κ) (fun A B => M.rel (flat A) (flat B))
      (w389171 M κ)) where
  strict h := flat.le_iff_le.mp (M.strict h)
  complete :=
    { up := fun A hA h => by
        obtain ⟨B, h1, h2⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩
      down := fun A hA h => by
        obtain ⟨B, h1, h2⟩ :=
          M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩ }
  fin := w322504.w306537 _ _

def v440608 : w322504.{u} R :=
  w322504.v376620 (w924590.v376620 (M.tov747052.v440608 κ) (fun A B => M.rel (flat A) (flat B)) (w389171 M κ))
    (w979949 M κ)

variable {M κ} [Fintype ι]

theorem w093861 (A : (M.tov747052.v440608 κ).Sub ι) : w553964 (M := M.v440608 κ) A = w553964 (M := M) (flat A) :=
  congrArg (fun B => (M.rel (flat A) B).toReal) flat.map_bot
end w322504
end w357961
