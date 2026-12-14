module

public import P.M23373
import P.M87874
import P.M18360

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
omit [Algebra R S] in
private theorem w554598 {W : Type u} [AddCommGroup W] [Module R W] [Algebra R S]
    [Module S W] [IsScalarTower R S W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) :
    v089970 W (t.map (algebraMap R S)) x = v089970 W t x := by
  ext k; simp [w830422, algebraMap_smul]

section Over
variable (M : w322504.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.tov747052.w689323 (DistribSMul.toLinearMap R M.W s))

private def w600777 (s : S) : M.tov747052.w775052 := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem w728961 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (x : ι → M.W) : v747052.w965147 (t.map (w600777 M h)) x = v089970 M.W t x := by
  ext k; simp [v747052.w442151, w830422, w600777]
private theorem v720014 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : Submodule S (ι → M.W)) : (A.map (v089970 M.W t)).restrictScalars R =
      (A.restrictScalars R).map (v747052.w965147 (t.map (w600777 M h))) := by
  ext y; simp [Submodule.mem_map, w728961]
private theorem w954700 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : Submodule S (κ → M.W)) : (B.comap (v089970 M.W t)).restrictScalars R =
      (B.restrictScalars R).comap (v747052.w965147 (t.map (w600777 M h))) := by
  ext y; simp [w728961]
include h in
theorem w351997 : w520108 S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := by simpa using M.bot_mem ι
  inf_mem hA hB := by
    simpa [Submodule.restrictScalars_inf] using M.inf_mem hA hB
  sup_mem hA hB := by
    simpa [Submodule.restrictScalars_sup] using M.sup_mem hA hB
  map_mem t A hA := show _ ∈ M.D _ from (v720014 M h t A).symm ▸ v747052.w148884 _ ⟨_, hA⟩
  w570603 t B hB :=
    show _ ∈ M.D _ from (w954700 M h t B).symm ▸ v747052.w141272 _ ⟨_, hB⟩

def w887463 : v747052.{u} S := v747052.v376620 M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (w351997 M h)
def w267037 {ι : Type} (A : (w887463 M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
private theorem w697544 {ι : Type} [Fintype ι] (A B : (w887463 M h).Sub ι) :
    w267037 M h (A ⊔ B) = w267037 M h A ⊔ w267037 M h B :=
  Subtype.ext (Submodule.restrictScalars_sup R (show Submodule S (ι → M.W) from A.1)
    (show Submodule S (ι → M.W) from B.1))
private theorem w555008 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : (w887463 M h).Sub ι) :
    w267037 M h (A.map t) = (w267037 M h A).w499642 (t.map (w600777 M h)) :=
  Subtype.ext (v720014 M h t A.1)
private theorem w815345 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : (w887463 M h).Sub κ) :
    w267037 M h (B.v663963 t) = (w267037 M h B).w747238 (t.map (w600777 M h)) :=
  Subtype.ext (w954700 M h t B.1)

theorem w554105 : w433160 (w887463 M h) fun A B => M.rel (w267037 M h A) (w267037 M h B) where
  w644840 hAB := M.w644840 hAB
  w961613 A B := M.w961613 (w267037 M h A) (w267037 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    rw [w697544, w555008, w815345]
    exact w924590.w624539 M.tow924590 _ _ _

private def w025276 {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) :
    (w887463 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem w426086 {ι : Type} [Fintype ι] {A : ℕ → (w887463 M h).Sub ι}
    {B : M.Sub ι}
    (hB : Tendsto (fun n => M.rel (w267037 M h (A n)) B + M.rel B (w267037 M h (A n))) atTop
      (𝓝 0)) : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1 := by
  intro s x hx
  let f := w600777 M h s
  refine (show B.v945542 f ≤ B from M.strict (nonpos_iff_eq_zero.1
    (ge_of_tendsto' hB fun n => ?_))) (v747052.Sub.w046610.2 ⟨x, hx, rfl⟩)
  have hA : (w267037 M h (A n)).v945542 f ≤ w267037 M h (A n) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := v747052.Sub.w046610.1 hy
    exact (A n).1.smul_mem s hz
  have h1 : M.rel (B.v945542 f) ((w267037 M h (A n)).v945542 f) ≤ M.rel B (w267037 M h (A n)) := by
    rw [← w924590.w899563 M.tow924590, w924590.w985842 M.tow924590]
    exact w924590.w895721 M.tow924590 _ ((v747052.Sub.w702029 f).le_u_l _)
  exact (w924590.w668624 M.tow924590 _ ((w267037 M h (A n)).v945542 f) _).trans
    ((add_le_add h1 (w924590.w473026 M.tow924590 hA _)).trans_eq (add_comm _ _))

theorem w992301 :
    w788805 (w924590.v376620 (w887463 M h) (fun A B => M.rel (w267037 M h A) (w267037 M h B))
      (w554105 M h)) where
  strict hAB := M.strict hAB
  complete :=
    { up := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.up (fun n => w267037 M h (A n))
          hA hfin
        ⟨w025276 M h B (w426086 M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩
      down := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.down (fun n => w267037 M h (A n))
          hA hfin
        ⟨w025276 M h B (w426086 M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩ }
  fin := M.fin

def w933175 : w322504.{u} S := w322504.v376620 (w924590.v376620 (w887463 M h)
  (fun A B => M.rel (w267037 M h A) (w267037 M h B)) (w554105 M h)) (w992301 M h)
end Over

structure w196431 (M : w322504.{u} R) (N : w322504.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  w694423 : ∀ ι [Fintype ι] A, w553964 (app ι A) = w553964 A
  w169061 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  w884161 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.v663963 t) = (app κ B).v663963 (t.map (algebraMap R S))
private theorem w556188 {W : Type u} [AddCommGroup W] [Module R W] (q : R) (x : Unit → W) :
    v089970 W (Matrix.of fun _ _ : Unit => q) x = q • x := by
  ext; simp [w830422]

section Fractions
variable (M : w322504.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R}
  (hq : IsUnit (algebraMap R S q)) (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem w399650 {V : Type u} [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q y, ← algebraMap_smul S r x, ← e, mul_comm, mul_smul]
  exact (hq.smul_left_cancel).symm
private theorem w596603 : M.tov747052.w689323 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨(⊥ : Submodule R (Unit → M.W)).comap
    (v089970 M.W (Matrix.of fun _ (i : Unit ⊕ Unit) => Sum.elim (fun _ => -r) (fun _ => q) i)),
    M.w570603 _ (M.bot_mem Unit), fun x => ?_⟩
  rw [DistribSMul.toLinearMap_apply, w399650 hq e, Submodule.mem_comap,
    Submodule.mem_bot, funext_iff]
  simp [w830422, neg_add_eq_zero]
  exact eq_comm
private theorem w573844 {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) :
    s • x ∈ A.1 := by
  classical
  have hinj : ∀ w : M.W, q • w = 0 → w = 0 := fun w hw =>
    hq.smul_left_cancel.1 (by rw [algebraMap_smul, hw, smul_zero])
  have hk : v747052.Sub.v663963 (M := M.tov747052) (q • 1 : Matrix ι ι R) ⊥ = ⊥ :=
    eq_bot_iff.2 fun y (hy : v089970 M.W (q • 1 : Matrix ι ι R) y = 0) => by
      rw [w744018, v834731] at hy; exact funext fun i => hinj _ (congrFun hy i)
  have hle : A.map (q • 1 : Matrix ι ι R) ≤ A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [w744018, v834731]
    exact A.1.smul_mem q hz
  have hr : r • x ∈ (A.map (q • 1 : Matrix ι ι R)).1 :=
    by rw [w481802 hle (w669972 hk A).ge]; exact A.1.smul_mem r hx
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hr
  rw [w744018, v834731] at hzx
  exact ((funext fun i => (w399650 hq e).2 (congrFun hzx i)) : z = s • x) ▸ hz
end Fractions
private theorem w796976 (M : w322504.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : w322504.{u} S, Nonempty (w196431 M N) := by
  have hd : ∀ s : S, M.tov747052.w689323 (DistribSMul.toLinearMap R M.W s) := fun s =>
    let ⟨_, _, hq, e⟩ := hf s; w596603 M hq e
  have hs : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), ∀ s : S, ∀ x ∈ A.1, s • x ∈ A.1 :=
    fun A s _ hx => let ⟨_, _, hq, e⟩ := hf s; w573844 M hq e A hx
  let e : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o (w933175 M hd).Sub ι := fun ι _ =>
      { toFun := fun A => w025276 M hd A (hs A)
        invFun := w267037 M hd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  refine ⟨w933175 M hd, ⟨⟨e, fun _ _ _ => rfl,
    fun t A => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_),
    fun t B => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_)⟩⟩⟩
  · show y ∈ A.1.map (v089970 M.W t) ↔ ∃ z ∈ A.1, v089970 M.W (t.map (algebraMap R S)) z = y
    simp only [Submodule.mem_map, w554598]
  · show v089970 M.W t y ∈ B.1 ↔ v089970 M.W (t.map (algebraMap R S)) y ∈ B.1
    rw [w554598]
private theorem w779033 {M : w322504.{u} R} {q : R}
    (h : v747052.Sub.v663963 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    Function.Bijective (algebraMap R (Module.End R M.W) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a (ha : q • a = 0) => ?_, fun w => ?_⟩
  · have hx : (fun _ => a : Unit → M.W) ∈
        (v747052.Sub.v663963 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit)).1 :=
      (Submodule.mem_bot R).2 ((w556188 q _).trans (funext fun _ => ha))
    rw [h] at hx
    exact congrFun ((Submodule.mem_bot R).1 hx) ()
  have hw : (fun _ => w : Unit → M.W) ∈
      ((⊤ : M.Sub Unit).map (Matrix.of fun _ _ : Unit => q)).1 := by
    rw [w481802 le_top (w669972 h _).ge]; exact Submodule.mem_top
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hw
  exact ⟨y (), by simpa [w556188] using congrFun hy ()⟩

private theorem w858321 (M : w322504.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, v747052.Sub.v663963 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : w322504.{u} S, Nonempty (w196431 M N) := by
  let C := Subring.center (Module.End R M.W)
  let g : R →+* C := (algebraMap R (Module.End R M.W)).codRestrict C
    fun r => Subring.mem_center_iff.2 fun f => (Algebra.commutes r f).symm
  have hu : ∀ q : P, IsUnit (g q) := fun q => by
    have hb : IsUnit (algebraMap R (Module.End R M.W) q) :=
      (Module.End.isUnit_iff _).2 (w779033 (h q q.2))
    exact IsUnit.of_mul_eq_one (a := g q) ⟨↑hb.unit⁻¹,
      Set.units_inv_mem_center (a := hb.unit) (by rw [hb.unit_spec]; exact (g q).2)⟩
      (Subtype.ext hb.mul_val_inv)
  let φ : S →+* Module.End R M.W := C.subtype.comp (IsLocalization.lift (M := P) (S := S) hu)
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def]⟩
  refine w796976 M fun s => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective P s
  exact ⟨r, q, IsLocalization.map_units S q, IsLocalization.mk'_spec S r q⟩

private theorem w118164 (M : w322504.{u} R) (q : R)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : v747052.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : w322504.{u} S, Nonempty (w196431 M N) := by
  have w190203 : ∀ w : M.W, q • w = 0 := fun w => by
    have hw : (fun _ => q • w) ∈ (v747052.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit)).1 :=
      ⟨fun _ => w, trivial, w556188 q _⟩
    rw [h] at hw
    exact congrFun ((Submodule.mem_bot R).1 hw) ()
  let g : R →+* Module.End R M.W := algebraMap R _
  have w441061 : RingHom.ker (algebraMap R S) ≤ RingHom.ker g := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r (RingHom.mem_ker.1 hr)
    refine RingHom.mem_ker.2 (LinearMap.ext fun w => ?_)
    simp [g, w190203]
  let φ := (algebraMap R S).liftOfSurjective hs ⟨g, w441061⟩
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def, RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]⟩
  refine w796976 M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩

theorem w648201 (M : w322504.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → v747052.Sub.v663963 (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : w322504.{u} ℚ, Nonempty (w196431 M N) :=
  w858321 M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)

theorem w063550 (M : w322504.{u} ℤ) (n : ℕ)
    (h : v747052.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : w322504.{u} (ZMod n), Nonempty (w196431 M N) :=
  w118164 M (n : ℤ)
    (ZMod.ringHom_surjective _)
    (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 (by simpa using hr)) h
end w322504

end w357961
