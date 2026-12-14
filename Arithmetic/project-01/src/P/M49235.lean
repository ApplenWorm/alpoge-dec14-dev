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
section Over
variable (M : w322504.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.tov747052.w689323 (DistribSMul.toLinearMap R M.W s))
private def w600777 (s : S) : M.tov747052.w775052 := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem w728961 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    v747052.w965147 (t.map (w600777 M h)) x = v089970 M.W t x := funext fun k => v747052.w442151 _ x k
private theorem v720014 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (v089970 M.W t)).restrictScalars R = (A.restrictScalars R).map (v747052.w965147 (t.map (w600777 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, w728961]
omit [SMulCommClass S R M.W] in
private theorem w955104 {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem w954700 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (v089970 M.W t)).restrictScalars R = (B.restrictScalars R).comap (v747052.w965147 (t.map (w600777 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, w728961]
include h in
theorem w351997 : w520108 S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, v720014 M h]
    exact v747052.w148884 _ ⟨_, hA⟩
  w570603 t B hB := by
    rw [Set.mem_ofPred_eq, w954700 M h]
    exact v747052.w141272 _ ⟨_, hB⟩
def w887463 : v747052.{u} S := v747052.v376620 M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (w351997 M h)
def w267037 {ι : Type} (A : (w887463 M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem w554105 : w433160 (w887463 M h) fun A B => M.rel (w267037 M h A) (w267037 M h B) where
  w644840 hAB := M.w644840 hAB
  w961613 A B := M.w961613 (w267037 M h A) (w267037 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : w267037 M h (A.map t ⊔ B) = (w267037 M h A).w499642 (t.map (w600777 M h)) ⊔ w267037 M h B :=
      Subtype.ext ((w955104 (S := S) M _ _).trans (congrArg (· ⊔ (w267037 M h B).1) (v720014 M h t A.1)))
    have e' : w267037 M h (B.v663963 t) = (w267037 M h B).w747238 (t.map (w600777 M h)) :=
      Subtype.ext (w954700 M h t B.1)
    rw [e, e', M.tow924590.w624539]
private def w025276 {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (w887463 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem w349293 {ι : Type} [Fintype ι] (f : M.tov747052.w775052) {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).v945542 f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.v945542 f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.w668624 _ (A n) B).trans ?_))
  rw [add_comm, ← M.tow924590.w899563 (B.v945542 f), M.tow924590.w985842]
  exact add_le_add le_rfl (M.tow924590.w895721 B ((v747052.Sub.w702029 f).le_u (hA n)))
theorem w992301 :
    w788805 (w924590.v376620 (w887463 M h) (fun A B => M.rel (w267037 M h A) (w267037 M h B)) (w554105 M h)) where
  strict e := M.strict e
  complete := w924590.w706256 fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.w645728 (fun n => w267037 M h (A n)) hA
    refine ⟨w025276 M h B fun s x hx => w349293 M (w600777 M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def w933175 : w322504.{u} S := w322504.v376620 (w924590.v376620 (w887463 M h) (fun A B => M.rel (w267037 M h A) (w267037 M h B))
  (w554105 M h)) (w992301 M h)
end Over

structure w196431 (M : w322504.{u} R) (N : w322504.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  w694423 : ∀ ι [Fintype ι] A, w553964 (app ι A) = w553964 A
  w169061 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  w884161 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.v663963 t) = (app κ B).v663963 (t.map (algebraMap R S))
section Fractions
variable (M : w322504.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem w399650 {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem w596603 : M.tov747052.w689323 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (v747052.Sub.v663963 (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [v747052.Sub.v205885, v747052.Sub.v860310, DistribSMul.toLinearMap_apply, w399650 hq e]
  simp [funext_iff, w830422, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem w573844 {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : v747052.Sub.v663963 (M := M.tov747052) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := v747052.Sub.v860310.1 (v747052.Sub.v205885.1 hy)
    rw [w744018, v834731, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact v747052.Sub.v860310.2 this
  have w069986 : A.map (q • (1 : Matrix ι ι R)) = A :=
    w481802 ((v747052.Sub.w605169 q 1 A).trans (v747052.Sub.v117787 A).le) (w669972 ker A).ge
  obtain ⟨a, ha, w986238⟩ := v747052.Sub.v501117.1 (w069986.ge (A.1.smul_mem r hx))
  rw [w744018, v834731, ← w399650 hq e] at w986238
  exact w986238 ▸ ha
end Fractions
private theorem w796976 (M : w322504.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : w322504.{u} S, Nonempty (w196431 M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.tov747052.w689323 (DistribSMul.toLinearMap R M.W s) := fun s => w596603 M (hq s) (e s)
  have w124212 : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      v089970 M.W (t.map (algebraMap R S)) x = v089970 M.W t x := fun t x => funext fun k => by simp [w830422]
  refine ⟨w933175 M h, ⟨⟨fun ι _ =>
    { toFun A := w025276 M h A fun s _ => w573844 M (hq s) (e s) A
      invFun := w267037 M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => v747052.Sub.ext fun y => ?_, fun t A => v747052.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← w124212 t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (w124212 t x).symm)
private theorem w858321 (M : w322504.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, v747052.Sub.v663963 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : w322504.{u} S, Nonempty (w196431 M N) := by
  have w950836 : ∀ (q : R) (x : Unit → M.W), v089970 M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [w830422]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (v747052.Sub.v860310.1 ((h q q.2).le (v747052.Sub.v205885.2 (v747052.Sub.v860310.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [w950836]
      exact funext fun _ => hw
    · have w069986 := w481802 le_top (w669972 (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := v747052.Sub.v501117.1 (w069986.ge (v747052.Sub.v900321 fun _ => w))
      rw [w950836] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine w796976 M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem w118164 (M : w322504.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : v747052.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : w322504.{u} S, Nonempty (w196431 M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [w830422] using congrFun (v747052.Sub.v860310.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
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
  w118164 M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end w322504

end w357961
