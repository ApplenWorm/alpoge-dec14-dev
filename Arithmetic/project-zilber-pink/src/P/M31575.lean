module

public import P.M80787
import P.M63154

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section w828779
variable {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

private def w270753 (ι : Type) (P : ∀ i, Submodule R (ι → V i)) : Submodule R (ι → ∀ i, V i) :=
  ⨅ i, (P i).comap ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).compLeft ι)

private theorem w911515 {ι : Type} {P : ∀ i, Submodule R (ι → V i)} {x : ι → ∀ i, V i} :
    x ∈ w270753 ι P ↔ ∀ i, (fun k => x k i) ∈ P i := Submodule.mem_iInf _

private theorem w916812 {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    w270753 ι P ⊓ w270753 ι Q = w270753 ι fun i => P i ⊓ Q i := by
  ext x
  simp only [Submodule.mem_inf, w911515, forall_and]

private theorem w236065 {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    w270753 ι P ⊔ w270753 ι Q = w270753 ι fun i => P i ⊔ Q i := by
  refine le_antisymm (sup_le (iInf_mono fun i => Submodule.comap_mono le_sup_left)
    (iInf_mono fun i => Submodule.comap_mono le_sup_right)) fun x hx => ?_
  choose y hy z hz hyz using fun i => Submodule.mem_sup.1 (w911515.1 hx i)
  exact Submodule.mem_sup.2 ⟨fun k i => y i k, w911515.2 hy, fun k i => z i k, w911515.2 hz,
    funext fun k => funext fun i => congrFun (hyz i) k⟩

private theorem w169264 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (ι → V i)) :
    (w270753 ι P).map (v089970 (∀ i, V i) t) = w270753 κ fun i => (P i).map (v089970 (V i) t) := by
  ext x
  simp only [Submodule.mem_map, w911515]
  refine ⟨fun ⟨y, hy, e⟩ i => e ▸ ⟨_, hy i, (w883257.w121207 t y i).symm⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun k i => y i k, hy, funext₂ fun k i =>
    (congrFun (w883257.w121207 t (fun k i => y i k) i) k).trans (congrFun (hyx i) k)⟩

private theorem w533237 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (κ → V i)) :
    (w270753 κ P).comap (v089970 (∀ i, V i) t) = w270753 ι fun i => (P i).comap (v089970 (V i) t) := by
  ext x
  simp only [Submodule.mem_comap, w911515]
  exact forall_congr' fun i => by rw [w883257.w121207]
end w828779

theorem w189974 {I : Type} (M : I → v747052.{u} R) : w520108 R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} := by
  have key : ∀ {ι : Type} {A : Submodule R (ι → ∀ i, (M i).W)},
      (∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1) ↔
        ∃ S : ∀ i, (M i).Sub ι, A = w270753 ι fun i => (S i).1 := fun {ι A} =>
    exists_congr fun S => ⟨fun h => Submodule.ext fun x => (h x).trans w911515.symm,
      fun h x => h ▸ w911515⟩
  refine ⟨fun ι _ => key.2 ⟨fun _ => ⊥, ?_⟩, fun hA hB => ?_, fun hA hB => ?_, fun t _ hA => ?_,
    fun t _ hB => ?_⟩
  · ext x
    simp [w911515, funext_iff, forall_comm (α := ι)]
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊓ T, w916812 _ _⟩
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊔ T, w236065 _ _⟩
  · obtain ⟨S, rfl⟩ := key.1 hA
    exact key.2 ⟨fun i => (S i).map t, w169264 t _⟩
  · obtain ⟨S, rfl⟩ := key.1 hB
    exact key.2 ⟨fun i => (S i).v663963 t, w533237 t _⟩
def v361912 {I : Type} (M : I → v747052.{u} R) : v747052.{u} R := v376620 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (w189974 M)
def w181951 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
private theorem w270396 (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) {x : ι × κ → M.W} :
    x ∈ w181951 A B S ↔ x ∈ w883257.v834982 (w883257.w562871 A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S := by
  refine ⟨fun ⟨h, hs⟩ => ⟨fun i => ⟨_, h i⟩, hs, rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨fun i => (y i).2, hy⟩
omit [Fintype κ] in
theorem w091725 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ w181951 A B S) (hy : y ∈ w181951 A B S) : x + y ∈ w181951 A B S :=
  (w270396 A B S).2 (add_mem ((w270396 A B S).1 hx) ((w270396 A B S).1 hy))
omit [Fintype κ] in
theorem w482003 (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ w181951 A B S := (w270396 A B S).2 (zero_mem _)
omit [Fintype κ] in
theorem w279608 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ w181951 A B S) : c • x ∈ w181951 A B S :=
  (w270396 A B S).2 (Submodule.smul_mem _ c ((w270396 A B S).1 hx))
def w542747 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := w181951 A B S
  add_mem' := w091725 A B S
  zero_mem' := w482003 A B S
  smul_mem' := w279608 A B S
def Sub.w581994 (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.v361912 fun _ : ι => A).v663963 (w996693 R Prod.swap)
theorem Sub.w538399 {A : M.Sub κ} {x} : x ∈ (A.w581994 ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  by simp only [Sub.w581994, Sub.w336600, Sub.v089462, Function.comp_apply, Prod.swap_prod_mk]
section w977747
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem w704758 (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B S = w883257.v834982 (w883257.w562871 A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  SetLike.ext fun _ => w270396 A B S
omit [Fintype κ] in
private theorem w576980 (ι : Type) :
    Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  w883257.w897834 (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem w340925 {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    w542747 A B S ≤ w542747 A B T ↔ S ≤ T := by
  rw [w704758, w704758]
  exact w883257.w015933 (w883257.w900299 _) (w576980 A B ι)
omit [Fintype κ] in
private theorem w628219 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B (S ⊓ T) = w542747 A B S ⊓ w542747 A B T := by
  simp only [w704758]
  exact w883257.w754683 (w883257.w900299 _) S T
omit [Fintype κ] in
private theorem w163563 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B (S ⊔ T) = w542747 A B S ⊔ w542747 A B T := by
  simp only [w704758]
  exact w883257.w819697 (w576980 A B ι) S T
private theorem w467742 [Fintype ι] :
    w542747 A B (ι := ι) ⊤ = (A.w581994 ι).1 :=
  SetLike.ext fun _ => (Sub.w538399.trans ⟨fun h => ⟨h, Submodule.mem_top⟩, fun ⟨h, _⟩ => h⟩).symm
private theorem w238114 [Fintype ι] (hBA : B ≤ A) :
    w542747 A B (ι := ι) ⊥ = (B.w581994 ι).1 :=
  SetLike.ext fun _ => (Sub.w538399.trans ⟨fun h => ⟨fun i => Sub.v186788.1 hBA (h i),
    by simpa [funext_iff] using h⟩,
    fun ⟨_, hs⟩ i => by simpa using congrFun ((Submodule.mem_bot R).1 hs) i⟩).symm
open Classical in
private theorem w082718 [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B (S.map (v089970 _ t)) =
      (w542747 A B S).map (v089970 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔
        w542747 A B ⊥ := by
  simp only [w704758]
  exact w883257.w277115 (w576980 A B ι) (w883257.w982592 _ t)
    (w883257.w081676 A.1 t) S
open Classical in
private theorem w546683 [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B (S.comap (v089970 _ t)) =
      (w542747 A B S).comap (v089970 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓
        w542747 A B ⊤ := by
  simp only [w704758]
  exact w883257.w278433 (w883257.w900299 _) (w883257.w982592 _ t)
    (w883257.w081676 A.1 t) S
omit [Fintype κ] in
private theorem w109637 (X : Submodule R (ι × κ → M.W)) :
    ∃ S, w542747 A B S = X ⊓ w542747 A B ⊤ ⊔ w542747 A B ⊥ := by
  refine ⟨(X.comap (w883257.w562871 A.1 ι)).map ((B.1.comap A.1.subtype).mkQ.compLeft ι), ?_⟩
  simp only [w704758]
  exact w883257.w502137 X
end w977747
theorem w706593 (A B : M.Sub κ) (hBA : B ≤ A) : w520108 R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | w542747 A B S ∈ M.D (ι × κ)} := by
  have hbot : ∀ (ι : Type) [Fintype ι],
      w542747 A B (⊥ : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) ∈ M.D (ι × κ) :=
    fun ι _ => w238114 A B (ι := ι) hBA ▸ (B.w581994 ι).2
  refine ⟨hbot, fun hS hT => ?_, fun hS hT => ?_, fun _ _ hS => ?_, fun _ _ hS => ?_⟩
  · simpa only [Set.mem_ofPred_eq, w628219] using M.inf_mem hS hT
  · simpa only [Set.mem_ofPred_eq, w163563] using M.sup_mem hS hT
  · simpa only [Set.mem_ofPred_eq, w082718] using M.sup_mem (M.map_mem _ hS) (hbot _)
  · simpa only [Set.mem_ofPred_eq, w546683, w467742 A B] using
      M.inf_mem (M.w570603 _ hS) (A.w581994 _).2
def v728589 (A B : M.Sub κ) (hBA : B ≤ A) : v747052.{u} R :=
  v376620 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | w542747 A B S ∈ M.D (ι × κ)}) (w706593 A B hBA)
def w816899 {I : Type} {M : I → v747052.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (v361912 M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section w286053
variable {I : Type} {N : I → v747052.{u} R}
omit [Fintype ι] in
theorem w383104 {S : ∀ i, (N i).Sub ι} {x} :
    x ∈ (w816899 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := w911515
omit [Fintype ι] in
private theorem w317510 (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (w816899 S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => w383104.trans ⟨fun h => by simpa using h i,
    fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact zero_mem _
def w596042 (A : (v361912 N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem w444222 (A : (v361912 N).Sub ι) : w816899 (w596042 A) = A :=
  Sub.ext fun x => w383104.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem w789351 : Function.Bijective (w816899 : (∀ i, (N i).Sub ι) → (v361912 N).Sub ι) :=
  ⟨fun S T h => funext fun i => Sub.ext fun x =>
    (w317510 i x).elim fun _ hy => by rw [← hy S, ← hy T, h],
    fun A => ⟨_, w444222 A⟩⟩
theorem w201386 {S T : ∀ i, (N i).Sub ι} : w816899 S ≤ w816899 T ↔ S ≤ T :=
  ⟨fun h i => Sub.v186788.2 fun x hx =>
    (w317510 i x).elim fun _ hy => (hy T).1 (Sub.v186788.1 h ((hy S).2 hx)),
    fun h => Sub.v186788.2 fun _ hy => w383104.2 fun i => Sub.v186788.1 (h i) (w383104.1 hy i)⟩
private def w312364 : (∀ i, (N i).Sub ι) ≃o (v361912 N).Sub ι :=
  ⟨Equiv.ofBijective w816899 w789351, w201386⟩
theorem w591502 (S T : ∀ i, (N i).Sub ι) : w816899 (S ⊓ T) = w816899 S ⊓ w816899 T :=
  w312364.map_inf S T
theorem w543126 (S T : ∀ i, (N i).Sub ι) : w816899 (S ⊔ T) = w816899 S ⊔ w816899 T :=
  w312364.map_sup S T
theorem w302303 : w816899 (⊤ : ∀ i, (N i).Sub ι) = ⊤ := w312364.map_top
theorem w326077 : w816899 (⊥ : ∀ i, (N i).Sub ι) = ⊥ := w312364.map_bot
theorem w466645 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) :
    w816899 (fun i => (S i).map t) = (w816899 S).map t :=
  Subtype.ext (w169264 t fun i => (S i).1).symm
theorem w797968 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    w816899 (fun i => (S i).v663963 t) = (w816899 S).v663963 t :=
  Subtype.ext (w533237 t fun i => (S i).1).symm
omit [Fintype ι] in
theorem w156707 (S : ∀ i, (N i).Sub ι) : w596042 (w816899 S) = S :=
  w789351.1 (w444222 _)
def Hom.w870400 (φ : ∀ i, M.Hom (N i)) : M.Hom (v361912 N) where
  app ι _ :=
    { toFun A := w816899 fun i => (φ i).app ι A
      map_sup' A B := (congrArg w816899 (funext fun _ => map_sup _ A B)).trans (w543126 _ _)
      map_inf' A B := (congrArg w816899 (funext fun _ => map_inf _ A B)).trans (w591502 _ _)
      map_top' := (congrArg w816899 (funext fun _ => map_top _)).trans w302303
      map_bot' := (congrArg w816899 (funext fun _ => map_bot _)).trans w326077 }
  w169061 t A := (congrArg w816899 (funext fun i => (φ i).w169061 t A)).trans (w466645 t _)
  w884161 t A := (congrArg w816899 (funext fun i => (φ i).w884161 t A)).trans (w797968 t _)
theorem Hom.w794388 (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) :
    (Hom.w870400 φ).app ι A = w816899 fun i => (φ i).app ι A := rfl
omit [Fintype ι] in
private theorem w087990 {A : (v361912 N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : w816899 S = A) :
    w596042 A = S := h ▸ w156707 S
private def w479106 (i : I) (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((v361912 N).Sub ι) ((N i).Sub ι) where
  toFun A := w596042 A i
  map_sup' A B := congrFun (w087990 (S := w596042 A ⊔ w596042 B)
    (by rw [w543126, w444222, w444222])) i
  map_inf' A B := congrFun (w087990 (S := w596042 A ⊓ w596042 B)
    (by rw [w591502, w444222, w444222])) i
  map_top' := congrFun (w087990 (S := ⊤) w302303) i
  map_bot' := congrFun (w087990 (S := ⊥) w326077) i
theorem w067320 (i : I) :
    ∃ φ : (v361912 N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (w816899 S) = S i :=
  ⟨⟨fun ι _ => w479106 i ι,
    fun t A => congrFun (w087990 (S := fun i => (w596042 A i).map t)
      (by rw [w466645, w444222])) i,
    fun t B => congrFun (w087990 (S := fun i => (w596042 B i).v663963 t)
      (by rw [w797968, w444222])) i⟩, fun _ _ S => congrFun (w156707 S) i⟩
end w286053
section w599178
variable {A B : M.Sub κ} {hBA : B ≤ A}
def w062822 (S : (v728589 A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨w542747 A B S.1, S.2⟩
theorem w025580 {S T : (v728589 A B hBA).Sub ι} : w062822 S ≤ w062822 T ↔ S ≤ T :=
  Sub.v186788.trans ((w340925 A B).trans Sub.v186788.symm)
theorem w217782 (S T : (v728589 A B hBA).Sub ι) : w062822 (S ⊓ T) = w062822 S ⊓ w062822 T :=
  Subtype.ext (w628219 A B S.1 T.1)
theorem w440324 (S T : (v728589 A B hBA).Sub ι) : w062822 (S ⊔ T) = w062822 S ⊔ w062822 T :=
  Subtype.ext (w163563 A B S.1 T.1)
theorem w388016 : w062822 (⊤ : (v728589 A B hBA).Sub ι) = A.w581994 ι := Subtype.ext (w467742 A B)
theorem w643156 : w062822 (⊥ : (v728589 A B hBA).Sub ι) = B.w581994 ι := Subtype.ext (w238114 A B hBA)
open Classical in
theorem w079292 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (v728589 A B hBA).Sub ι) :
    w062822 (S.map t) =
      (w062822 S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.w581994 ι' :=
  Subtype.ext ((w082718 A B t S.1).trans (congrArg (_ ⊔ ·) (w238114 A B hBA)))
open Classical in
theorem w956593 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (v728589 A B hBA).Sub ι') :
    w062822 (S.v663963 t) =
      (w062822 S).v663963 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.w581994 ι :=
  Subtype.ext ((w546683 A B t S.1).trans (congrArg (_ ⊓ ·) (w467742 A B)))
theorem w226086 (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (v728589 A B hBA).Sub ι, w062822 S = X ⊓ A.w581994 ι ⊔ B.w581994 ι := by
  obtain ⟨S, hS⟩ := w109637 A B X.1
  rw [w467742 A B, w238114 A B hBA] at hS
  exact ⟨⟨S, show w542747 A B S ∈ M.D (ι × κ) by rw [hS]; exact (X ⊓ A.w581994 ι ⊔ B.w581994 ι).2⟩,
    Subtype.ext hS⟩
def w629082 (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (v728589 A B hBA).Sub ι := (w226086 hBA X).choose
theorem w799046 (X : M.Sub (ι × κ)) : w062822 (w629082 hBA X) = X ⊓ A.w581994 ι ⊔ B.w581994 ι :=
  (w226086 hBA X).choose_spec
private theorem w066965 : Function.Injective (w062822 : (v728589 A B hBA).Sub ι → _) :=
  fun _ _ h => le_antisymm (w025580.1 h.le) (w025580.1 h.ge)
theorem w367861 {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : w629082 hBA X ≤ w629082 hBA Y :=
  w025580.1 (by simpa only [w799046] using sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.w843690 {N : v747052.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.w581994 ι) = (φ.app κ A).w581994 ι := by
  simp only [Sub.w581994, Hom.w884161, Hom.w683917]
private theorem w352180 {N : v747052.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (v728589 A B hBA).Sub ι) :
    w062822 (w629082 h' (φ.app _ (w062822 S))) = φ.app _ (w062822 S) := by
  subst hA hB
  rw [w799046, ← Hom.w843690, ← Hom.w843690, ← w388016 (hBA := hBA),
    ← w643156 (hBA := hBA), inf_eq_left.2 (φ.mono (w025580.2 le_top)),
    sup_eq_left.2 (φ.mono (w025580.2 bot_le))]
private def w356652 {N : v747052.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((v728589 A B hBA).Sub ι) ((v728589 A' B' h').Sub ι) where
  toFun S := w629082 h' (φ.app _ (w062822 S))
  map_sup' S T := w066965 (by simp only [↓w352180 φ hA hB h', w440324,
    Hom.w107827])
  map_inf' S T := w066965 (by simp only [↓w352180 φ hA hB h', w217782,
    Hom.w102243])
  map_top' := w066965 (by simp only [↓w352180 φ hA hB h', w388016,
    Hom.w843690, hA])
  map_bot' := w066965 (by simp only [↓w352180 φ hA hB h', w643156,
    Hom.w843690, hB])
private theorem w519184 {N : v747052.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (v728589 A B hBA).Sub ι) :
    w062822 (w356652 φ hA hB h' ι S) = φ.app _ (w062822 S) := w352180 φ hA hB h' S
private def w401587 {N : v747052.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : (v728589 A B hBA).Hom (v728589 A' B' h') where
  app ι _ := w356652 φ hA hB h' ι
  w169061 t S := w066965 (by
    simp only [w519184, w079292, Hom.w107827, Hom.w169061, Hom.w843690, hB])
  w884161 t S := w066965 (by
    simp only [w519184, w956593, Hom.w102243, Hom.w884161, Hom.w843690, hA])
theorem Hom.v636127 {N : v747052.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') :
    ∃ ψ : (v728589 A B hBA).Hom (v728589 A' B' h'),
      ∀ ι [Fintype ι] S, w062822 (ψ.app ι S) = φ.app _ (w062822 S) :=
  ⟨w401587 φ hA hB h', fun _ _ S => w352180 φ hA hB h' S⟩
theorem w696799.v636127 {G : Type} [Group G] (a : w696799 G M) (hBA : B ≤ A)
    (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : w696799 G (v728589 A B hBA),
      ∀ g ι [Fintype ι] S, w062822 ((b.hom g).app ι S) = (a.hom g).app _ (w062822 S) :=
  ⟨⟨fun g => w401587 (a.hom g) (hA g) (hB g) hBA,
    fun ι _ S => w066965 ((w352180 _ (hA 1) (hB 1) hBA S).trans (by rw [a.one])),
    fun g h ι _ S => w066965 (by simp only [w401587, w519184, a.mul])⟩,
    fun g _ _ S => w352180 (a.hom g) (hA g) (hB g) hBA S⟩
end w599178
theorem Hom.w245750 {I : Type} {N N' : I → v747052.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (v361912 N).Hom (v361912 N'),
      ∀ ι [Fintype ι] S, Φ.app ι (w816899 S) = w816899 fun i => (φ i).app ι (S i) := by
  choose p hp using fun i => w067320 (N := N) i
  exact ⟨Hom.w870400 fun i => (φ i).comp (p i), fun ι _ S => by
    simp only [Hom.w794388, Hom.v179357, hp]⟩
end v747052

end w357961
