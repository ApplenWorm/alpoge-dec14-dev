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
theorem w189974 {I : Type} (M : I → v747052.{u} R) : w520108 R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (w883257.w121207 t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((w883257.w121207 t (fun k i => y i k) i).trans (e i)) k⟩
  w570603 := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).v663963 t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [w883257.w121207, Sub.v205885]
def v361912 {I : Type} (M : I → v747052.{u} R) : v747052.{u} R := v376620 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (w189974 M)
def w181951 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem w091725 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ w181951 A B S) (hy : y ∈ w181951 A B S) : x + y ∈ w181951 A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem w482003 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ w181951 A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem w279608 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ w181951 A B S) : c • x ∈ w181951 A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def w542747 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := w181951 A B S
  add_mem' := w091725 A B S
  zero_mem' := w482003 A B S
  smul_mem' := w279608 A B S
section w977747
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem w704758 (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B S = w883257.v834982 (w883257.w562871 A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem w576980 (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  w883257.w897834 (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem w340925 {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    w542747 A B S ≤ w542747 A B T ↔ S ≤ T := by
  rw [w704758, w704758, w883257.w015933 (w883257.w900299 _) (w576980 A B ι)]
omit [Fintype κ] in
private theorem w628219 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B (S ⊓ T) = w542747 A B S ⊓ w542747 A B T := by
  rw [w704758, w704758, w704758, w883257.w754683 (w883257.w900299 _)]
omit [Fintype κ] in
private theorem w163563 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B (S ⊔ T) = w542747 A B S ⊔ w542747 A B T := by
  simp only [w704758, w883257.w819697 (w576980 A B ι)]
omit [Fintype κ] in
private theorem w931577 {x : ι × κ → M.W} : x ∈ w542747 A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem w277702 (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ w542747 A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem w538399 [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.v361912 fun _ : ι => A).v663963 (w996693 R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.w336600.trans Sub.v089462
private theorem w467742 [Fintype ι] :
    w542747 A B (ι := ι) ⊤ = ((Sub.v361912 fun _ : ι => A).v663963 (w996693 R Prod.swap)).1 :=
  Submodule.ext fun _ => (w931577 A B).trans (w538399 A).symm
private theorem w238114 [Fintype ι] (hBA : B ≤ A) :
    w542747 A B (ι := ι) ⊥ = ((Sub.v361912 fun _ : ι => B).v663963 (w996693 R Prod.swap)).1 :=
  Submodule.ext fun _ => (w277702 A B hBA).trans (w538399 B).symm
open Classical in
private theorem w082718 [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B (S.map (v089970 _ t)) =
      (w542747 A B S).map (v089970 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ w542747 A B ⊥ := by
  simp only [w704758]
  exact w883257.w277115 (w576980 A B ι) (w883257.w982592 _ t) (w883257.w081676 _ t) S
open Classical in
private theorem w546683 [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    w542747 A B (S.comap (v089970 _ t)) =
      (w542747 A B S).comap (v089970 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ w542747 A B ⊤ := by
  simp only [w704758]
  exact w883257.w278433 (w883257.w900299 _) (w883257.w982592 _ t) (w883257.w081676 _ t) S
omit [Fintype κ] in
private theorem w109637 (X : Submodule R (ι × κ → M.W)) :
    ∃ S, w542747 A B S = X ⊓ w542747 A B ⊤ ⊔ w542747 A B ⊥ := by
  simp only [w704758]
  exact ⟨_, w883257.w502137 X⟩
end w977747
theorem w706593 (A B : M.Sub κ) (hBA : B ≤ A) : w520108 R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | w542747 A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], w542747 A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [w467742]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], w542747 A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [w238114 A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact w628219 A B _ _ ▸ M.inf_mem hS hT
  · exact w163563 A B _ _ ▸ M.sup_mem hS hT
  · exact w082718 A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact w546683 A B t _ ▸ M.inf_mem (M.w570603 _ hS) (top _)
def v728589 (A B : M.Sub κ) (hBA : B ≤ A) : v747052.{u} R :=
  v376620 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | w542747 A B S ∈ M.D (ι × κ)}) (w706593 A B hBA)
def w816899 {I : Type} {M : I → v747052.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (v361912 M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section w286053
variable {I : Type} {N : I → v747052.{u} R}
omit [Fintype ι] in
theorem w383104 {S : ∀ i, (N i).Sub ι} {x} : x ∈ (w816899 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem w317510 (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (w816899 S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => w383104.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem w789351 : Function.Bijective (w816899 : (∀ i, (N i).Sub ι) → (v361912 N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => w383104.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := w317510 i x
  rw [← hy, ← hy, e]
theorem w201386 {S T : ∀ i, (N i).Sub ι} : w816899 S ≤ w816899 T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => w383104.2 fun i => h i (w383104.1 hx i)⟩
  obtain ⟨y, hy⟩ := w317510 i x
  exact (hy T).1 (h ((hy S).2 hx))
private def w312364 : (∀ i, (N i).Sub ι) ≃o (v361912 N).Sub ι := ⟨Equiv.ofBijective w816899 w789351, w201386⟩
theorem w591502 (S T : ∀ i, (N i).Sub ι) : w816899 (S ⊓ T) = w816899 S ⊓ w816899 T := w312364.map_inf S T
theorem w543126 (S T : ∀ i, (N i).Sub ι) : w816899 (S ⊔ T) = w816899 S ⊔ w816899 T := w312364.map_sup S T
theorem w302303 : w816899 (⊤ : ∀ i, (N i).Sub ι) = ⊤ := w312364.map_top
theorem w326077 : w816899 (⊥ : ∀ i, (N i).Sub ι) = ⊥ := w312364.map_bot
theorem w466645 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : w816899 (fun i => (S i).map t) = (w816899 S).map t := by
  refine Sub.ext fun x => w383104.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, w383104.2 hy,
      funext fun k => funext fun i => congrFun ((w883257.w121207 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, w383104.1 hy i, (w883257.w121207 t y i).symm⟩
theorem w797968 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    w816899 (fun i => (S i).v663963 t) = (w816899 S).v663963 t :=
  Sub.ext fun x => w383104.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (w883257.w121207 t x i).symm)).trans (Sub.v205885.trans w383104).symm
def w596042 (A : (v361912 N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem w444222 (A : (v361912 N).Sub ι) : w816899 (w596042 A) = A :=
  Sub.ext fun x => w383104.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem w156707 (S : ∀ i, (N i).Sub ι) : w596042 (w816899 S) = S := w789351.1 (w444222 _)
def Hom.w870400 (φ : ∀ i, M.Hom (N i)) : M.Hom (v361912 N) where
  app ι _ :=
    { toFun A := w816899 fun i => (φ i).app ι A
      map_sup' A B := by rw [← w543126]; congr; funext i; exact (φ i).w107827 A B
      map_inf' A B := by rw [← w591502]; congr; funext i; exact (φ i).w102243 A B
      map_top' := by rw [← w302303]; congr; funext i; exact (φ i).w922136
      map_bot' := by rw [← w326077]; congr; funext i; exact (φ i).w696044 }
  w169061 t A := (congrArg w816899 (funext fun i => (φ i).w169061 t A)).trans (w466645 t _)
  w884161 t A := (congrArg w816899 (funext fun i => (φ i).w884161 t A)).trans (w797968 t _)
theorem Hom.w794388 (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.w870400 φ).app ι A = w816899 fun i => (φ i).app ι A := rfl
theorem w067320 (i : I) : ∃ φ : (v361912 N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (w816899 S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => w596042 A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (w156707 S) i⟩
  · rw [← w444222 A, ← w444222 B, ← w543126]
    simp only [w156707, Pi.sup_apply]
  · rw [← w444222 A, ← w444222 B, ← w591502]
    simp only [w156707, Pi.inf_apply]
  · rw [← w302303]
    exact congrFun (w156707 _) i
  · rw [← w326077]
    exact congrFun (w156707 _) i
  · change w596042 (A.map t) i = (w596042 A i).map t
    rw [← w444222 A, ← w466645, w156707, w156707]
  · change w596042 (A.v663963 t) i = (w596042 A i).v663963 t
    rw [← w444222 A, ← w797968, w156707, w156707]
end w286053
section w599178
variable {A B : M.Sub κ} {hBA : B ≤ A}
def w062822 (S : (v728589 A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨w542747 A B S.1, S.2⟩
def Sub.w581994 (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.v361912 fun _ : ι => A).v663963 (w996693 R Prod.swap)
theorem Sub.w538399 {A : M.Sub κ} {x} : x ∈ (A.w581994 ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.w336600.trans Sub.v089462
theorem w025580 {S T : (v728589 A B hBA).Sub ι} : w062822 S ≤ w062822 T ↔ S ≤ T := w340925 A B
theorem w217782 (S T : (v728589 A B hBA).Sub ι) : w062822 (S ⊓ T) = w062822 S ⊓ w062822 T :=
  Subtype.ext (w628219 A B S.1 T.1)
theorem w440324 (S T : (v728589 A B hBA).Sub ι) : w062822 (S ⊔ T) = w062822 S ⊔ w062822 T :=
  Subtype.ext (w163563 A B S.1 T.1)
theorem w388016 : w062822 (⊤ : (v728589 A B hBA).Sub ι) = A.w581994 ι := Subtype.ext (w467742 A B)
theorem w643156 : w062822 (⊥ : (v728589 A B hBA).Sub ι) = B.w581994 ι := Subtype.ext (w238114 A B hBA)
open Classical in
theorem w079292 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (v728589 A B hBA).Sub ι) :
    w062822 (S.map t) = (w062822 S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.w581994 ι' :=
  Subtype.ext ((w082718 A B t S.1).trans (congrArg _ (w238114 A B hBA)))
open Classical in
theorem w956593 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (v728589 A B hBA).Sub ι') :
    w062822 (S.v663963 t) = (w062822 S).v663963 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.w581994 ι :=
  Subtype.ext ((w546683 A B t S.1).trans (congrArg _ (w467742 A B)))
theorem w226086 (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (v728589 A B hBA).Sub ι, w062822 S = X ⊓ A.w581994 ι ⊔ B.w581994 ι := by
  obtain ⟨S, hS⟩ := w109637 A B X.1
  rw [w467742, w238114 A B hBA] at hS
  have mem : w542747 A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.w581994 ι ⊔ B.w581994 ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def w629082 (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (v728589 A B hBA).Sub ι := (w226086 hBA X).choose
theorem w799046 (X : M.Sub (ι × κ)) : w062822 (w629082 hBA X) = X ⊓ A.w581994 ι ⊔ B.w581994 ι :=
  (w226086 hBA X).choose_spec
private theorem w066965 : Function.Injective (w062822 : (v728589 A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (w025580.1 e.le) (w025580.1 e.ge)
private theorem w384060 {X : M.Sub (ι × κ)} (hB : B.w581994 ι ≤ X) (hA : X ≤ A.w581994 ι) :
    w062822 (w629082 hBA X) = X := by rw [w799046, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem w011427 (S : (v728589 A B hBA).Sub ι) : B.w581994 ι ≤ w062822 S :=
  w643156.ge.trans (w025580.2 bot_le)
private theorem w146506 (S : (v728589 A B hBA).Sub ι) : w062822 S ≤ A.w581994 ι :=
  (w025580.2 le_top).trans w388016.le
theorem w367861 {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : w629082 hBA X ≤ w629082 hBA Y :=
  w025580.1 (by rw [w799046, w799046]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.w843690 {N : v747052.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.w581994 ι) = (φ.app κ A).w581994 ι := by rw [Sub.w581994, φ.w884161, φ.w683917, Sub.w581994]
theorem Hom.v636127 {N : v747052.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (v728589 A B hBA).Hom (v728589 A' B' h'),
      ∀ ι [Fintype ι] S, w062822 (ψ.app ι S) = φ.app _ (w062822 S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (v728589 A B hBA).Sub ι), ∃ T : (v728589 _ _ h').Sub ι, w062822 T = φ.app _ (w062822 S) :=
    fun ι _ S => ⟨_, w384060 ((φ.w843690 B).ge.trans (φ.mono (w011427 S)))
      ((φ.mono (w146506 S)).trans (φ.w843690 A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => w066965 ?_⟩,
    fun S T => w066965 ?_⟩, w066965 ?_, w066965 ?_⟩,
    fun t S => w066965 ?_, fun t S => w066965 ?_⟩, lift⟩
  · simp only [lift, w440324, w107827]
  · simp only [lift, w217782, w102243]
  · simp only [lift, w388016, w843690]
  · simp only [lift, w643156, w843690]
  · refine (lift _ _).trans ?_
    rw [w079292, w079292, w107827, φ.w169061, w843690]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [w956593, w956593, w102243, φ.w884161, w843690]
    exact congrArg (fun X => Sub.v663963 _ X ⊓ _) (lift _ S).symm
theorem w696799.v636127 {G : Type} [Group G] (a : w696799 G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : w696799 G (v728589 A B hBA),
      ∀ g ι [Fintype ι] S, w062822 ((b.hom g).app ι S) = (a.hom g).app _ (w062822 S) := by
  choose ψ hψ using fun g => (a.hom g).v636127 hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => w066965 ?_, fun g h ι _ S => w066965 ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end w599178
theorem Hom.w245750 {I : Type} {N N' : I → v747052.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (v361912 N).Hom (v361912 N'), ∀ ι [Fintype ι] S, Φ.app ι (w816899 S) = w816899 fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => w067320 (N := N) i
  exact ⟨Hom.w870400 fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.w794388, Hom.v179357, hπ]⟩
end v747052

end w357961
