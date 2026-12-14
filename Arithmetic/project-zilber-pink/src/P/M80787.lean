module

public import P.M52415

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M N P : v747052.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B :=
  Subtype.ext (Submodule.ext h)
theorem v186788 {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem v105341 (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem v836936 (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem v909321 : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem v254729 : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem v279948 (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (v089970 M.W t) := rfl
@[simp] theorem w790898 (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.v663963 t).1 = B.1.comap (v089970 M.W t) := rfl
theorem v501117 {t : Matrix κ ι R} {A : M.Sub ι} {y} :
    y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, v089970 M.W t x = y := Iff.rfl
theorem v205885 {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.v663963 t).1 ↔ v089970 M.W t x ∈ B.1 :=
  Iff.rfl
theorem w509559 {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.w530411 B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem v089462 {A : J → M.Sub ι} {x} : x ∈ (Sub.v361912 A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem v998217 {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem w972515 {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.v345744 v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  refine ⟨fun ⟨y, hy, hx⟩ => ⟨y (), hy, ?_⟩, fun ⟨w, hw, hx⟩ => ⟨_, hw, ?_⟩⟩ <;>
    · subst hx; funext i; simp [w830422]
instance : IsModularLattice (M.Sub ι) :=
  ⟨fun {_ y _} h => sup_inf_le_assoc_of_le (α := Submodule R (ι → M.W)) y.1 h⟩
theorem w797022 (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 := by
  induction s using Finset.cons_induction <;> simp [*]
theorem w257107 (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 := by
  induction s using Finset.cons_induction <;> simp [*]

theorem v144200 (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.v663963 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem w122697 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.v663963 t :=
  v144200 t _ _
theorem v146988 (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (v144200 t).monotone_l h
theorem v698166 (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.v663963 t ≤ B.v663963 t :=
  (v144200 t).monotone_u h
theorem v732127 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t :=
  (v144200 t).l_sup
theorem v584414 (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).v663963 t = A.v663963 t ⊓ B.v663963 t :=
  (v144200 t).u_inf
@[simp] theorem v985778 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (v144200 t).l_bot
@[simp] theorem v726718 (t : Matrix κ ι R) : (⊤ : M.Sub κ).v663963 t = ⊤ := (v144200 t).u_top
theorem v708928 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map s = A.map (s * t) :=
  Subtype.ext (by simp [w108821, Submodule.map_comp])
theorem v915491 (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) :
    (C.v663963 s).v663963 t = C.v663963 (s * t) :=
  Subtype.ext (by simp [w108821, Submodule.comap_comp])
@[simp] theorem v117787 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A :=
  Subtype.ext (by simp)
@[simp] theorem w814341 [DecidableEq ι] (A : M.Sub ι) : A.v663963 (1 : Matrix ι ι R) = A :=
  Subtype.ext (by simp)
@[simp] theorem w679744 (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ :=
  Subtype.ext (by simp)
@[simp] theorem v306500 (B : M.Sub κ) : B.v663963 (0 : Matrix κ ι R) = ⊤ :=
  Subtype.ext (by simp)
theorem w394889 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    (A ⊓ B.v663963 t).map t = A.map t ⊓ B := by
  ext y
  aesop
theorem v116500 (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.v663963 t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← w394889, top_inf_eq]
theorem v466605 (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).v663963 t = A ⊔ (⊥ : M.Sub κ).v663963 t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem w922803 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : t * s = 1) (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.v663963 s := by
  ext y
  rw [v501117, v205885]
  exact ⟨fun ⟨x, hx, e⟩ => by rwa [← e, w240270, h', v834731],
    fun hy => ⟨_, hy, by rw [w240270, h, v834731]⟩⟩
theorem w336600 {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.v663963 (w996693 R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [v205885, w491894]
theorem w708436 {f : κ → ι} {A : M.Sub ι} {y} :
    y ∈ (A.map (w996693 R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [v501117, w491894]
theorem w747032 (A : M.Sub ι) (B : M.Sub κ) :
    A.w530411 B = A.v663963 (w996693 R Sum.inl) ⊓ B.v663963 (w996693 R Sum.inr) :=
  Subtype.ext (by simp only [v105341, w790898, w747602]; rfl)
theorem v288430 (A : J → M.Sub ι) :
    Sub.v361912 A = Finset.univ.inf fun j => (A j).v663963 (w996693 R fun i => (i, j)) := by
  ext x
  simp [v089462, w257107]
  rfl
theorem v795506 (U : M.Sub Unit) :
    U.pow ι = Finset.univ.inf fun i => U.v663963 (w996693 R fun _ : Unit => i) := by
  ext x
  simp [v998217, w257107]
  rfl
theorem w175913 {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') :
    A.w530411 B ≤ A'.w530411 B' := by
  simpa only [w747032] using inf_le_inf (v698166 _ h) (v698166 _ h')
theorem v571246 {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.v361912 A ≤ Sub.v361912 B :=
  v186788.2 fun _ hx => v089462.2 fun j => v186788.1 (h j) (v089462.1 hx j)
theorem w671133 {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  v186788.2 fun _ hx => v998217.2 fun i => v186788.1 h (v998217.1 hx i)
theorem w766337 (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.v345744 v ≤ V.v345744 v := v146988 _ h
@[simp] theorem w898956 : (⊤ : M.Sub ι).w530411 (⊤ : M.Sub κ) = ⊤ := by ext x; simp [w509559]
@[simp] theorem w003661 : Sub.v361912 (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := by ext x; simp [v089462]
@[simp] theorem w594939 : (⊤ : M.Sub Unit).pow ι = ⊤ := by ext x; simp [v998217]
@[simp] theorem w115546 : (⊥ : M.Sub ι).w530411 (⊥ : M.Sub κ) = ⊥ := by
  ext x; simp [w509559, funext_iff, Sum.forall]
@[simp] theorem w843876 : Sub.v361912 (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := by
  ext x; simp [v089462, funext_iff, forall_comm (α := J)]
@[simp] theorem w263093 : (⊥ : M.Sub Unit).pow ι = ⊥ := by ext x; simp [v998217, funext_iff]
theorem w353628 (A A' : M.Sub ι) (B B' : M.Sub κ) :
    A.w530411 B ⊓ A'.w530411 B' = (A ⊓ A').w530411 (B ⊓ B') := by
  ext x; simp only [v105341, Submodule.mem_inf, w509559]; tauto
theorem w110780 (A B : J → M.Sub ι) : (Sub.v361912 fun j => A j ⊓ B j) = Sub.v361912 A ⊓ Sub.v361912 B := by
  ext x; simp only [v105341, Submodule.mem_inf, v089462, forall_and]
theorem w620820 (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι := by
  ext x; simp only [v105341, Submodule.mem_inf, v998217, forall_and]
theorem w875400 (A B : J → M.Sub ι) : (Sub.v361912 fun j => A j ⊔ B j) = Sub.v361912 A ⊔ Sub.v361912 B := by
  refine le_antisymm (v186788.2 fun x hx => ?_)
    (sup_le (v571246 fun _ => le_sup_left) (v571246 fun _ => le_sup_right))
  choose a ha b hb hab using fun j => Submodule.mem_sup.1 (v089462.1 hx j)
  refine Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, v089462.2 ha, fun p => b p.2 p.1, v089462.2 hb, ?_⟩
  exact funext fun p => congrFun (hab p.2) p.1
theorem w890520 (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (v186788.2 fun x hx => ?_)
    (sup_le (w671133 le_sup_left) (w671133 le_sup_right))
  choose a ha b hb hab using fun i => Submodule.mem_sup.1 (v998217.1 hx i)
  refine Submodule.mem_sup.2 ⟨fun i => a i (), v998217.2 ha, fun i => b i (), v998217.2 hb, ?_⟩
  exact funext fun i => congrFun (hab i) ()
theorem w264073 (A A' : M.Sub ι) (B B' : M.Sub κ) :
    (A ⊔ A').w530411 (B ⊔ B') = A.w530411 B ⊔ A'.w530411 B' := by
  refine le_antisymm (v186788.2 fun x hx => ?_)
    (sup_le (w175913 le_sup_left le_sup_left) (w175913 le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 (w509559.1 hx).1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 (w509559.1 hx).2
  refine Submodule.mem_sup.2
    ⟨Sum.elim a b, w509559.2 ⟨ha, hb⟩, Sum.elim a' b', w509559.2 ⟨ha', hb'⟩, ?_⟩
  exact funext (Sum.rec (congrFun e) (congrFun e'))
theorem w818639 (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) :
    (U.v345744 v).map t = U.v345744 (t.mulVec v) := by
  simp only [Sub.v345744, v708928]
  rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact DFunLike.ext _ _ (h ι)
protected def v011996 (M : v747052.{u} R) : M.Hom M :=
  ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  w169061 t A := by simp [φ.w169061, ψ.w169061]
  w884161 t A := by simp [φ.w884161, ψ.w884161]
@[simp] theorem v785965 (A : M.Sub ι) : (Hom.v011996 M).app ι A = A := rfl
@[simp] theorem v179357 (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) :
    (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem w102243 (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := map_inf _ _ _
@[simp] theorem w107827 (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := map_sup _ _ _
@[simp] theorem w922136 : φ.app ι ⊤ = ⊤ := map_top _
@[simp] theorem w696044 : φ.app ι ⊥ = ⊥ := map_bot _
theorem w710231 (s : Finset J) (A : J → M.Sub ι) :
    φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) := map_finset_sup _ _ _
theorem w801567 (s : Finset J) (A : J → M.Sub ι) :
    φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) := map_finset_inf _ _ _
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem w077665 (A : M.Sub ι) (B : M.Sub κ) :
    φ.app _ (A.w530411 B) = (φ.app ι A).w530411 (φ.app κ B) := by
  simp only [Sub.w747032, w102243, φ.w884161]
theorem w683917 (A : J → M.Sub ι) : φ.app _ (Sub.v361912 A) = Sub.v361912 fun j => φ.app ι (A j) := by
  simp only [Sub.v288430, w801567, φ.w884161]
theorem w048967 (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.v795506, w801567, φ.w884161]
theorem w294839 (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.v345744 v) = (φ.app Unit U).v345744 v :=
  φ.w169061 _ _
theorem v333374 {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, v968609 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : v968609 𝒰 ι A) : v968609 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | _ => simp only [w696044, w102243, w107827, φ.w169061, φ.w884161]; constructor <;> assumption
theorem w559839 {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : v968609 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | _ => simp [*, φ.w169061, ψ.w169061, φ.w884161, ψ.w884161]
end Hom

namespace v968609
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : v968609 𝒰 ι ⊤ := by
  simpa using v968609.comap (𝒰 := 𝒰) (0 : Matrix ι ι R) (v968609.bot ι)
theorem v109439 (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, v968609 𝒰 ι (A j)) :
    v968609 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => .sup a b) h
theorem v592613 (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, v968609 𝒰 ι (A j)) :
    v968609 𝒰 ι (s.inf A) :=
  Finset.inf_induction (top ι) (fun _ a _ b => .inf a b) h
theorem w530411 {A : M.Sub ι} {B : M.Sub κ} (a : v968609 𝒰 ι A) (b : v968609 𝒰 κ B) :
    v968609 𝒰 _ (A.w530411 B) := by
  rw [Sub.w747032]
  exact .inf (.comap _ a) (.comap _ b)
theorem v361912 {A : J → M.Sub ι} (h : ∀ j, v968609 𝒰 ι (A j)) : v968609 𝒰 _ (Sub.v361912 A) := by
  rw [Sub.v288430]
  exact v592613 _ fun j _ => .comap _ (h j)
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, v968609 𝒱 Unit U) {A : M.Sub ι}
    (hA : v968609 𝒰 ι A) : v968609 𝒱 ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | _ => constructor <;> assumption
end v968609

namespace w696799
variable {G : Type} [Group G] (a : w696799 G M)
@[simp] theorem v392018 (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem v886177 (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def v743860 (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.v392018 g
  right_inv := a.v886177 g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem w200014 (g : G) (A : M.Sub ι) : a.v743860 g ι A = (a.hom g).app ι A := rfl
def v663963 {H : Type} [Group H] (f : H →* G) : w696799 H M where
  hom h := a.hom (f h)
  one ι _ A := by simp [a.one]
  mul g h ι _ A := by simp [a.mul]
end w696799
end v747052

end w357961
