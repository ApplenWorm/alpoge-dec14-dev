module

public import P.M09775
public import P.M23373
public import P.M38654
public import P.M95519

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.w316784 (f : M.w775052) {A B : M.Sub ι} (h : A ≤ B) : A.v945542 f ≤ B.v945542 f :=
  Submodule.map_mono (f := LinearMap.compLeft f.1 ι) h

def Sub.v240138 (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem w552759 (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    v089970 M.W t (fun i => f (x i)) = fun k => f (v089970 M.W t x k) := by
  funext k
  simp [w830422, map_sum, map_smul]

theorem v968609.w050415 {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.v240138 f)
    {S : M.Sub ι} (hS : v968609 𝒰 ι S) : S.v240138 f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot ι => simp_all [Sub.v240138, Submodule.mem_bot, funext_iff]
  | inf _ _ hA hB => exact fun x hx => ⟨hA x hx.1, hB x hx.2⟩
  | sup _ _ hA hB =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simpa [Pi.add_def] using Submodule.add_mem_sup (hA a ha) (hB b hb)
  | map t _ hA => exact fun _ ⟨y, hy, e⟩ => e ▸ ⟨_, hA y hy, w552759 f t y⟩
  | comap t _ hB => exact fun x hx => by simpa [w552759] using hB _ hx

theorem Sub.w435253 {e : M.w775052} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.v945542 e ⊤) ⊔ (S ⊓ Sub.v945542 (1 - e) ⊤) ↔ S.v240138 e.1 := by
  rw [← w388351 he S]
  exact ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ => hy ▸ h x hx⟩
end v747052

namespace w322504
open w903466 v747052
variable {R : Type} [CommRing R] {M N : w322504.{u} R} {ι : Type} [Fintype ι]

theorem w140851 {f : M.tov747052.w775052} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    w553964 (S.v945542 f : M.Sub Unit) = w553964 S := by
  have hk : v747052.Sub.w884235 f (⊥ : M.Sub Unit) = ⊥ := by
    ext x
    simp [v747052.Sub.w100211, funext_iff, map_eq_zero_iff _ hf, Submodule.mem_bot]
  rw [w193360 f S, hk, inf_bot_eq, w629957, add_zero]

private theorem w512877 {f : M.tov747052.w775052} {φ : M.tov747052.Hom M.tov747052} (hφ : w289513 φ)
    (happ : ∀ A : M.Sub Unit, φ.app Unit A = A.v945542 f) (y : M.F) :
    w842033 φ (hφ Unit) y = y ↔ ∀ a, (y.step a).v240138 f.1 := by
  constructor
  · intro hy a x hx
    rw [← hy, w829031, happ]
    exact ⟨x, hx, rfl⟩
  · refine fun H => w560912.w014939 dense_univ fun a _ => ?_
    rw [w829031, happ]
    exact eq_of_le_of_not_lt (fun _ ⟨x, hx, hy⟩ => hy ▸ H a x hx) fun hlt =>
      (w367611 hlt).ne (happ _ ▸ hφ Unit _)

private theorem w558129 {f : M.tov747052.w775052} (hf : Function.Bijective f.1) :
    M.tov747052.w689323 (LinearEquiv.ofBijective f.1 hf).symm.toLinearMap := by
  refine ⟨((v747052.v076777 f).v663963 (w996693 R Sum.swap)).1, ((v747052.v076777 f).v663963 (w996693 R Sum.swap)).2,
    fun x => ?_⟩
  change v089970 M.W (w996693 R Sum.swap) x ∈ (v747052.v076777 f).1 ↔ _
  rw [v747052.v714250, w491894]
  simp [LinearEquiv.eq_symm_apply, eq_comm]

private def w160366 {f : M.tov747052.w775052} (hf : Function.Bijective f.1) : M.tov747052.w775052ˣ where
  val := f
  inv := ⟨_, w558129 hf⟩
  val_inv := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).apply_symm_apply)
  inv_val := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).symm_apply_apply)

theorem w758698 {f : M.tov747052.w775052} (hf : Function.Bijective f.1) :
    ∃ φ : M.F → M.F, Isometry φ ∧ ∀ y, φ y = y ↔ ∀ a, (y.step a).v240138 f.1 := by
  obtain ⟨φ, hφ, happ⟩ := w322504.w353791 (w160366 hf)
  exact ⟨w842033 φ (hφ Unit), w483992 _ _, w512877 hφ (happ Unit)⟩

private theorem w066692 {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} {φ : M.tov747052.Hom N.tov747052}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : v968609 𝒰 ι S) : v968609 𝒱 ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact v968609.gen (h _ hU)
  | bot κ => exact map_bot (φ.app κ) ▸ v968609.bot κ
  | inf _ _ hA hB => simpa only [InfHomClass.map_inf] using v968609.inf hA hB
  | sup _ _ hA hB => simpa only [SupHomClass.map_sup] using v968609.sup hA hB
  | map t _ hA => exact φ.w169061 t _ ▸ v968609.map t hA
  | comap t _ hB => exact φ.w884161 t _ ▸ v968609.comap t hB

private theorem w582135 {𝒰 : Set (M.Sub Unit)} {φ : M.tov747052.Hom M.tov747052}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U)
    {S : M.Sub ι} (hS : v968609 𝒰 ι S) : φ.app ι S = S := by
  induction hS with
  | gen hU => exact h _ hU
  | bot κ => exact (φ.app κ).map_bot'
  | inf _ _ hA hB => simp [hA, hB]
  | sup _ _ hA hB => simp [hA, hB]
  | map t _ hA => exact (φ.w169061 t _).trans (congrArg _ hA)
  | comap t _ hB => exact (φ.w884161 t _).trans (congrArg _ hB)

section w056596
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem w872098 {S : M.Sub ι} (h : v968609 𝒰 ι S) : S ∈ M.w056596 𝒰 ι := w684433 h

theorem w002112 {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.w056596 𝒰 ι, w919496.v560712 S T < ε) : S ∈ M.w056596 𝒰 ι :=
  w056596.v417229 h

theorem w885135 (h : 𝒰 ⊆ 𝒰') : M.w056596 𝒰 ι ⊆ M.w056596 𝒰' ι :=
  w056596.mono fun _ hU => w684433 (v968609.gen (h hU))

variable {φ : M.tov747052.Hom N.tov747052} (hφ : ∀ S : M.Sub ι, w553964 (M := N) (φ.app ι S) = w553964 S)
include hφ

theorem w050228 (S T : M.Sub ι) :
    w919496.v560712 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ w919496.v560712 S T := by
  simp only [w919496.v560712, w230914, ← map_sup (φ.app ι), ← map_inf (φ.app ι), hφ, le_refl]

theorem w197793 (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.w056596 𝒰 ι) :
    φ.app ι S ∈ N.w056596 𝒱 ι := by
  intro ε hε
  obtain ⟨B, hB, hd⟩ := hS ε hε
  exact ⟨_, w066692 h hB, (w050228 hφ S B).trans_lt hd⟩
end w056596

theorem w649977 {𝒰 : Set (M.Sub Unit)} {φ : M.tov747052.Hom M.tov747052}
    (hφ : ∀ S : M.Sub ι, w553964 (φ.app ι S) = w553964 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.w056596 𝒰 ι) : φ.app ι S = S := by
  refine w919496.w015167
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (w919496.w678893 _ _))
  obtain ⟨B, hB, hd⟩ := hS (ε / 2) (by positivity)
  have h1 := w582135 h hB ▸ w050228 hφ S B
  linarith [w919496.w654087 (φ.app ι S) B S, w919496.w640794 B S]

private theorem w341185 {A B S : M.Sub ι}
    (h : ∀ ε > 0, ∃ T : M.Sub ι, T = (T ⊓ A) ⊔ (T ⊓ B) ∧ w919496.v560712 S T < ε) :
    S = (S ⊓ A) ⊔ (S ⊓ B) := by
  refine w919496.w015167
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (w919496.w678893 _ _))
  obtain ⟨T, hT, hd⟩ := h (ε / 3) (by positivity)
  have k := hT.symm ▸ w919496.w452387 (S ⊓ A) (T ⊓ A) (S ⊓ B) (T ⊓ B)
  linarith [w919496.w678893 (S ⊓ A ⊓ (S ⊓ B)) (T ⊓ A ⊓ (T ⊓ B)), w919496.w899867 S T A,
    w919496.w899867 S T B, w919496.w654087 S T ((S ⊓ A) ⊔ (S ⊓ B)),
    w919496.w640794 T ((S ⊓ A) ⊔ (S ⊓ B))]

section w746031
variable {x x' : M.F} (h : w560912.w880964 x x') (hm : x.v463997 = 0)
include h hm

theorem w859260 : ∃ E : Set M.tov747052.w775052, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, w560912.w911999 x x' S ↔ ∀ e ∈ E, S.v240138 e.1 := by
  refine ⟨Set.range fun p : {a // x.v008408 {a} = 0} => (v420153 h p.1 p.2).choose,
    Set.forall_mem_range.2 fun p => (v420153 h p.1 p.2).choose_spec.1, fun S => ?_⟩
  rw [w584887 h hm S, Set.forall_mem_range, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨he, h1, h2⟩ := (v420153 h a ha).choose_spec
  rw [← v747052.Sub.w435253 he, h1, h2]

theorem w092001 {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, w560912.w911999 x x' U)
    {S : M.Sub Unit} (hS : S ∈ M.w056596 𝒰 Unit) : w560912.w911999 x x' S := by
  rw [w584887 h hm]
  intro a ha
  refine w341185 fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hS ε hε
  have hk := w029264 h h𝒰 hB
  rw [w530824, w530824] at hk
  exact ⟨B, (w584887 h hm B).1 hk a ha, hd⟩
end w746031

private theorem w803079 {K : Type} [Field K] {M : w322504.{u} K} {e : M.tov747052.w775052}
    (he : e * e = e) {a b : K} (h : a + b + a * b = 0) : (1 + a • e) * (1 + b • e) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he]
  linear_combination (norm := module) h • e

private def w708618 {K : Type} [Field K] {M : w322504.{u} K} (e : M.tov747052.w775052) (he : e * e = e)
    {α : K} (h₀ : α ≠ 0) : M.tov747052.w775052ˣ where
  val := 1 + (α - 1) • e
  inv := 1 + (α⁻¹ - 1) • e
  val_inv := w803079 he (by field_simp; ring)
  inv_val := w803079 he (by field_simp; ring)

private theorem w869963 {K : Type} [Field K] {M : w322504.{u} K} {e : M.tov747052.w775052}
    (he : e * e = e) {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) (S : M.Sub Unit) :
    S.v240138 (w708618 e he h₀).1.1 ↔ S.v240138 e.1 := by
  refine forall₂_congr fun x hx => Iff.trans ?_
    ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁)))
  convert Iff.rfl using 2
  ext
  simp [w708618]

theorem w509215 {K : Type} [Field K] {M : w322504.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1)
    {n n' m m' y : M.F} (h : w560912.w880964 n n') (hn : n.v463997 = 0) (hm : w560912.w880964 m m')
    (km : w560912.w746031 n n' m) (w881635 : w560912.w746031 n n' m')
    (w983981 : w560912.w746031 n n' y) : w560912.w746031 n n' (v767560.proj {z | w478944 m m' z} y) := by
  obtain ⟨E, hE, w348608⟩ := w859260 h hn
  have hK := w076971 hm
  refine fun a => (w348608 _).2 fun e he => ?_
  obtain ⟨φ, hφ, happ⟩ := w322504.w353791 (w708618 e (hE e he) h₀)
  have fix : ∀ z : M.F, w560912.w746031 n n' z → w842033 φ (hφ Unit) z = z := fun z hz =>
    (w512877 hφ (happ Unit) z).2 fun b =>
      (w869963 (hE e he) h₀ h₁ _).2 ((w348608 _).1 (hz b) e he)
  have w582045 : w842033 φ (hφ Unit) (v767560.proj {z | w478944 m m' z} y) ∈ {z | w478944 m m' z} := by
    show w530770 _ m + w530770 _ m' = 0
    rw [← fix m km, ← fix m' w881635, w948989, w948989, fix m km, fix m' w881635]
    exact v767560.w441289 hK y
  have d := fix y w983981 ▸ (w483992 φ (hφ Unit)).dist_eq y (v767560.proj {z | w478944 m m' z} y)
  exact (w869963 (hE e he) h₀ h₁ _).1 <|
    ((w512877 hφ (happ Unit)) _).1 (v767560.w024543 hK w582045 d.le) a
end w322504

end w357961
