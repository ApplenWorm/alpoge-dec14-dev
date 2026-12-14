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
  Submodule.map_mono h

def Sub.v240138 (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem w552759 (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    v089970 M.W t (fun i => f (x i)) = fun k => f (v089970 M.W t x k) := by
  funext k
  simp [w830422]

theorem v968609.w050415 {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.v240138 f) {S : M.Sub ι}
    (hS : v968609 𝒰 ι S) : S.v240138 f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.v860310.1 hx, Sub.v860310]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.v041526.1 hx
    exact Sub.v041526.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, w552759 f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.v205885, w552759]
    exact a _ hx

theorem Sub.w435253 {e : M.w775052} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.v945542 e ⊤) ⊔ (S ⊓ Sub.v945542 (1 - e) ⊤) ↔ S.v240138 e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.v041526.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.v041526.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end v747052

namespace w322504
open w903466 v747052
variable {R : Type} [CommRing R] {M N : w322504.{u} R} {ι : Type} [Fintype ι]

theorem w140851 {f : M.tov747052.w775052} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    w553964 (S.v945542 f : M.Sub Unit) = w553964 S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.v663963 (w996693 R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.w336600
  have left : G.map (w996693 R Sum.inl) = S := Sub.ext fun y => Sub.w708436.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (w996693 R Sum.inr) = S.v945542 f := Sub.ext fun y => Sub.w708436.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have w162849 : G ⊓ Sub.v663963 (w996693 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.v860310.1 (Sub.w336600.1 hx.2)) ())
  have w610845 : G ⊓ Sub.v663963 (w996693 R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.v860310.1 (Sub.w336600.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := w361357 (w996693 R Sum.inl) G
  have h₂ := w361357 (w996693 R Sum.inr) G
  rw [left, w162849] at h₁
  rw [right, w610845] at h₂
  linarith

theorem w758698 {f : M.tov747052.w775052} (hf : Function.Bijective f.1) : ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).v240138 f.1 := by
  have top : Sub.v945542 f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.v945542 f (A ⊓ B) = A.v945542 f ⊓ B.v945542 f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.v945542 f, fun _ _ => Sub.w316784 f⟩
  refine ⟨w560912.v470658 F (w140851 hf.1) top, Isometry.of_dist_eq (w560912.w269363 F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine w560912.ext (funext fun a => w481802 ?_ (w140851 hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section w056596
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem w872098 {S : M.Sub ι} (h : v968609 𝒰 ι S) : S ∈ M.w056596 𝒰 ι := fun ε hε => ⟨S, h, by rwa [w919496.w445792]⟩

theorem w002112 {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.w056596 𝒰 ι, w919496.v560712 S T < ε) : S ∈ M.w056596 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [w919496.w654087 S T B]⟩

theorem w885135 (h : 𝒰 ⊆ 𝒰') : M.w056596 𝒰 ι ⊆ M.w056596 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.tov747052.Hom N.tov747052} (hφ : ∀ S : M.Sub ι, w553964 (M := N) (φ.app ι S) = w553964 S)
include hφ

theorem w050228 (S T : M.Sub ι) : w919496.v560712 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ w919496.v560712 S T :=
  w919496.w446086 (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem w197793 (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.w056596 𝒰 ι) : φ.app ι S ∈ N.w056596 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.v333374 (fun U hU => .gen (h U hU)) hB.1, (w050228 hφ S B).trans_lt hB.2⟩
end w056596

theorem w649977 {𝒰 : Set (M.Sub Unit)} {φ : M.tov747052.Hom M.tov747052} (hφ : ∀ S : M.Sub ι, w553964 (φ.app ι S) = w553964 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.w056596 𝒰 ι) : φ.app ι S = S := by
  refine w919496.w015167 (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (w919496.w678893 _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.w559839 (ψ := Hom.v011996 _) h hB
  have h₁ := w050228 hφ S B
  have h₂ := w919496.w654087 (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [w919496.w640794 B S] at h₂
  linarith

section w746031
variable {x x' : M.F} (h : w560912.w880964 x x') (hm : x.v463997 = 0)
include h hm

theorem w859260 : ∃ E : Set M.tov747052.w775052, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, w560912.w911999 x x' S ↔ ∀ e ∈ E, S.v240138 e.1 := by
  choose e he h₁ h₂ using v420153 h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [w584887 h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.w435253 (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.w435253 (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem w092001 {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, w560912.w911999 x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.w056596 𝒰 Unit) : w560912.w911999 x x' S := by
  obtain ⟨E, -, hE⟩ := w859260 h hm
  refine (w064423 x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨w560912.v777704 B, (hE B).2 fun e he => hB.w050415 fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← w560912.w403311] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end w746031

theorem w509215 {K : Type} [Field K] {M : w322504.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : w560912.w880964 n n') (hn : n.v463997 = 0) (hm : w560912.w880964 m m') (km : w560912.w746031 n n' m) (w881635 : w560912.w746031 n n' m')
    (w983981 : w560912.w746031 n n' y) : w560912.w746031 n n' (v767560.proj {z | w478944 m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := w859260 h hn
  refine fun a => (hE _).2 fun e he => ?_
  have w221971 : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.tov747052.w775052 := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, w221971] <;> match_scalars <;> field_simp <;> ring
  have w050415 : ∀ S : M.Sub Unit, S.v240138 f.1 ↔ S.v240138 e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := w758698 bij
  have w403448 : ∀ z, w560912.w746031 n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (w050415 _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := w403448 0 ((h.w584887 0).2 (w858241 n n'))
  have cc := w076971 hm
  have hp : w478944 m m' (v767560.proj {z | w478944 m m' z} y) := v767560.w441289 cc y
  refine (w050415 _).1 ((fix _).1 (v767560.w024543 cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, w478944, ← w403448 m km, ← w403448 m' w881635, w723331 iso zero, w723331 iso zero, w403448 m km,
      w403448 m' w881635]
  · nth_rw 1 [← w403448 y w983981]
    exact (iso.dist_eq _ _).le
end w322504

end w357961
