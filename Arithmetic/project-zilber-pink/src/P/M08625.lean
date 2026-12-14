module

public import P.M32817

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w921888
open w322504 v747052

variable {K : Type} [Field K] {M : w322504.{0} K} {κ : Type} [Fintype κ]

structure w156643 (A : M.Sub κ) (c : ℝ) where
  N : w322504.{0} K
  rep : N.tov747052.W →ₗ[K] (κ → M.tov747052.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  w647621 : ∀ S, w553964 (lift S) = c * w553964 (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.tov747052.w775052, A.w499642 t ≤ A →
    ∃ g : N.tov747052.w775052, ∀ y, rep (g.1 y) = w965147 t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev w658416 : w322504.{0} K := M.tow961244.v728589 A ⊥ bot_le (w306537 _ _)

def w715461 : (w658416 A).tov747052.W →ₗ[K] (κ → M.tov747052.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem w177997 (y : (w658416 A).tov747052.W) : ∃ x : A.1, Submodule.Quotient.mk x = y := by
  exact Submodule.Quotient.mk_surjective _ y

theorem w485386 : Function.Injective (w715461 A) := by
  rintro ⟨x⟩ ⟨_⟩ e
  exact congrArg _ (Subtype.ext e)

def w289478 (S : M.Sub Unit) : (w658416 A).Sub Unit :=
  w961244.v163401 bot_le (w306537 _ _) ((S.pow κ).w581994 Unit)

theorem w743766 (S : M.Sub Unit) : w961244.lift (w289478 A S) = (S.pow κ ⊓ A).w581994 Unit := by
  have e : (S.pow κ).w581994 Unit ⊓ A.w581994 Unit = (S.pow κ ⊓ A).w581994 Unit :=
    Sub.ext fun x => by simp only [Sub.v105341, Submodule.mem_inf, Sub.w538399, forall_and]
  rw [w289478, w961244.w245937, e, sup_eq_left.2 fun _ hx =>
    Sub.w538399.2 fun i => bot_le (a := S.pow κ ⊓ A) (Sub.w538399.1 hx i)]

theorem w374191 (S : M.Sub Unit) (y : Unit → (w658416 A).tov747052.W) :
    y ∈ (w289478 A S).1 ↔ ∀ k, (fun _ : Unit => w715461 A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := w177997 A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have e : (fun p : Unit × κ => x.1 p.2) ∈ (w961244.lift (w289478 A S)).1 ↔
      (fun _ : Unit => Submodule.Quotient.mk x) ∈ (w289478 A S).1 :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => x.2, h⟩⟩
  refine e.symm.trans ?_
  rw [w743766, Sub.w538399]
  simp only [Sub.v105341, Submodule.mem_inf, Sub.v998217, x.2, and_true, forall_const]
  rfl

theorem w480961 (S : M.Sub Unit) : w553964 (w289478 A S) = w553964 (S.pow κ ⊓ A) := by
  rw [w961244.w262762, w743766, w924590.w372884, Fintype.card_unit, Nat.cast_one, one_mul]
  rfl

theorem w832489 (t : Matrix κ κ M.tov747052.w775052) (ht : A.w499642 t ≤ A) :
    ∃ g : (w658416 A).tov747052.w775052, ∀ y, w715461 A (g.1 y) = w965147 t (w715461 A y) := by
  obtain ⟨g, hg⟩ := w187899 bot_le t ht (by rintro _ ⟨x, rfl : x = 0, rfl⟩; exact map_zero _)
  exact ⟨g, by rintro ⟨x⟩; exact congrArg (w715461 A) (hg x)⟩

theorem w931817 (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (w156643 A c) := by
  refine ⟨{
    N := (w658416 A).v746314 c hc
    rep := w715461 A
    inj := w485386 A
    rep_mem := fun y => ?_
    lift := w289478 A
    mem_lift := w374191 A
    w647621 := fun S => (w322504.w744236 _ c hc _).trans (by rw [w480961])
    op := w832489 A }⟩
  obtain ⟨x, rfl⟩ := w177997 A y
  exact x.2
end Construction

namespace w156643
variable {A : M.Sub κ} {c : ℝ} (Z : w156643 A c)

theorem v451103 (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' := by
  exact Sub.ext fun y => by simp only [Sub.v105341, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem v377980 : Z.lift ⊤ = ⊤ := by
  exact Sub.ext fun y => by simp [Z.mem_lift]

theorem w673703 {g g' : Z.N.tov747052.w775052} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' := by
  exact Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem w534050 (hc : 0 ≤ c) (S : M.Sub Unit) : w553964 (Z.lift S) ≤ c * (Fintype.card κ * w553964 S) := by
  rw [Z.w647621, ← w814998]
  exact mul_le_mul_of_nonneg_left (w367611.monotone inf_le_left) hc

theorem w442007 (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * w553964 S) ≤ w553964 (Z.lift S) := by
  rw [Z.w647621, ← w814998]
  refine mul_le_mul_of_nonneg_left ((w367611.monotone fun y hy =>
    (Sub.w708436 (A := S.pow κ ⊓ A)).2
    ⟨Function.extend f y 0, ⟨Sub.v998217.2 fun k => ?_, hA _ fun k => Function.extend_apply' _ _ _⟩,
      funext (hf.extend_apply y 0)⟩).trans (w300050 (w996693 K f) _)) hc
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hk
    rw [hf.extend_apply]
    exact Sub.v998217.1 hy i
  · rw [Function.extend_apply' _ _ _ hk]
    exact S.1.zero_mem
end w156643

end w357961.w560388.w779380.w921888
