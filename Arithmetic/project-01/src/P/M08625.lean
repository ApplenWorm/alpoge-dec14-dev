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
  op : ∀ t : Matrix κ κ M.tov747052.w775052, A.w499642 t ≤ A → ∃ g : N.tov747052.w775052, ∀ y, rep (g.1 y) = w965147 t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev w658416 : w322504.{0} K := M.tow961244.v728589 A ⊥ bot_le (w306537 _ _)

def w715461 : (w658416 A).tov747052.W →ₗ[K] (κ → M.tov747052.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem w177997 (y : (w658416 A).tov747052.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem w485386 : Function.Injective (w715461 A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := w177997 A y
  obtain ⟨x', rfl⟩ := w177997 A y'
  exact congrArg _ (Subtype.ext e)

def w289478 (S : M.Sub Unit) : (w658416 A).Sub Unit := w961244.v163401 bot_le (w306537 _ _) ((S.pow κ).w581994 Unit)

theorem w743766 (S : M.Sub Unit) : w961244.lift (w289478 A S) = (S.pow κ ⊓ A).w581994 Unit := by
  have bot : (⊥ : M.Sub κ).w581994 Unit ≤ (S.pow κ).w581994 Unit ⊓ A.w581994 Unit := fun x hx =>
    ⟨Sub.w538399.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.w538399.1 hx i),
      Sub.w538399.2 fun i => (bot_le : ⊥ ≤ A) (Sub.w538399.1 hx i)⟩
  rw [w289478, w961244.w245937, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.v105341, Submodule.mem_inf, Sub.w538399, forall_and]

theorem w374191 (S : M.Sub Unit) (y : Unit → (w658416 A).tov747052.W) :
    y ∈ (w289478 A S).1 ↔ ∀ k, (fun _ : Unit => w715461 A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := w177997 A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (w289478 A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (w961244.lift (w289478 A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [w743766, Sub.w538399]
  exact ⟨fun h => Sub.v998217.1 (h ()).1, fun h _ => ⟨Sub.v998217.2 h, x.2⟩⟩

theorem w480961 (S : M.Sub Unit) : w553964 (w289478 A S) = w553964 (S.pow κ ⊓ A) := by
  rw [w961244.w262762, w743766, M.w372884, w553964]
  simp

theorem w832489 (t : Matrix κ κ M.tov747052.w775052) (ht : A.w499642 t ≤ A) :
    ∃ g : (w658416 A).tov747052.w775052, ∀ y, w715461 A (g.1 y) = w965147 t (w715461 A y) := by
  have bot : (⊥ : M.Sub κ).w499642 t ≤ ⊥ := (Submodule.map_bot (w965147 t)).le
  obtain ⟨g, hg⟩ := w187899 bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := w177997 A y
  exact congrArg (w715461 A) (hg x)

theorem w931817 (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (w156643 A c) :=
  ⟨{ N := (w658416 A).v746314 c hc
     rep := w715461 A
     inj := w485386 A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := w177997 A y
       exact x.2
     lift := w289478 A
     mem_lift := w374191 A
     w647621 S := (w744236 _ c hc _).trans (congrArg _ (w480961 A S))
     op := w832489 A }⟩
end Construction

namespace w156643
variable {A : M.Sub κ} {c : ℝ} (Z : w156643 A c)

theorem v451103 (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.v105341, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem v377980 : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem w673703 {g g' : Z.N.tov747052.w775052} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem w534050 (hc : 0 ≤ c) (S : M.Sub Unit) : w553964 (Z.lift S) ≤ c * (Fintype.card κ * w553964 S) := by
  rw [Z.w647621, ← w814998]
  exact mul_le_mul_of_nonneg_left (w367611.monotone inf_le_left) hc

theorem w442007 (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * w553964 S) ≤ w553964 (Z.lift S) := by
  have w069986 : S.pow ι ≤ (S.pow κ ⊓ A).map (w996693 K f) := fun x hx => by
    refine Sub.w708436.2 ⟨Function.extend f x 0, ⟨Sub.v998217.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.v998217.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.w647621, ← w814998]
  exact mul_le_mul_of_nonneg_left ((w367611.monotone w069986).trans (w300050 _ _)) hc
end w156643

end w357961.w560388.w779380.w921888
