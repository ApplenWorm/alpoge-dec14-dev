module

public import P.M81603
public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
variable {L : Type*} [w694147 L]

def w789401 (x : w560912 L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem w686681 (x : w560912 L) : x.w789401 ⊥ = ⊤ := rfl
@[simp] theorem w755301 (x : w560912 L) (a : ℝ) : x.w789401 a = x.step a := rfl
theorem w504298 (x : w560912 L) : Antitone x.w789401 := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def w617739 (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem w865051 : w617739 ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem w829325 (a : ℝ) : w617739 a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem w648856 (a b : WithBot ℝ) : w617739 (max a b) = w617739 a ∩ w617739 b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem w173889 (a : WithBot ℝ) : MeasurableSet (w617739 a) := by
  induction a <;> simp

abbrev v363350 := WithBot ℝ × WithBot ℝ
def w098123 (p : v363350) : Set (ℝ × ℝ) := w617739 p.1 ×ˢ w617739 p.2
def v394629 (x y : w560912 L) (p : v363350) : L := x.w789401 p.1 ⊓ y.w789401 p.2

theorem w352112 (p : v363350) : MeasurableSet (w098123 p) := (w173889 _).prod (w173889 _)
theorem w762715 (p q : v363350) : w098123 (p ⊔ q) = w098123 p ∩ w098123 q := by
  rw [w098123, w098123, w098123, prod_inter_prod, ← w648856, ← w648856]; rfl
theorem w304445 (x y : w560912 L) (p : v363350) : (w663959 x y).real (w098123 p) = val (v394629 x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [w098123, v394629, w865051, w829325, w686681, w755301, inf_top_eq,
    top_inf_eq, w076839, w229428, w509481]
  rw [univ_prod_univ, w650176, v296260]

theorem w483571 (x y : w560912 L) (s t : Finset v363350) :
    s.sup (v394629 x y) ⊓ t.sup (v394629 x y) = (s ×ˢ t).sup fun q => v394629 x y (q.1 ⊔ q.2) :=
  w526293 x.w504298 y.w504298 s t

theorem w175089 (x y : w560912 L) {J : Type*} (s : Finset J) (p : J → v363350) :
    val (s.sup fun j => v394629 x y (p j)) = (w663959 x y).real (⋃ j ∈ s, w098123 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [w694147.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => v394629 x y (p i)) ⊓ v394629 x y (p j) = s.sup fun i => v394629 x y (p i ⊔ p j) := by
      have := w483571 x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, w098123 (p i)) ∩ w098123 (p j) = ⋃ i ∈ s, w098123 (p i ⊔ p j) := by
      simp only [w762715, iUnion_inter]
    have h₁ := w919496.w391512 (s.sup fun i => v394629 x y (p i)) (v394629 x y (p j))
    have h₂ := measureReal_union_add_inter (μ := w663959 x y) (s := ⋃ i ∈ s, w098123 (p i)) (w352112 (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← w304445] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def v088177 (x y : w560912 L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset v363350, U = s.sup (v394629 x y) ∧ A = ⋃ p ∈ s, w098123 p

namespace v088177
variable {x y : w560912 L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem v906890 : v088177 x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem w744632 (p : v363350) : v088177 x y (v394629 x y p) (w098123 p) := ⟨{p}, by simp, by simp⟩
theorem top : v088177 x y ⊤ univ := by simpa [v394629, w098123] using w744632 (x := x) (y := y) (⊥, ⊥)
theorem v479243 (h : v088177 x y U A) (h' : v088177 x y V B) : v088177 x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem v467638 (h : v088177 x y U A) (h' : v088177 x y V B) : v088177 x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [w483571, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [w762715, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem v994837 (h : v088177 x y U A) : val U = (w663959 x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact w175089 x y s id
theorem v481729 (h : v088177 x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => w352112 p
theorem v509008 (h : v088177 x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : w560912 L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.w789401 a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end v088177

end w560912
end w357961
