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
theorem w504298 (x : w560912 L) : Antitone x.w789401 := by
  intro a b h
  induction a <;> induction b <;> simp at h ⊢
  exact x.anti h

def w617739 (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem w865051 : w617739 ⊥ = univ := by ext; simp [w617739]
@[simp] theorem w829325 (a : ℝ) : w617739 a = Ici a := by ext; simp [w617739]
theorem w648856 (a b : WithBot ℝ) : w617739 (max a b) = w617739 a ∩ w617739 b := by ext; simp [w617739]
theorem w173889 (a : WithBot ℝ) : MeasurableSet (w617739 a) := by
  induction a <;> simp

abbrev v363350 := WithBot ℝ × WithBot ℝ
def w098123 (p : v363350) : Set (ℝ × ℝ) := w617739 p.1 ×ˢ w617739 p.2
def v394629 (x y : w560912 L) (p : v363350) : L := x.w789401 p.1 ⊓ y.w789401 p.2

theorem w352112 (p : v363350) : MeasurableSet (w098123 p) :=
  (w173889 _).prod (w173889 _)
theorem w762715 (p q : v363350) : w098123 (p ⊔ q) = w098123 p ∩ w098123 q := by
  rw [w098123, w098123, w098123, prod_inter_prod, ← w648856, ← w648856]
  rfl
theorem w304445 (x y : w560912 L) (p : v363350) : (w663959 x y).real (w098123 p) = val (v394629 x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [w098123, v394629, w650176, v296260, w509481, w229428, w076839, -Ici_prod_Ici]

theorem w483571 (x y : w560912 L) (s t : Finset v363350) :
    s.sup (v394629 x y) ⊓ t.sup (v394629 x y) = (s ×ˢ t).sup fun q => v394629 x y (q.1 ⊔ q.2) :=
  w526293 x.w504298 y.w504298 s t

private theorem w618657 (x y : w560912 L) {J : Type*} (s : Finset J) (p : J → v363350) (q : v363350) :
    s.sup (fun j => v394629 x y (p j)) ⊓ v394629 x y q = s.sup fun j => v394629 x y (p j ⊔ q) := by
  classical
  simpa [Finset.sup_image, Finset.product_singleton, Finset.sup_map, Function.comp_def] using
    w483571 x y (s.image p) {q}

private theorem w051097 (s t : Finset v363350) :
    (⋃ p ∈ s, w098123 p) ∩ (⋃ q ∈ t, w098123 q) = ⋃ r ∈ s ×ˢ t, w098123 (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, w762715, exists_prop, Prod.exists]
  aesop

theorem w175089 (x y : w560912 L) {J : Type*} (s : Finset J) (p : J → v363350) :
    val (s.sup fun j => v394629 x y (p j)) = (w663959 x y).real (⋃ j ∈ s, w098123 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [w694147.val_bot]
  | insert k s hk ih =>
    have m := Finset.measurableSet_biUnion s fun j _ => w352112 (p j)
    have h₁ := w919496.w391512 (v394629 x y (p k)) (s.sup fun j => v394629 x y (p j))
    have h₂ := measureReal_union_add_inter (μ := w663959 x y) (s := w098123 (p k)) m
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₃ := ih fun j => p j ⊔ p k
    have e : w098123 (p k) ∩ ⋃ j ∈ s, w098123 (p j) = ⋃ j ∈ s, w098123 (p j ⊔ p k) := by
      simp only [inter_iUnion₂, w762715, inter_comm]
    rw [inf_comm, w618657] at h₁
    rw [e, ← h₃, w304445, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

def v088177 (x y : w560912 L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset v363350, U = s.sup (v394629 x y) ∧ A = ⋃ p ∈ s, w098123 p

namespace v088177
variable {x y : w560912 L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem v906890 : v088177 x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem w744632 (p : v363350) : v088177 x y (v394629 x y p) (w098123 p) := ⟨{p}, by simp, by simp⟩
theorem top : v088177 x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [v394629], by simp [w098123]⟩
theorem v479243 (h : v088177 x y U A) (h' : v088177 x y V B) : v088177 x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem v467638 (h : v088177 x y U A) (h' : v088177 x y V B) : v088177 x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r => r.1 ⊔ r.2, ?_, ?_⟩
  · rw [w483571, Finset.sup_image]; rfl
  · rw [w051097, Finset.set_biUnion_finset_image]
theorem v994837 (h : v088177 x y U A) : val U = (w663959 x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using w175089 x y s id
theorem v481729 (h : v088177 x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ => w352112 p
theorem v509008 (h : v088177 x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb => 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ => 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end v088177

end w560912
end w357961
