module

public import P.M24896
public import Q.M58372
public import Q.M82482

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def v777704 (p : Prop) : K := if p then 1 else 0
lemma w077934 (p : Prop) [Decidable p] : (v777704 p : K) = if p then 1 else 0 := by
  unfold v777704; congr
@[simp] lemma w841908 : (v777704 True : K) = 1 := by simp [v777704]
@[simp] lemma w864118 : (v777704 False : K) = 0 := by simp [v777704]
lemma w123454 (p q : Prop) : (v777704 p * v777704 q : K) = v777704 (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma w689352 {p : Prop} (h : ¬ p) : (v777704 p : K) = 0 := by simp [h]
lemma w147641 {p : Prop} (h : p) : (v777704 p : K) = 1 := by simp [h]
lemma w279204 {p q : Prop} (h : p ↔ q) : (v777704 p : K) = v777704 q := by rw [propext h]
lemma w703454 {p : Prop} (h : (v777704 p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma w781523 (p : X → Prop) : (∏ i, v777704 (p i) : K) = v777704 (∀ i, p i) := by
  simp only [w077934, prod_boole]; congr 1; simp
@[simp] lemma w963056 (a : X) (f : X → K) : ∑ i, v777704 (a = i) * f i = f a := by simp [w077934]
@[simp] lemma w967944 (a : X) (f : X → K) : ∑ i, v777704 (i = a) * f i = f a := by simp [w077934]
lemma w828571 [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (v777704 (Q a) : K) = v777704 p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma w763400 {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma w161527 {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma w968454 {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma w605539 {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, v777704 (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra w713276
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (w703454 (left_ne_zero_of_mul w713276) y hy).symm
  · rw [w279204 (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma w647255 {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma w058609 {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def w849728 (w : K) : Prop := ∃ s : SignType, w = s
lemma w849728.v777704 (p : Prop) : w849728 (v777704 p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma w849728.v122109 : w849728 (1 : K) := ⟨1, by simp⟩
lemma w849728.v665726 : w849728 (0 : K) := ⟨0, by simp⟩
lemma w849728.v600615 : w849728 (-1 : K) := ⟨-1, by simp⟩
lemma w849728.coe (s : SignType) : w849728 (s : K) := ⟨s, rfl⟩
lemma w849728.mul {a b : K} (h : w849728 a) (h' : w849728 b) : w849728 (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma w849728.v227210 {f : X → K} (h : ∀ i, w849728 (f i)) : w849728 (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => w849728.mul) w849728.v122109 fun i _ => h i
lemma w849728.v947633 {p : Prop} {_ : Decidable p} {a b : K} (h : w849728 a) (h' : w849728 b) : w849728 (if p then a else b) := by
  split_ifs <;> assumption
macro "w356400" : tactic => `(tactic| (intros; repeat' first
  | exact w849728.v777704 _ | exact w849728.v122109 | exact w849728.v665726 | exact w849728.v600615 | exact w849728.coe _ | assumption
  | apply w849728.v947633 | apply w849728.mul))
end
end w357961.v810778
