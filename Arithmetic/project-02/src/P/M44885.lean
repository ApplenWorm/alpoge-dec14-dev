module

public import P.M85615

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550

open Classical in
def v777704 (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem w147641 (h : p) : v777704 p = 1 := ite_eq_left h
theorem w689352 (h : ¬p) : v777704 p = 0 := ite_eq_right h
@[simp] theorem w841908 : v777704 True = 1 := w147641 trivial
@[simp] theorem w864118 : v777704 False = 0 := w689352 id
theorem w279204 (h : p ↔ q) : v777704 p = v777704 q := by rw [propext h]
theorem w744367 [Decidable p] : v777704 p = if p then 1 else 0 := by
  split_ifs with h
  exacts [w147641 h, w689352 h]
theorem w178045 (h : v777704 p ≠ 0) : p := by_contra fun hp => h (w689352 hp)

theorem w935483 : v777704 (p ∧ q) = v777704 p * v777704 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem w781523 {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, v777704 (r i) = v777704 (∀ i, r i) := by
  by_cases h : ∀ i, r i
  · rw [w147641 h, prod_eq_one fun i _ => w147641 (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [w689352 h, prod_eq_zero (mem_univ i) (w689352 hi)]

theorem w532218 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, v777704 (i = a) * g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [w689352 hi, zero_mul], w147641 rfl, one_mul]

theorem w680153 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, v777704 (a = i) * g i = g a := by
  simp only [eq_comm (a := a), w532218]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']

def v840495 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.v078602 {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, v777704 (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (w532218 (r y' i) fun y => a y' i * f k y).symm

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) : Loc S f' f :=
  Loc.v078602 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]

theorem Loc.w787579 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]

theorem Loc.w519636 {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = v777704 (k = φ h)) (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.v078602 G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), w532218]

theorem Loc.w384789 {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = v777704 (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  let rep : Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep : ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have w963259 : ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y' * v777704 (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← w532218 (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← w935483, mul_comm]
  congr 1
  refine w279204 ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (w963259 _ _ r)⟩
  rw [e]
  exact ⟨(w963259 _ _ (hrep _)).symm, hrep _⟩

end loc

theorem w497049 [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ} {f : ∀ p, H → X p → ℚ}
    (e : H' ≃ H) (hc : ∀ h, c' h = c (e h)) (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    v949032 (v840495 c' f') (v840495 c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [w488702, v840495, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0 : c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring

omit [DecidableEq P] in
theorem w203622 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    w595371 (v840495 c f) (v840495 c' f') =
      v840495 (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext x
  simp only [w595371, v840495, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem w353466 {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)] {X : ι → P → Type}
    (f : ∀ i p, H i → X i p → ℚ) :
    w127807 (fun i => v840495 (fun _ => 1) (f i)) =
      v840495 (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [w127807, v840495, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem w515297 (F : Flat) (y : P → v297605) (S : Finset P) : F.g (fun v : S => y v) = w772680 (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : w772680 ∅ = 0 := le_antisymm (w809100 0 ▸ w217900 (Set.empty_subset _) Bornology.isBounded_singleton)
      (w849396 Bornology.isBounded_empty)
    rw [v412880.g, F.w995867 _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.w385255, w661398, Set.image_eq_range]
    rfl

def v049779 (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  v840495 (fun _ : A => 1) fun p l x => v777704 (p ∈ S → x = l)

omit [DecidableEq P] in
theorem w252854 {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ v049779 A S = c • w472680 S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [v049779, v840495, w472680]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [v049779, v840495, one_mul, w781523, one_smul, w472680, ← w744367]
  rw [Fintype.sum_eq_single (x u) fun l hl => w689352 fun h => hl (h u hu).symm]
  exact w279204 ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩

theorem w966269 {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : v049779 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := w252854 (A := A) S
  rw [h]
  exact smul_ne_zero hc (w842208 S)

theorem w968065 (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → v297605) :
    F.val (w156992 (v049779 A S) y) = w772680 (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := w252854 (A := A) S
  rw [h, F.smul hc, F.w463904, w515297]

omit [Fintype P] [DecidableEq P] in
def w514807 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop := ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem w670536 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (w514807 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩

theorem w253085 {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R) (h' : Equivalence R') :
    Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩

section w917848
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)] (S : N → Finset P)

def w917848 : (P → ∀ n, L n) → ℚ := v840495 (fun _ : ∀ n, L n => 1) fun p l x => v777704 (w514807 S p x l)

omit [DecidableEq P] in
theorem w571517 : w917848 L S = w127807 (X := fun n (_ : P) => L n) fun n => v049779 (L n) (S n) := by
  simp only [v049779, w353466, w781523, w917848, w514807]

variable [∀ n, Nonempty (L n)]

theorem w839514 : w917848 L S ≠ 0 := w571517 L S ▸ w388647 fun n => w966269 (S n)

theorem w763026 (F : Flat) (y : P → v297605) :
    F.val (w156992 (w917848 L S) y) = ∑ n, w772680 (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [w571517, F.w127807 _ fun n => w966269 (S n)]
  simp only [w968065]

end w917848

end w357961.v174784.w891550
