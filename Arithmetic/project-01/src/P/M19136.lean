module
public import P.M16806
import P.M91051

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w439130.w056416 TopologicalSpace

abbrev w314970 (g : ℕ) := w594081 g ⊕ Option (Fin g)

def w162124 (g : ℕ) : Opens (w314970 g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ w144373 g},
    (w144373 g).isOpen.preimage (f := fun (x : w314970 g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev w722280 (g : ℕ) := w999892 (w162124 g)

instance : IsDomain (w722280 g) := by
  refine w999892.v951006 (fun x hx y hy a b ha hb hab => w947913 hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := w208607 (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def w874333 (g : ℕ) : w034115 g →ₐ[ℂ] w722280 g :=
  w999892.v576004 (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem w432300 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : w314970 g → ℂ =>
      w970752 s M (w144437 fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (w162124 g) := by
  have hf : ContDiff ℂ ∞ (fun x : w314970 g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : w314970 g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (w162124 g) {x | w137641 (w708874 x.1)} := fun x hx => hx
  exact ((w395468 s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def w147241 (g : ℕ) : w722280 g := w999892.w338039 (fun x => x (.inr none)) (by fun_prop)

def w061606 (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : w935068 g M) : w722280 g :=
  w999892.w338039 _ (w432300 s M c r)

def w456002 (M : ℕ) (c : w935068 g M) : w722280 g := w147241 g * w061606 0 M 1 c

def w658798 (j : Fin g) : Derivation ℂ (w722280 g) (w722280 g) :=
  (2 * Real.pi * I : ℂ)⁻¹ • w999892.w459871 (w162124 g) (Pi.single (.inr (some j)) 1)

def w520607 (t : w594081 g) : Derivation ℂ (w722280 g) (w722280 g) :=
  w999892.w459871 (w162124 g) (Pi.single (.inl t) 1)

private theorem w524968 (x : w314970 g → ℂ) (u : ℂ) (t : w594081 g) :
    (fun s => (x + u • Pi.single (.inl t) 1 : w314970 g → ℂ) (.inl s)) =
      (fun s => x (.inl s)) + u • Pi.single t 1 := by
  funext s
  simp [Pi.single_apply]

private theorem w263881 (x : w314970 g → ℂ) (u : ℂ) (o : Option (Fin g)) :
    (fun s => (x + u • Pi.single (.inr o) 1 : w314970 g → ℂ) (.inl s)) = fun s => x (.inl s) := by
  funext s
  simp

private theorem w830119 (y : w594081 g → ℂ) (t : ℂ) (p : w574215 g) :
    w144437 (y + t • Pi.single (some p) 1) = w144437 y + t • w629181 p := by
  simp only [w144437, w708874, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem w906256 (v : w314970 g → ℂ) (f : w722280 g)
    {F : (w314970 g → ℂ) → ℂ}
    (h : ∀ x : w162124 g, f.1 x = F x) (hF : ∀ x (t : ℂ), F (x + t • v) = F x) :
    w999892.w459871 (w162124 g) v f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine w999892.w521372 _ _ h x ?_
  simp only [hF]
  exact hasDerivAt_const _ _

private theorem w562437 (F : w034115 g) (x : w162124 g) :
    (w874333 g F).1 x = w999892.v973109 F fun s => x.1 (.inl s) :=
  (w999892.w748008 F ⟨fun s => x.1 (.inl s), x.2⟩).symm

theorem w083756 : Function.Injective (w874333 g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : w722280 g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

theorem w230128 (j : Fin g) (F : w034115 g) : w658798 j (w874333 g F) = 0 := by
  rw [w658798, Derivation.smul_apply, w906256 _ _
    (F := fun y => w999892.v973109 F fun s => y (.inl s)) (w562437 F)
    fun x t => by rw [w263881], smul_zero]

theorem w476254 (t : w594081 g) (F : w034115 g) :
    w520607 t (w874333 g F) =
      w874333 g (w999892.w459871 (w144373 g) (Pi.single t 1) F) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : (fun s => x.1 (.inl s)) ∈ w144373 g := x.2
  refine w999892.w521372 _ _
    (F := fun y => w999892.v973109 F fun s => y (.inl s)) (w562437 F) x ?_
  have hl : HasDerivAt (fun u : ℂ => (fun s => x.1 (.inl s)) + u • (Pi.single t 1 : w594081 g → ℂ))
      (Pi.single t 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single t 1 : w594081 g → ℂ)).const_add
      (fun s => x.1 (.inl s))
  have hF : HasFDerivAt (w999892.v973109 F) (fderiv ℂ (w999892.v973109 F) fun s => x.1 (.inl s))
      ((fun s => x.1 (.inl s)) + (0 : ℂ) • (Pi.single t 1 : w594081 g → ℂ)) := by
    simpa using (w999892.w657559 F hx).hasFDerivAt
  simp only [w524968]
  exact hF.comp_hasDerivAt (0 : ℂ) hl

theorem w683806 (j : Fin g) : w658798 j (w147241 g) = 0 := by
  rw [w658798, Derivation.smul_apply, w906256 _ _ (F := fun x => x (.inr none))
    (fun _ => rfl) fun x t => by simp, smul_zero]

theorem w573118 (t : w594081 g) : w520607 t (w147241 g) = 0 := by
  exact w906256 _ _ (F := fun x => x (.inr none)) (fun _ => rfl) fun x t => by simp

theorem w715357 (j : Fin g) (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) :
    w658798 j (w061606 s M 1 c) = w061606 (j ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : w137641 (w144437 fun t => x.1 (.inl t)) := x.2
  have hD : (w999892.w459871 (w162124 g) (Pi.single (.inr (some j)) 1) (w061606 s M 1 c)).1 x =
      2 * Real.pi * I * (w061606 (j ::ₘ s) M 1 c).1 x := by
    refine w999892.w521372 _ _ (F := fun y =>
      w970752 s M (w144437 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
    have h := w411228 s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    simp only [zero_smul, add_zero] at h
    simp only [w970752, w263881]
    convert h using 1
    · funext u
      congr 1
      funext i
      simp [Pi.single_apply]
      ring
    · simp [Pi.single_apply, w970752, w061606, w999892.w338039]
  show (2 * Real.pi * I : ℂ)⁻¹ *
    (w999892.w459871 (w162124 g) (Pi.single (.inr (some j)) 1) (w061606 s M 1 c)).1 x = _
  rw [hD, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

theorem w386716 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) :
    w520607 none (w061606 s M 1 c) = 0 := by
  refine w906256 _ _ (F := fun y =>
    w970752 s M (w144437 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) ?_
  intro x t
  simp only [w524968]
  simp [w144437]

theorem w465193 (p : w574215 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : w935068 g M) : w520607 (some p) (w061606 s M 1 c) =
      (2 * Real.pi * I : ℂ) • w061606 (p.1.1 ::ₘ p.1.2 ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : w137641 (w144437 fun t => x.1 (.inl t)) := x.2
  refine w999892.w521372 _ _ (F := fun y =>
    w970752 s M (w144437 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
  have h := w544974 s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
    (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) p
  simp only [w970752, w524968, w830119]
  convert h using 1
  · funext u
    congr 1
    funext i
    simp
  · rfl

theorem w265488 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) :
    w061606 s M 0 c = w874333 g (w616038 s M c) := by
  refine Subtype.ext (funext fun x => ?_)
  show w970752 s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) c = w970752 s M _ 0 c
  rw [zero_smul]

theorem w855218 (M : ℕ) (c : w935068 g M) : w456002 M c ≠ 0 := by
  obtain ⟨t, ht⟩ := w208607 (g := g)
  have hτ : w137641 (w708874 t) := ht
  obtain ⟨z₀, hz₀⟩ := w257676 hτ
  have key := w396181 hτ.1 0 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (z₀ - w708874 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ))
  rw [zero_add, sub_add_cancel] at key
  set w : Fin g → ℂ := z₀ - (w708874 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) -
    fun j => ((c.2 j : ℕ) : ℂ) / M with hw
  have hx : (Sum.elim (fun o => o.elim 1 t) fun o => o.elim 1 w : w314970 g → ℂ) ∈ w162124 g := hτ
  intro h
  have h1 := congrArg (fun f : w722280 g => f.1 ⟨_, hx⟩) h
  have w107972 : (w456002 M c).1 ⟨_, hx⟩ = w909634 0 (w708874 t) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (z₀ - w708874 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) := by
    show 1 * w970752 0 M _ ((1 : ℂ) • w) c = _
    rw [one_mul, one_smul, w970752]
    congr 1
    funext j
    simp [hw]
  have w713276 : (w456002 M c).1 ⟨_, hx⟩ ≠ 0 := by
    rw [w107972, key]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz₀
  exact w713276 h1

end w439130.w611278
