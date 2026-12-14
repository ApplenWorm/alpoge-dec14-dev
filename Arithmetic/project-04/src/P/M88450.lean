module
public import P.M19136
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w439130.w056416

def w317063 (g : ℕ) : w722280 g →ₐ[ℂ] w034115 g :=
  w999892.v576004 (fun x => Sum.elim x fun t => t.elim (x none) fun _ => 0)
    (by
      refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
      rcases i with s | _ | j
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : w594081 g → ℂ => x s)
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : w594081 g → ℂ => x none)
      · exact contDiff_const) fun _ hx => hx

theorem w423192 (F : w034115 g) : w317063 g (w874333 g F) = F :=
  Subtype.ext (funext fun _ => rfl)

theorem w591080 (M : ℕ) (c : w935068 g M) :
    w317063 g (w456002 M c) = w252331 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show x.1 none * w970752 0 M (w144437 fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c =
    x.1 none * w970752 0 M (w144437 x.1) 0 c
  rw [one_smul]
  rfl

private def w190107 (w : Fin g → ℂ) : w314970 g → ℂ := Sum.elim 0 fun o => o.elim 0 w

private def w496964 (y : w594081 g → ℂ) : w314970 g → ℂ := Sum.elim y fun t => t.elim (y none) fun _ => 0

private theorem w686920 {y : w594081 g → ℂ} (hy : y ∈ w144373 g) (w : Fin g → ℂ) (t : ℂ) :
    w496964 y + t • w190107 w ∈ w162124 g := by
  have h : (fun s => (w496964 y + t • w190107 w) (.inl s)) = y := by
    funext s
    simp [w496964, w190107]
  show (fun s => (w496964 y + t • w190107 w) (.inl s)) ∈ w144373 g
  rw [h]
  exact hy

private theorem w976142 (w : Fin g → ℂ) (G : w722280 g) :
    w999892.w459871 (w162124 g) (w190107 w) G =
      ∑ j, (2 * Real.pi * I * w j) • w658798 j G := by
  have w573381 : w190107 w = ∑ j, w j • (Pi.single (.inr (some j)) 1 : w314970 g → ℂ) := by
    funext t
    rcases t with s | _ | j <;> simp [w190107, Finset.sum_apply, Pi.single_apply]
  have h2 := Complex.two_pi_I_ne_zero
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℂ (w999892.v973109 G) x (w190107 w) =
    w999892.v080867 x (∑ j, (2 * Real.pi * I * w j) • w658798 j G)
  rw [map_sum, w573381, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : w999892.v080867 x (w658798 j G) =
      (2 * Real.pi * I)⁻¹ * fderiv ℂ (w999892.v973109 G) x (Pi.single (.inr (some j)) 1) := rfl
  rw [map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul]
  linear_combination -(w j * fderiv ℂ (w999892.v973109 G) x (Pi.single (.inr (some j)) 1)) *
    mul_inv_cancel₀ h2

private theorem w480116 (G : w722280 g) (x v : w314970 g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ w162124 g) (t : ℂ) :
    HasDerivAt (fun s : ℂ => w999892.v973109 G (x + s • v))
      (w999892.v973109 (w999892.w459871 (w162124 g) v G) (x + t • v)) t := by
  rw [show w999892.v973109 _ (x + t • v) = _ from
    w999892.w748008 (w999892.w459871 (w162124 g) v G) ⟨x + t • v, hx t⟩,
    w999892.w204094]
  have hG : HasFDerivAt (w999892.v973109 G) (fderiv ℂ (w999892.v973109 G) (x + t • v)) (x + t • v) :=
    (w999892.w657559 G (hx t)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hG.comp_hasDerivAt t hl

private theorem w672697 (x v : w314970 g → ℂ) (hx : ∀ t : ℂ, x + t • v ∈ w162124 g)
    (k : ℕ) (G : w722280 g) :
    iteratedDeriv k (fun s : ℂ => w999892.v973109 G (x + s • v)) =
      fun s => w999892.v973109 ((w999892.w459871 (w162124 g) v)^[k] G) (x + s • v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (w999892.w459871 (w162124 g) v G)]
    congr 1
    funext t
    exact (w480116 G x v hx t).deriv

private theorem w611034 (G : w722280 g) (x v : w314970 g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ w162124 g)
    (h : ∀ k, w999892.v973109 ((w999892.w459871 (w162124 g) v)^[k] G) x = 0) (t : ℂ) :
    w999892.v973109 G (x + t • v) = 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => w999892.v973109 G (x + s • v)) :=
    fun s => (w480116 G x v hx s).differentiableAt
  have hk : ∀ n, iteratedDeriv n (fun s : ℂ => w999892.v973109 G (x + s • v)) 0 = 0 := fun n => by
    rw [w672697 x v hx]
    simp only [zero_smul, add_zero]
    exact h n
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 t
  simp only [hk, smul_zero] at hs
  exact hs.unique hasSum_zero

private def w130065 (l : List (Fin g)) : w722280 g →ₗ[ℂ] w722280 g :=
  l.foldr (fun j L => (w658798 j).toLinearMap ∘ₗ L) LinearMap.id

private theorem w675923 (l : List (Fin g)) (G : w722280 g) :
    w130065 l G = l.foldr (fun j G => w658798 j G) G := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (fun G => w658798 j G) ih

private theorem w729617 {G : w722280 g}
    (h : ∀ l : List (Fin g), w317063 g (l.foldr (fun j G => w658798 j G) G) = 0)
    (w : Fin g → ℂ) (l : List (Fin g)) :
    w317063 g (l.foldr (fun j G => w658798 j G)
      (w999892.w459871 (w162124 g) (w190107 w) G)) = 0 := by
  rw [← w675923, w976142, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h (l ++ [j])
  rw [List.foldr_append] at hj
  rw [map_smul, map_smul, w675923, smul_eq_zero]
  exact Or.inr hj

private theorem w490494 {G : w722280 g}
    (h : ∀ l : List (Fin g), w317063 g (l.foldr (fun j G => w658798 j G) G) = 0)
    (w : Fin g → ℂ) (k : ℕ) : ∀ l : List (Fin g), w317063 g (l.foldr (fun j G => w658798 j G)
      ((w999892.w459871 (w162124 g) (w190107 w))^[k] G)) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact w729617 ih w

theorem w139729 {m : ℕ} {F : w722280 g}
    (hF : ∀ x x' : w162124 g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
      x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x')
    (h : ∀ l : List (Fin g), w317063 g (l.foldr (fun j G => w658798 j G) F) = 0) : F = 0 := by
  have hdiag : ∀ x : w162124 g, x.1 (.inr none) = x.1 (.inl none) → F.1 x = 0 := by
    intro x w450180
    have hyo : (fun s => x.1 (.inl s)) ∈ w144373 g := x.2
    have hmem := w686920 hyo fun j => x.1 (.inr (some j))
    have hx : x.1 = w496964 (fun s => x.1 (.inl s)) + (1 : ℂ) • w190107 fun j => x.1 (.inr (some j)) := by
      funext t
      rcases t with s | _ | j
      · simp [w496964, w190107]
      · simp [w496964, w190107, w450180]
      · simp [w496964, w190107]
    have w333658 : w496964 (fun s => x.1 (.inl s)) ∈ w162124 g := by
      have h0 := hmem 0
      rwa [zero_smul, add_zero] at h0
    have hz := w611034 F _ _ hmem (fun k => ?_) 1
    · rw [← hx, w999892.w748008] at hz
      exact hz
    · have h0 := congrArg (fun G : w034115 g => G.1 ⟨_, hyo⟩) (w490494 h (fun j => x.1 (.inr (some j))) k [])
      exact (w999892.w748008 _ ⟨_, w333658⟩).trans h0
  have hpos : ∀ x : w162124 g, x.1 (.inl none) ≠ 0 → F.1 x = 0 := by
    intro x hκ
    have he : (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) = fun s => x.1 (.inl s) := by
      funext s
      exact Function.update_of_ne Sum.inl_ne_inr _ _
    have hx' : Function.update x.1 (.inr none) (x.1 (.inl none)) ∈ w162124 g := by
      show (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) ∈ w144373 g
      rw [he]
      exact x.2
    have hd := hdiag ⟨_, hx'⟩ (by simp)
    have hh := hF x ⟨_, hx'⟩ fun t ht => (Function.update_of_ne ht _ _).symm
    simp only [hd, mul_zero, Function.update_self] at hh
    exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ hκ)
  have hκ : w874333 g (w969531 g) * F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show x.1 (.inl none) * F.1 x = 0
    by_cases h0 : x.1 (.inl none) = 0
    · rw [h0, zero_mul]
    · rw [hpos x h0, mul_zero]
  have w713276 : w874333 g (w969531 g) ≠ 0 := by
    obtain ⟨t, ht⟩ := w208607 (g := g)
    have hx : (Sum.elim (fun o => o.elim 1 t) 0 : w314970 g → ℂ) ∈ w162124 g := ht
    intro h0
    have h1 : (1 : ℂ) = 0 := congrArg (fun f : w722280 g => f.1 ⟨_, hx⟩) h0
    exact one_ne_zero h1
  exact (mul_eq_zero.1 hκ).resolve_left w713276

end w439130.w611278
