import P.M92955
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K F J : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [Fintype J] {t : Ω} {x : K} {y : F} {B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ} [IsAlgClosed K]
  {S₀ : Finset F} {S : J → Finset F}

omit [Algebra Ω F] in
theorem w808054 (h : ∀ j, w534867 (S j)) (α : J →₀ ℕ) : w694117 L Ω (w499190 K S₀ S α) (v510590 K S₀ + v510590 K (∏ j, S j ^ α j)) :=
  fun V hV => by rw [w499190, w962835, w962835, w091995 h α V hV]

omit [Algebra Ω F] in
theorem w468160 (h₀ : w534867 S₀) (h : ∀ j, w534867 (S j)) (α : J →₀ ℕ) {V : ValuationSubring K} (hV : Over L Ω V) {s : F}
    (hs : s ∈ v347419 S₀ S α) : s ∈ v532100 F (w499190 K S₀ S α) V := by
  have n := w534867.v227210 Finset.univ fun j _ => (h j).pow (α j)
  have := w356637 (h₀.mul n) V hs
  rwa [w633515 h₀ n, ← w962835, ← w808054 h α V hV] at this

theorem w961655 (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    v347419 S₀ S (α + Finsupp.single j 1) = v347419 S₀ S α * S j := by
  simp only [v347419, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [Finset.prod_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

omit [IsAlgClosed K] in
theorem w865163 (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    w499190 K S₀ S (α + Finsupp.single j 1) = w499190 K S₀ S α + v510590 K (S j) := by
  rw [w499190, w499190, w697937, w947218, add_assoc]

theorem w861371 [w030724 Ω F] (w399071 : w533583) {E : v445937 K → v211053 Ω F} {l : v445937 K → w877358 Ω F → w267866 L t → ℝ≥0}
    (hL : Loc y B E l) (h : ∀ j, w386538 Ω S₀ (S j)) (j : J) (α : J →₀ ℕ) : v010796 L t y B (w499190 K S₀ S α) := by
  have n := w534867.v227210 Finset.univ fun j _ => (h j).2.1.pow (α j)
  have s := w808054 (L := L) (Ω := Ω) (K := K) (S₀ := S₀) (fun j => (h j).2.1) α
  have d := ((w673287 (h j).1).add (w673287 n)).congr s
  refine ⟨d, ?_⟩
  rw [hL.deg _ d, (hL.add _ _ _ (w673287 (h j).1) (w673287 n) s).1, (hL.cl _ (h j).1).1, (hL.cl _ n).1, v211053.w763942]
  have h1 := ((w399071 Ω F).1 _ n).2.1
  have h2 := (h j).2.2.2
  exact_mod_cast by omega

omit [Fintype J] in
theorem w875300 {p : (J →₀ ℕ) → Prop} (h0 : p 0) (h : ∀ α j, p α → p (α + Finsupp.single j 1)) (α : J →₀ ℕ) :
    p α := by
  induction α using Finsupp.induction₂ with
  | zero => exact h0
  | add_single j n α _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih' => rw [Finsupp.single_add, ← add_assoc]; exact h _ j ih'

end

theorem w635269 : w564004 := by
  intro _ w399071 w422377 w687792 w285542 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := w422377 L Ω K t x ht hx B hB F y hy
  have w253057 : ∀ j, w534867 (S j) := fun j => (hW j).2.1
  choose a Z w469651 hmem using fun j => w687792 L Ω K t x ht hx B hB F y hy E l hL (S j) (w253057 j) (hW j).2.2.2.1 J S w253057
  choose C hC using fun j => w285542 L Ω K t x ht hx B hB F y hy E l hL S₀ (S j) (a j) (Z j) (hW j) (w469651 j)
  obtain ⟨C', hC'⟩ := (Set.finite_range fun j => C j + v580090 Ω y B (v510590 K S₀) (v510590 K (S j)) -
    v580090 Ω y B (v510590 K (S j)) (v510590 K (S j)) / 2).bddAbove
  refine ⟨C', fun j => ?_⟩
  obtain ⟨c, hc⟩ := (w469651 j).2.1
  refine ⟨c, a j, hc, fun α β hβ ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e := w865163 (K := K) S₀ S α j
  rw [← hβ] at e
  obtain ⟨h1, h2⟩ := hC j _ _ _ (w534867.v227210 Finset.univ fun j _ => (w253057 j).pow (β j)) (w861371 w399071 hL hW j α)
    (fun V _ => by rw [e]) (w808054 w253057 β) ν ν' U U' hI hr hI' hm hH
  refine ⟨h1, ?_⟩
  have h3 := hmem j β
  have h4 := hC' ⟨j, rfl⟩
  have e' : w499190 K S₀ S α = v510590 K S₀ + mono (fun j => v510590 K (S j)) β - v510590 K (S j) := eq_sub_of_add_eq e.symm
  rw [e', w499190]
  generalize mono (fun j => v510590 K (S j)) β = R at h3 ⊢
  simp only [v580090, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB.symm (v510590 K (S j)) R,
    hB.symm (v510590 K (S j)) (v510590 K S₀)] at h3 h4 ⊢
  linarith

end w439130.w893729.w657597
