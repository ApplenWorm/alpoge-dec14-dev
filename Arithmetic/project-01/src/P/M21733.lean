module
public import P.M28047

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w740849
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V.v801307

namespace w690241

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

omit [Fact p.Prime] in
theorem w087503 (hn : 0 < n) (x : w300491 p ι K) (l : ι) :
    ev K (fun _ : ι => n) x ((w317477 p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [w317477, WittVector.coeff_mk]
  simp only [hn, ↓reduceDIte]
  exact aeval_X _ _

omit [Fact p.Prime] in
theorem w666800 (hn : 0 < n) (x : w300491 p ι K) (f : MvPolynomial ι K) :
    ev K (fun _ : ι => n) x (w199037 p (fun _ : ι => n) K f) = aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := by
  have hc : (ev K (fun _ : ι => n) x).comp (w199037 p (fun _ : ι => n) K) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, w199037, aeval_X, map_pow, aeval_X, w087503 hn]
  exact DFunLike.congr_fun hc f

theorem w475564 (hn : 0 < n) (x : w300491 p ι K) {α : Type} (g : α → ι) (P : MvPolynomial α (WittVector p K)) :
    ev K (fun _ : ι => n) x ((eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => n) K (g l)) P).coeff 0) =
      (eval (fun l => x (g l)) P).coeff 0 := by
  have hl := eval₂_comp_left ((ev K (fun _ : ι => n) x : v129527 K (fun _ : ι => n) →+* K).comp WittVector.constantCoeff)
    (WittVector.map C) (fun l => w317477 p (fun _ : ι => n) K (g l)) P
  have hr := eval₂_comp_left (WittVector.constantCoeff (p := p) (R := K)) (RingHom.id _) (fun l => x (g l)) P
  simp only [RingHom.comp_apply, WittVector.constantCoeff_apply] at hl hr
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 1
  · ext a
    simp [WittVector.map_coeff, ev]
  · funext l
    exact w087503 hn x (g l)

theorem w242404 {σ μ : Type} {mon : μ → σ →₀ ℕ} {κ : ℕ}
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous κ) : (fun j => f.coeff (mon j)) ≠ 0 := by
  obtain ⟨s, hs⟩ := ne_zero_iff.1 hf
  have hd : Finsupp.degree s = κ := by
    by_contra w713276
    exact hs (hh.coeff_eq_zero w713276)
  obtain ⟨j, rfl⟩ := hsurj s hd
  exact fun hc => hs (congrFun hc j)

theorem w305669 [CharP K p] {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (Y : Matrix μ μ K)
    (hY : Y.det ≠ 0) {c : μ → K} (hc : c ≠ 0) : ∃ b, ∑ j, c j * Y b j ^ p ^ m ≠ 0 := by
  have : ExpChar K p := ExpChar.prime (Fact.out)
  set w626625 := (iterateFrobenius K p m).mapMatrix Y
  have w557112 : w626625.det ≠ 0 := by
    rw [← RingHom.map_det, iterateFrobenius_def]
    exact pow_ne_zero _ hY
  by_contra w264725
  push Not at w264725
  refine w557112 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, funext fun b => ?_⟩)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← w264725 b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp [w626625, iterateFrobenius_def]

end w690241

open w690241 in
theorem w750910 : w690241 := by
  intro p _ K α β σ μ _ _ _ _ n d κ a' E den mon h G x hn w295639 hsurj hh hx
  have w640775 : ∀ f, ev K _ x (w199037 p (fun _ : v409706 α β μ × Fin d => n) K f) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := w666800 hn x
  have hx' : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧ (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have hi := hx i
    rw [← WittVector.constantCoeff_apply, map_mul, map_mul, map_mul, RingHom.map_det] at hi
    simp only [mul_ne_zero_iff, WittVector.constantCoeff_apply] at hi
    refine ⟨hi.1.1.1, hi.1.1.2, hi.1.2, ?_⟩
    convert hi.2 using 2
    ext b j
    rfl
  have w908846 : ∀ i, ∃ b, ∑ j, (h i).coeff (mon j) * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ (n - 1) ≠ 0 :=
    fun i => w305669 (n - 1) _ (hx' i).2.2.2 (w242404 hsurj (hh i).1 (hh i).2)
  choose b hb using w908846
  refine ⟨b, ?_⟩
  simp only [w817672, w076424, w516845, w991323, w453350, map_mul, map_prod, map_pow, map_sum, map_smul,
    w640775, aeval_X, smul_eq_mul, w475564 hn x]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero ?_ ?_))
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hb i))
      (Finset.prod_ne_zero_iff.2 fun i' _ => pow_ne_zero _ (pow_ne_zero _ (hx' i').2.2.1)))
  · exact pow_ne_zero _ (hx' i).1
  · exact pow_ne_zero _ (hx' i).2.1

end w439130.v262029.w487073.w740849
