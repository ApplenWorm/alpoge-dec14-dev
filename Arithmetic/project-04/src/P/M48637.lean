import P.M66415

namespace w439130.w705092.Core

section
variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma w276603 {U : w166840 X n} {f g : X → ℂ} (hf : U.w750543 f) (hg : U.w750543 g) :
    U.w750543 fun z => f z + g z :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma w772980 {U : w166840 X n} {f g : X → ℂ} (hf : U.w750543 f) (hg : U.w750543 g) :
    U.w750543 fun z => f z * g z :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma w879841 (U : w166840 X n) : U.w750543 fun _ => (0 : ℂ) :=
  fun _ _ _ => differentiableOn_const 0

private def w794329 (U : w166840 X n) {r : ℕ} (g : Fin r → X → ℂ)
    (hP : ∀ c : MvPolynomial (Fin n) ℂ, U.w750543 fun z => MvPolynomial.eval (U.p z) c) :
    Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ a : Fin r → X → ℂ, (∀ i, U.w750543 (a i)) ∧
    ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z}
  add_mem' := by
    rintro Q₁ Q₂ ⟨a, ha, hQa⟩ ⟨b, hb, hQb⟩
    refine ⟨fun i z => a i z + b i z, fun i => w276603 (ha i) (hb i), fun z hz => ?_⟩
    simp only [map_add, hQa z hz, hQb z hz, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => 0, fun _ => w879841 U, fun z _ => by simp⟩
  smul_mem' := by
    rintro c Q ⟨a, ha, hQa⟩
    refine ⟨fun i z => MvPolynomial.eval (U.p z) c * a i z, fun i => w772980 (hP c) (ha i), fun z hz => ?_⟩
    simp only [smul_eq_mul, map_mul, hQa z hz, Finset.mul_sum, mul_assoc]

private lemma w268897 (hM : w110100) {U : w166840 X n} (hU : U.w169128) (c : ℂ) :
    U.w418478 fun _ => c :=
  (hM n X U hU).2.2.1 _ _ ((hM n X U hU).1 (MvPolynomial.C c)) fun x _ => by simp

private lemma w211944 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {f g : X → ℂ}
    (hf : U.w418478 f) (hg : U.w418478 g) : U.w418478 fun z => f z + g z :=
  ((hM n X U hU).2.1 f g hf hg).1

private lemma w234660 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {f g : X → ℂ}
    (hf : U.w418478 f) (hg : U.w418478 g) : U.w418478 fun z => f z * g z :=
  ((hM n X U hU).2.1 f g hf hg).2

private lemma w852067 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {f : X → ℂ}
    (hf : U.w418478 f) (k : ℕ) : U.w418478 fun z => f z ^ k := by
  induction k with
  | zero => simpa using w268897 hM hU 1
  | succ k ih => simpa only [pow_succ] using w234660 hM hU ih hf

private lemma w958291 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {s : X → ℂ}
    (hs : U.w418478 s) (R : Polynomial (MvPolynomial (Fin n) ℂ)) :
    U.w418478 fun z => R.eval₂ (MvPolynomial.eval (U.p z)) (s z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using w211944 hM hU hp hq
  | monomial k a =>
    simpa only [Polynomial.eval₂_monomial] using
      w234660 hM hU ((hM n X U hU).1 a) (w852067 hM hU hs k)

private lemma w573108 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {r : ℕ}
    (f : Fin r → X → ℂ) (hf : ∀ i, U.w418478 (f i)) : U.w418478 fun z => ∑ i, f i z := by
  have h := Finset.sum_induction (fun i => f i) U.w418478 (fun a b ha hb => w211944 hM hU ha hb)
    ((hM n X U hU).2.2.1 _ _ (w268897 hM hU 0) fun x _ => rfl) (s := Finset.univ) fun i _ => hf i
  exact (hM n X U hU).2.2.1 _ _ h fun x _ => by simp

end

private lemma w186714 {X : Type} {r : ℕ} (g : Fin r → X → ℂ) (F : Set X) (hF : F.Finite)
    (h : ∀ x ∈ F, ∃ i, g i x ≠ 0) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ i, c i * g i x ≠ 0 := by
  let q : X → Polynomial ℂ := fun x => ∑ i : Fin r, Polynomial.C (g i x) * Polynomial.X ^ (i : ℕ)
  have hq : ∀ x ∈ F, q x ≠ 0 := by
    intro x hx h0
    obtain ⟨i, hi⟩ := h x hx
    have := congrArg (fun p => Polynomial.coeff p i) h0
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] at this
    exact hi this
  obtain ⟨t, ht⟩ := (hF.biUnion fun x hx => Polynomial.finite_setOfPred_isRoot (hq x hx)).exists_notMem
  refine ⟨fun i => t ^ (i : ℕ), fun x hx h0 => ht (Set.mem_biUnion hx ?_)⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem w673800 : w261967 := by
  intro hL n r X _ U g hU hg
  have hM : w110100 := hL.w998366
  have hP : ∀ c : MvPolynomial (Fin n) ℂ, U.w750543 fun z => MvPolynomial.eval (U.p z) c :=
    fun c => ((hM n X U hU).1 c).1
  refine ⟨w794329 U g hP, ?_, fun Q hQ => hQ⟩
  ext ξ
  constructor
  · rintro ⟨z, ⟨hz, w101753⟩, rfl⟩
    refine ⟨hU.2.1 z hz, ?_⟩
    rintro Q ⟨a, -, hQa⟩
    rw [hQa z hz]
    simp [w101753]
  · rintro ⟨hΔ, hI⟩
    by_contra w713276
    have w423081 : ∀ x ∈ U.v288850 ξ, ∃ i, g i x ≠ 0 := by
      intro x hx
      by_contra h
      push Not at h
      exact w713276 ⟨x, ⟨hx.1, h⟩, hx.2⟩
    obtain ⟨c, hc⟩ := w186714 g (U.v288850 ξ) (hU.2.2.2 ξ) w423081
    set h : X → ℂ := fun x => ∑ i, c i * g i x with h_def
    have hh : U.w418478 h :=
      w573108 hM hU _ fun i => w234660 hM hU (w268897 hM hU (c i)) (hg i)
    obtain ⟨a, P, hPa⟩ := (hM n X U hU).2.2.2.1 h hh
    set s : X → ℂ := fun z => MvPolynomial.eval (U.p z) U.Δ ^ a * h z with w284802
    have hs : U.w418478 s := w234660 hM hU (w852067 hM hU ((hM n X U hU).1 U.Δ) a) hh
    set D : X → ℂ := fun z => P.divX.eval₂ (MvPolynomial.eval (U.p z)) (s z) with w924062
    have hD : U.w418478 D := w958291 hM hU hs P.divX
    have hmem : P.coeff 0 ∈ w794329 U g hP := by
      refine ⟨fun i z => -(c i * (MvPolynomial.eval (U.p z) U.Δ ^ a * D z)), fun i => ?_, fun z hz => ?_⟩
      · have := w234660 hM hU (w268897 hM hU (-c i))
          (w234660 hM hU (w852067 hM hU ((hM n X U hU).1 U.Δ) a) hD)
        exact fun O σ hσ => (this.1 O σ hσ).congr fun ξ _ => by simp
      · have w579418 : P.eval₂ (MvPolynomial.eval (U.p z)) (s z) = 0 := by
          rw [hPa (U.p z) (hU.2.1 z hz), finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 (U.p z))]
          exact Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset _).2 ⟨hz, rfl⟩) (by simp [s])
        have hsplit := congrArg (fun R => R.eval₂ (MvPolynomial.eval (U.p z)) (s z)) (Polynomial.X_mul_divX_add P)
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hsplit
        rw [w579418] at hsplit
        have hcoeff : MvPolynomial.eval (U.p z) (P.coeff 0) = -(s z * D z) := by
          rw [w924062]; linear_combination hsplit
        rw [hcoeff, w284802, h_def]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    refine absurd (hI _ hmem) ?_
    rw [← Polynomial.eval₂_at_zero, hPa ξ hΔ, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    simpa [hΔ] using hc x hx

end w439130.w705092.Core
