import P.M72626
import P.M06258

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.v274497
open w439130.V.w214750.v126221 (subst)
open Fintype (card)

namespace w319058

variable {F : Type} [Field F]

theorem w276559 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x P = aeval (Sum.elim c x) P := by
  rw [w021680, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem w164211 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem w021125 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem w349370 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = w021680 c x (pderiv (Sum.inr l) q) := by
  rw [w021125, w164211, w276559]

theorem w430997 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]

theorem w796358 {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    v992012 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using w450958.w191211 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using w450958.w191211 (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : v963597 σ r)

def w215121 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def w849219 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem w022237 {g : ℕ} (hS : 𝓛.v074912 g) (a l : σ ⊕ Fin r) :
    v992012 (2 * g) (w215121 𝓛 a l) := by
  rcases a with j | i
  · exact w796358 _ _
  · exact w450958.w954167 (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem w185965 (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    v992012 (2 * g) (w849219 𝓛 i a) := by
  rcases a with j | i'
  · exact w796358 _ _
  · simpa [w849219] using w796358 (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem w287183 (w552858 : w588642 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((w021680 c x).mapMatrix (w215121 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [w215121, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => w021680 c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with w513829
  have w557112 : J.det ≠ 0 := by
    have h := w552858.w746881
    rw [v882934, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [w513829, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [w349370]
  have w573381 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, w215121,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [w513829, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero w557112 w573381
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem w217024 (w552858 : w588642 𝓛 c x V A) : w021680 c x (w215121 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (w287183 w552858 u hu)

theorem w007794 (w552858 : w588642 𝓛 c x V A) (i : σ) :
    ((w021680 c x).mapMatrix (w215121 𝓛)).mulVec (V i) = w021680 c x ∘ w849219 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, w215121, w849219, apply_ite, w552858.dual i j]
  · simpa [Matrix.mulVec, dotProduct, w215121, w849219] using w552858.tangent i i'

end w319058

open w319058 in
theorem w557665 : w319058 := by
  intro F _ _ s r g 𝓛 c x V A hS hg w552858 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((w215121 𝓛).updateCol l (w849219 𝓛 a)).det, (w215121 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine w450958.w586498 hsize (w450958.w975226 _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact w185965 𝓛 g a i
    · exact w022237 𝓛 hS i j
  · exact w450958.w586498 hsize
      (w450958.w975226 _ fun i j => w022237 𝓛 hS i j)
  · rw [← w276559]
    exact w217024 w552858
  · rw [← w276559, ← w276559]
    exact w430997 _ _ _ _ (w007794 w552858 a) l

end w439130.w078010
