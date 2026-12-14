import P.M71333
import P.M06258

noncomputable section
namespace w439130.v819083
open w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073
open MvPolynomial w439130.V.w618655 w439130.V.w618655.w450958 w351061 Height
open w439130.V.w214750.v126221 (subst)
open Fintype (card)
open w439130.v274497 (w588642 w718181 v319926)
variable {F : Type} [Field F]

namespace w681588
variable {γ ι : Type}

theorem w164211 (c : γ → F) (y : ι → F) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem w742325 {σ ν : Type} (c : γ → F) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    subst c (rename (Sum.map id (Sum.inl : σ → σ ⊕ ν)) f) = rename Sum.inl (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem w110377 {σ ν : Type} (j : ν) (q : MvPolynomial σ F) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hj => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename Sum.inl q hj)
  exact Sum.inl_ne_inr hi

def w215121 {σ : Type} {r : ℕ} (𝓛 : v963597 σ r) (i : σ ⊕ Fin r) : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ i

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem w022237 {𝓛 : v963597 σ r} {g : ℕ} (h : 𝓛.v074912 g) (i : σ ⊕ Fin r) : v992012 g (w215121 𝓛 i) := by
  rcases i with i | j
  · exact w903527 (h.2.1 i) _
  · exact h.2.2 j

theorem w707541 {𝓛 : v963597 σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (h : w588642 𝓛 c₀ x V A) (hs : 𝓛.s = 0) :
    w991101 (∅ : Finset (σ ⊕ Fin r)) (fun i => subst c₀ (w215121 𝓛 i)) x := by
  have hT : ∀ i, i ∉ Finset.univ.map 𝓛.e := fun i hi => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 hi
    exact absurd j.2 (by omega)
  refine ⟨fun i _ => ?_, fun v _ w573381 => ?_⟩
  · rcases i with i | j
    · simp only [w215121, Sum.elim_inl, w742325, aeval_rename]
      exact h.etale.1 i (hT i)
    · have := h.zero j
      simp only [w215121, Sum.elim_inr, w164211]
      simpa [w021680, aeval_def] using this
  · have w559697 : (fun i => v (.inl i)) = 0 := by
      refine h.etale.2 _ (fun l hl => absurd hl (hT l)) fun i _ => ?_
      have := w573381 (.inl i) (Finset.notMem_empty _)
      simpa [Fintype.sum_sum_type, w215121, w742325, pderiv_rename Sum.inl_injective,
        w110377, aeval_rename, eval_rename] using this
    have w578199 : (fun j => v (.inr j)) = 0 := by
      by_contra w713276
      apply h.w746881
      rw [v882934, AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, w713276, funext fun j => ?_⟩
      have := w573381 (.inr j) (Finset.notMem_empty _)
      rw [Fintype.sum_sum_type] at this
      simp only [w215121, Sum.elim_inr, fun i => congrFun w559697 i, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    funext l
    rcases l with l | l
    · exact congrFun w559697 l
    · exact congrFun w578199 l

theorem w468602 (c : γ → F) (y : F) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem w037779 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : a * b ≤ G b ∧ b ≤ G b := by
  have key : a * b ≤ (a + b + 2) ^ 2 ∧ b ≤ (a + b + 2) ^ 2 :=
    ⟨by nlinarith, (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow two_ne_zero _)⟩
  have w462571 : (a + b + 2) ^ 2 ≤ w522146 a b :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact ⟨key.1.trans (w462571.trans (hG.2 b)), key.2.trans (w462571.trans (hG.2 b))⟩

theorem w016201 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (w037779 hG _).2

theorem w161048 [NumberField F] {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (w432456 : w805659.w210951 G)
    (w484628 : w737740 a G) {g : ℕ} {𝓛 : v963597 σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (hcard : card σ + r ≤ a)
    (hsize : 𝓛.v074912 g) (h : w588642 𝓛 c₀ x V A) (hs : 𝓛.s = 0) (l : σ ⊕ Fin r) :
    ht (x l) ≤ G (G (G g)) * v319926 c₀ := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < w522146 a g := by unfold w522146; positivity
    exact hpos.trans_le (hG.2 g)
  obtain ⟨P, hPb, hP0, hPx⟩ := w484628 (G g) F F 𝓛.γ (σ ⊕ Fin r) c₀ ∅ (w215121 𝓛) (X (.inr l)) x
    (by simp [Fintype.card_sum]; omega)
    (fun i => w586498 ((w037779 hG g).2) (w022237 hsize i))
    (w586498 hg (w721313 _)) (w707541 h hs)
  set e : 𝓛.γ ⊕ Option ↥(∅ : Finset (σ ⊕ Fin r)) → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ (f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F), f = fun _ => f none := by
    intro f; funext o; rcases o with _ | ⟨t, ht⟩
    · rfl
    · exact absurd ht (Finset.notMem_empty t)
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c₀).toRingHom y =
      aeval (Sum.elim c₀ fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c₀) ∘ e = Sum.elim c₀ fun _ => y := by
      funext o; rcases o with k | o <;> rfl
    rw [w468602, aeval_rename, hcomp]
  have hsub : ∀ f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F, aeval f (subst c₀ P) =
      aeval (Sum.elim c₀ fun _ => f none) P := by
    intro f; rw [w164211]; conv_lhs => rw [hunique f]
  have hbound := w432456 (G (G g)) F 𝓛.γ c₀ (x l) _ (w670129 (w903527 hPb e))
    (by
      by_contra w264725
      push Not at w264725
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c₀ P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [w264725])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  exact hbound

omit [Fintype σ] [DecidableEq σ] in
theorem w488754 [NumberField F] {𝓛 : v963597 σ r} {c₀ : 𝓛.γ → F}
    : 0 ≤ v319926 c₀ := by
  unfold v319926
  have : ∀ k, 0 ≤ ht (c₀ k) := fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k
  linarith

end w681588

open w681588 in
theorem w413263 : w681588 := by
  intro a G G' w424931 w432456 w484628 F _ _ σ _ _ r g 𝓛 c₀ x V A hcard hsize h hs
  have w721131 := w161048 w424931.1 w432456 w484628 hcard hsize h hs
  have hconst : ((a * G (G (G g)) : ℕ) : ℝ) ≤ G' g := by
    have h1 : a * G (G (G g)) ≤ G^[4] g := (w037779 w424931.1 _).1
    have h2 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact w016201 w424931.1 5 _
    exact_mod_cast (h1.trans h2).trans (w424931.2 g)
  calc ∑ l, ht (x l) ≤ ∑ _l : σ ⊕ Fin r, (G (G (G g)) : ℝ) * v319926 c₀ :=
        Finset.sum_le_sum fun l _ => w721131 l
    _ = ((card σ + r : ℕ) : ℝ) * (G (G (G g)) * v319926 c₀) := by
        simp [Finset.sum_const, Fintype.card_sum]
    _ ≤ ((a * G (G (G g)) : ℕ) : ℝ) * v319926 c₀ := by
        rw [Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (Nat.cast_nonneg _) w488754)
    _ ≤ G' g * v319926 c₀ := mul_le_mul_of_nonneg_right hconst w488754

end w439130.v819083
