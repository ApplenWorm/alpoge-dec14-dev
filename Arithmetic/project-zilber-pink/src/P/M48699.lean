module
public import P.M29584

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def w224881 (A : M.Sub ι) : ℝ := w553964 (⊤ : M.Sub ι) - w553964 A

theorem w653543 {A B : M.Sub ι} (h : A ≤ B) : w224881 B ≤ w224881 A :=
  sub_le_sub_left (w322504.w367611.monotone h) _

theorem w621018 (t : Matrix κ ι K) (B : M.Sub κ) :
    w224881 (M := M) (B.v663963 t) = w224881 B - w224881 (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  rw [w322504.w377411, w322504.w377411] at h
  simp only [w919496.rel, w230914, inf_of_le_right (le_sup_right : B ≤ map t ⊤ ⊔ B), top_inf_eq] at h
  simp only [w224881]
  linarith

private theorem w317854 (J : Matrix κ' κ K) (w069986 : map J (⊤ : M.Sub κ) = ⊤) (C : M.Sub κ) :
    w224881 (C.map J) ≤ w224881 C := by
  have h1 := w322504.w361357 J (⊤ : M.Sub κ)
  have h2 := w322504.w361357 J C
  have h3 := w322504.w367611.monotone (inf_le_inf_right (v747052.Sub.v663963 J (⊥ : M.Sub κ')) (le_top (a := C)))
  rw [w069986] at h1
  simp only [w224881]
  linarith

theorem w770366 {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (w069986 : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    w224881 B' - w224881 (M := M) (B'.v663963 t') ≤ w224881 B - w224881 (M := M) (B.v663963 t) := by
  have hC : map J (map t ⊤ ⊔ B) ≤ map t' ⊤ ⊔ B' := by
    rw [v747052.Sub.v732127]
    exact sup_le_sup ht hB
  have := (w653543 hC).trans (w317854 J w069986 _)
  rw [w621018 t B, w621018 t' B']
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem w462826 (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    w224881 (w042289.w498900 f A) = ∑ j, w224881 (A j) := by
  have htop : w042289.w498900 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ := by
    simp only [w042289.w498900, v747052.Sub.v726718, iInf_top]
  have h := w042289.w664505 hf fun j => (⊤ : M.Sub (τ j))
  rw [htop] at h
  simp only [w224881, Finset.sum_sub_distrib, h, w042289.w664505 hf A]

theorem w728096 (A : J → M.Sub ι) : w224881 (M := M) (v747052.Sub.v361912 A) = ∑ j, w224881 (A j) := by
  simp only [w224881, w322504.w476142, Finset.sum_sub_distrib, w322504.w038050, Fintype.card_prod, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring
end Blocks

theorem w937485 {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, w224881 (B x v) - w224881 (⨅ v, B x v)) ≤ ∑ l, w224881 (E l) - w224881 (⨅ l, E l) := by
  classical
  let J' : Matrix ((τ × V) × X) (ι × L) K :=
    Matrix.of fun q p => if p.2 = ℓ q.2 q.1.2 then J q.2 q.1.1 p.1 else 0
  let S' : Matrix (ι × L) ((τ × V) × X) K :=
    Matrix.of fun p q => if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0
  have hJ' : ∀ z s v x,
      v089970 M.W J' z ((s, v), x) = v089970 M.W (J x) (fun i => z (i, ℓ x v)) s := by
    intro z s v x
    simp only [w830422, J', Matrix.of_apply, Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have w337794 : J' * S' = 1 := by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp only [J', S', Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Matrix.mul_apply, hS, Matrix.one_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true, (hℓ x).eq_iff, Matrix.one_apply, Prod.mk.injEq, and_true]
      split_ifs <;> simp_all
    · simp [hx]
  have w069986 : map J' (⊤ : M.Sub (ι × L)) = ⊤ :=
    top_unique (v747052.Sub.v186788.2 fun y _ => ⟨v089970 M.W S' y, trivial, by rw [w240270, w337794, v834731]⟩)
  have ht : map J' (map (w996693 K Prod.fst) (⊤ : M.Sub ι)) ≤ map (w996693 K fun q : (τ × V) × X => (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    refine ⟨fun p => v089970 M.W (J p.2) w p.1, trivial, funext fun ⟨⟨s, v⟩, x⟩ => ?_⟩
    simp only [w491894, hJ', Function.comp_apply]
  have hB' : (v747052.Sub.v361912 E).map J' ≤ v747052.Sub.v361912 fun x => v747052.Sub.v361912 (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine v747052.Sub.v089462.2 fun x => v747052.Sub.v089462.2 fun v => ?_
    have := v747052.Sub.v186788.1 (hB x v) ⟨_, v747052.Sub.v089462.1 hz (ℓ x v), rfl⟩
    simpa only [hJ'] using this
  have h1 : (v747052.Sub.v361912 E).v663963 (w996693 K Prod.fst) = ⨅ l, E l := v747052.Sub.ext fun z => by
    simp only [v747052.Sub.w336600, v747052.Sub.v089462, w042289.v048871, Function.comp_apply]
  have h2 : (v747052.Sub.v361912 fun x => v747052.Sub.v361912 (B x)).v663963 (w996693 K fun q : (τ × V) × X => (q.1.1, q.2)) =
      v747052.Sub.v361912 fun x => ⨅ v, B x v := v747052.Sub.ext fun z => by
    simp only [v747052.Sub.w336600, v747052.Sub.v089462, w042289.v048871, Function.comp_apply]
  have key := w770366 w069986 ht hB'
  rw [h1, h2] at key
  simp only [w728096] at key
  rw [Finset.sum_sub_distrib]
  linarith

end w097391
end w357961.w080701
