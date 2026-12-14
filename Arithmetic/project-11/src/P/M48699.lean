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

theorem w653543 {A B : M.Sub ι} (h : A ≤ B) : w224881 B ≤ w224881 A := sub_le_sub_left (w367611.monotone h) _

theorem w621018 (t : Matrix κ ι K) (B : M.Sub κ) :
    w224881 (M := M) (B.v663963 t) = w224881 B - w224881 (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := w361357 t (⊤ : M.Sub ι)
  have h₂ := w361357 (M := M) t (B.v663963 t)
  have h₃ := w863387 (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [v116500, inf_eq_right.2 (v698166 t bot_le)] at h₂
  simp only [w224881]
  linarith

theorem w770366 {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (w069986 : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    w224881 B' - w224881 (M := M) (B'.v663963 t') ≤ w224881 B - w224881 (M := M) (B.v663963 t) := by
  have h₁ := w621018 (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : w224881 (M := M) (v663963 J (map t' ⊤ ⊔ B')) ≤ w224881 (M := M) (map t ⊤ ⊔ B) :=
    w653543 (w122697.1 (by rw [v747052.Sub.v732127]; exact sup_le_sup ht hB))
  rw [w069986, top_sup_eq, w224881.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [w621018, w621018 t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem w462826 (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    w224881 (w042289.w498900 f A) = ∑ j, w224881 (A j) := by
  have top : w042289.w498900 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (w042289.w410740 f).2 fun _ => v900321 _
  simp only [w224881, Finset.sum_sub_distrib]
  rw [← top, w042289.w664505 hf, w042289.w664505 hf]

theorem w728096 (A : J → M.Sub ι) : w224881 (M := M) (v747052.Sub.v361912 A) = ∑ j, w224881 (A j) := by
  have e : v747052.Sub.v361912 A = w042289.w498900 (fun j i => (i, j)) A :=
    w998530 fun _ => v089462.trans (w042289.w410740 _).symm
  rw [e]
  exact w462826 ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem w937485 {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, w224881 (B x v) - w224881 (⨅ v, B x v)) ≤ ∑ l, w224881 (E l) - w224881 (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have w376498 (F : ι × L → M.W) (φ : X × V) :
      (fun j => v089970 M.W 𝒥 F (j, φ)) = v089970 M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, w830422, Fintype.sum_prod_type]
  have key := w770366 (M := M) (t := w996693 K (Prod.fst : ι × L → ι))
    (t' := w996693 K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := v747052.Sub.v361912 E)
    (B' := v747052.Sub.v361912 fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : v663963 (w996693 K (Prod.fst : ι × L → ι)) (v747052.Sub.v361912 E) = (⨅ l, E l : M.Sub ι) :=
      w998530 fun F => w336600.trans (v089462.trans (w042289.v048871 (x := F)).symm)
    have e' : v663963 (w996693 K fun k : τ × X × V => (k.1, k.2.1)) (v747052.Sub.v361912 fun φ : X × V => B φ.1 φ.2) =
        v747052.Sub.v361912 fun x => (⨅ v, B x v : M.Sub τ) := w998530 fun _ => by
      simp only [w336600, v089462, w042289.v048871, Prod.forall]
      rfl
    rwa [e, e', w728096, w728096, w728096, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine v554012 (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine w708436.2 ⟨fun k => v089970 M.W (J k.2) F k.1, v900321 _, funext fun k => ?_⟩
    rw [w491894]
    exact (congrFun (w376498 (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact v089462.2 fun φ => w376498 F φ ▸ hB φ.1 φ.2 ⟨_, v089462.1 hF _, rfl⟩

end w097391
end w357961.w080701
