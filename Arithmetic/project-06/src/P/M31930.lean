module

public import P.M17294
import P.M18360
import P.M87874

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace w357961
namespace w904492
namespace w689281
open v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem w851346 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.w668941 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr v089462 (v205885.trans (v089462.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (w216599 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem w957419 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.w668941 T ≤ S'.w668941 T' :=
  fun _ hx => w851346.2 ⟨fun k => h ((w851346.1 hx).1 k), fun i => h' ((w851346.1 hx).2 i)⟩

theorem w946293 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').w668941 T = S.w668941 T ⊓ S'.w668941 T := w998530 fun x => by
  simp only [w851346, v695908, forall_and]
  tauto

theorem w243068 (T : M.Sub κ) : (⊥ : M.Sub ι).w668941 T = ⊥ := bot_unique fun _ hx =>
  v860310.2 (funext fun p => congrFun (v860310.1 ((w851346.1 hx).1 p.2)) p.1)

theorem w298682 (S : M.Sub ι) (T : M.Sub κ) : T.w668941 S = (S.w668941 T).v663963 (w996693 K (Equiv.prodComm ι κ)) :=
  w998530 fun x => by
    rw [w336600, w851346, w851346]
    exact and_comm

theorem w169622 {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.w668941 S ≤ B.v663963 (w996693 K (Equiv.prodComm ι κ)) ↔ S.w668941 T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (w298682 S T).trans_le (v698166 _ h)⟩
  exact w336600 (x := fun p => x p.swap).1 (h (w851346.2 (w851346.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem w065862 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => v089970 M.W (t ⊗ₖ t') x (i', k')) = v089970 M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [w830422, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem w501363 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => v089970 M.W (t ⊗ₖ t') x (i', k')) = v089970 M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [w830422, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem w028139 (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.w668941 T).map (t ⊗ₖ t') ≤ (S.map t).w668941 (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := w851346.1 hx
  refine w851346.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (w065862 t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (w501363 t t' x i').symm⟩

theorem w719902 (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.v663963 t).w668941 (T.v663963 t') ≤ (S.w668941 T).v663963 (t ⊗ₖ t') :=
  w122697.1 ((w028139 _ _ t t').trans (w957419 (w122697.2 le_rfl) (w122697.2 le_rfl)))

theorem w188870 [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.w668941 T ⊓ v663963 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ v663963 t ⊥).w668941 T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => v089970 M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      v089970 M.W t fun i => x (i, k) := fun x k => by
    simp [w065862, Matrix.one_apply]
  refine w998530 fun x => ?_
  simp only [v695908, w851346, v205885, v860310, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def w956745 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), v747052.v968609 𝒰 ι S → v747052.v968609 𝒰' κ T →
    w553964 (M := M) (S.w668941 T) = w553964 S * w553964 T

namespace w956745
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : w956745 𝒰 𝒰')
include h

theorem symm : w956745 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [w298682, w423731, h S T hS hT, mul_comm]

theorem v845250 [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 𝒰 ι S) (hT : v747052.v968609 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.w668941 T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).w668941 T := by
  refine w481802 ((w028139 S T t 1).trans_eq (by rw [v747052.Sub.v117787])) (le_of_eq ?_)
  have w012600 := w361357 (t ⊗ₖ (1 : Matrix κ κ K)) (S.w668941 T)
  rw [w188870, h _ _ hS hT, h _ _ (hS.inf ((v747052.v968609.bot _).comap t)) hT, w361357 t S] at w012600
  rw [h _ _ (hS.map t) hT]
  linarith

theorem v691081 [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 𝒰 ι S) (hT : v747052.v968609 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.w668941 T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.w668941 (T.map t) := by
  refine le_antisymm ((w028139 S T 1 t).trans_eq (by rw [v747052.Sub.v117787])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.v845250 hT hS t).ge
    (w851346 (x := fun p => y p.swap).2 (w851346.1 hy).symm)
  refine ⟨fun p => x p.swap, w851346.2 (w851346.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem w155850 {S : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 𝒰 ι S) (hT : v747052.v968609 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.w668941 T).map (t ⊗ₖ t') = (S.map t).w668941 (T.map t') := by
  classical
  rw [← h.v691081 (hS.map t) hT, ← h.v845250 hS hT, v708928, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem w353530 {S S' : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 𝒰 ι S) (hS' : v747052.v968609 𝒰 ι S')
    (hT : v747052.v968609 𝒰' κ T) : (S ⊔ S').w668941 T = S.w668941 T ⊔ S'.w668941 T := by
  refine (w481802 (sup_le (w957419 le_sup_left le_rfl) (w957419 le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have w993968 := w863387 (M := M) (S.w668941 T) (S'.w668941 T)
  rw [← w946293, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at w993968
  rw [h _ _ (hS.sup hS') hT]
  linear_combination w553964 T * w863387 S S' - w993968

theorem w683636 {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, v747052.v968609 𝒰 ι (S j))
    (hT : v747052.v968609 𝒰' κ T) : v747052.Sub.w668941 (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).w668941 T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (w243068 T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.w353530 (hS j) (v747052.v968609.v109439 s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem w456860 {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, v747052.v968609 𝒰 ι (S j)) (hT : ∀ j, v747052.v968609 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).w668941 (T j') ≤ B) : v747052.Sub.w668941 (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : v747052.v968609 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ v747052.v968609.v109439 _ fun j _ => hT j
  refine (h.w683636 hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact w169622.1 ((h.symm.w683636 hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => w169622.2 (hB j j')))
end w956745

end w689281
end w904492
end w357961
