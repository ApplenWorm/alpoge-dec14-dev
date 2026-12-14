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
  rw [v747052.Sub.w668941, v105341, Submodule.mem_inf, v089462]
  refine and_congr Iff.rfl (v205885.trans (v089462.trans (forall_congr' fun i => ?_)))
  refine iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  show ∑ q : ι × κ, _ • x q = x (i, k)
  rw [Finset.sum_eq_single (i, k) (fun q _ hq => by aesop (add simp Prod.ext_iff)) (by simp)]
  simp

theorem w957419 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.w668941 T ≤ S'.w668941 T' :=
  fun _ hx => w851346.2 ⟨fun k => h ((w851346.1 hx).1 k), fun i => h' ((w851346.1 hx).2 i)⟩

theorem w946293 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').w668941 T = S.w668941 T ⊓ S'.w668941 T := by
  ext x
  simp [w851346, forall_and]
  tauto

theorem w243068 (T : M.Sub κ) : (⊥ : M.Sub ι).w668941 T = ⊥ :=
  bot_unique fun _ hx => (Submodule.mem_bot K).2 <| funext fun p =>
    congrFun ((Submodule.mem_bot K).1 ((w851346.1 hx).1 p.2)) p.1

theorem w298682 (S : M.Sub ι) (T : M.Sub κ) : T.w668941 S = (S.w668941 T).v663963 (w996693 K (Equiv.prodComm ι κ)) := by
  ext x
  rw [w336600, w851346, w851346]
  exact And.comm

theorem w169622 {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.w668941 S ≤ B.v663963 (w996693 K (Equiv.prodComm ι κ)) ↔ S.w668941 T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (w298682 S T).trans_le (v698166 _ h)⟩
  have := w336600.1 (h (show x ∘ Prod.swap ∈ (T.w668941 S).1 from w851346.2 (w851346.1 hx).symm))
  exact this

omit [Fintype ι'] [Fintype κ'] in
theorem w065862 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => v089970 M.W (t ⊗ₖ t') x (i', k')) = v089970 M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [w830422, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem w501363 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => v089970 M.W (t ⊗ₖ t') x (i', k')) = v089970 M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [w830422, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, smul_comm (t _ _)]
  exact Finset.sum_comm

theorem w028139 (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.w668941 T).map (t ⊗ₖ t') ≤ (S.map t).w668941 (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hc, hr⟩ := w851346.1 hx
  refine w851346.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · rw [w065862]
    exact v501117.2 ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hc k), rfl⟩
  · rw [w501363]
    exact v501117.2 ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hr i), rfl⟩

theorem w719902 (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.v663963 t).w668941 (T.v663963 t') ≤ (S.w668941 T).v663963 (t ⊗ₖ t') :=
  w122697.1 <| (w028139 _ _ t t').trans <|
    w957419 ((v144200 t).l_u_le S) ((v144200 t').l_u_le T)

theorem w188870 [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.w668941 T ⊓ v663963 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ v663963 t ⊥).w668941 T := by
  ext x
  have hcol : ∀ k, v089970 M.W t (fun i => x (i, k)) = fun i' => v089970 M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k) :=
    fun k => by simp [w065862, Matrix.one_apply]
  simp only [v105341, Submodule.mem_inf, w851346, v205885, v254729, Submodule.mem_bot, hcol,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

private theorem w617849 [DecidableEq ι] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix κ' κ K) :
    S.w668941 T ⊓ v663963 ((1 : Matrix ι ι K) ⊗ₖ t) ⊥ = S.w668941 (T ⊓ v663963 t ⊥) := by
  ext x
  have w908846 : ∀ i, v089970 M.W t (fun k => x (i, k)) = fun k' => v089970 M.W ((1 : Matrix ι ι K) ⊗ₖ t) x (i, k') :=
    fun i => by simp [w501363, Matrix.one_apply]
  simp only [v105341, Submodule.mem_inf, w851346, v205885, v254729, Submodule.mem_bot, w908846,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

def w956745 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), v747052.v968609 𝒰 ι S → v747052.v968609 𝒰' κ T →
    w553964 (M := M) (S.w668941 T) = w553964 S * w553964 T

namespace w956745
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : w956745 𝒰 𝒰')
include h

theorem symm : w956745 𝒰' 𝒰 := fun _ _ _ _ S T hS hT => by
  rw [w298682 T S, w423731, h T S hT hS, mul_comm]

theorem v845250 [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 𝒰 ι S) (hT : v747052.v968609 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.w668941 T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).w668941 T := by
  refine w481802 ((w028139 S T t 1).trans_eq (by simp)) ?_
  have e₁ := w361357 (t ⊗ₖ (1 : Matrix κ κ K)) (S.w668941 T)
  rw [w188870, h S T hS hT, h _ T (hS.inf ((v747052.v968609.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - w553964 T * w361357 t S

theorem v691081 [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 𝒰 ι S) (hT : v747052.v968609 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.w668941 T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.w668941 (T.map t) := by
  refine w481802 ((w028139 S T 1 t).trans_eq (by simp)) ?_
  have e₁ := w361357 ((1 : Matrix ι ι K) ⊗ₖ t) (S.w668941 T)
  rw [w617849, h S T hS hT, h S _ hS (hT.inf ((v747052.v968609.bot κ').comap t))] at e₁
  rw [h S _ hS (hT.map t)]
  linear_combination e₁ - w553964 S * w361357 t T

theorem w155850 {S : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 𝒰 ι S) (hT : v747052.v968609 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.w668941 T).map (t ⊗ₖ t') = (S.map t).w668941 (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← v708928,
    h.v691081 hS hT, h.v845250 hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

theorem w353530 {S S' : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 𝒰 ι S) (hS' : v747052.v968609 𝒰 ι S')
    (hT : v747052.v968609 𝒰' κ T) : (S ⊔ S').w668941 T = S.w668941 T ⊔ S'.w668941 T := by
  refine (w481802 (sup_le (w957419 le_sup_left le_rfl) (w957419 le_sup_right le_rfl)) ?_).symm
  have e₁ := w863387 (S.w668941 T) (S'.w668941 T)
  rw [← w946293, h S T hS hT, h S' T hS' hT, h _ T (hS.inf hS') hT] at e₁
  rw [h _ T (hS.sup hS') hT]
  linear_combination w553964 T * w863387 S S' - e₁

theorem w683636 {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, v747052.v968609 𝒰 ι (S j))
    (hT : v747052.v968609 𝒰' κ T) : v747052.Sub.w668941 (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).w668941 T : M.Sub (ι × κ)) := by
  classical
  suffices ∀ s : Finset J, (s.sup S).w668941 T ≤ s.sup fun j => (S j).w668941 T by
    simpa only [Finset.sup_univ_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [w243068]
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.w353530 (hS j) (.v109439 s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem w456860 {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, v747052.v968609 𝒰 ι (S j)) (hT : ∀ j, v747052.v968609 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).w668941 (T j') ≤ B) : v747052.Sub.w668941 (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : v747052.v968609 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .v109439 _ fun j _ => hT j
  refine (h.w683636 hS hT').trans (iSup_le fun j => w169622.1 ?_)
  exact (h.symm.w683636 hT (hS j)).trans (iSup_le fun j' => w169622.2 (hB j j'))
end w956745

end w689281
end w904492
end w357961
