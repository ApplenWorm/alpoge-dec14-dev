module
public import P.M49581
public import P.M22454
public import P.M20613
public import P.M85138
public import P.M86677
public import P.M69789

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w904492 w357961.w904492.w042289 w357961.w904492.w327440 w357961.w904492.w175413

variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k)

def w429543 (m : Multiset (Fin k)) : K[X] := (m.map fun v => w881701 (D.g v) 0).prod

def w868658 : Multiset (Fin k) := Finset.univ.val.bind fun v => Multiset.replicate (2 * D.R v) v

def w111032 (e : ℕ) (m : Multiset (Fin k)) (N : ℕ) : M.Sub (Fin N) :=
  (D.w643321 e (N + Multiset.card m)).v663963 (w165934 (w429543 D m) N (N + Multiset.card m))

theorem w427630 (m : Multiset (Fin k)) : (w429543 D m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [w429543]
  | cons v m ih =>
    simp only [w429543, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact (natDegree_mul_le).trans (by have := w429412 (D.g v) 0; omega)

theorem w892096 (e : ℕ) : w111032 D e 0 e = D.w915440 e := by
  simp only [w111032, w429543, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero,
    w672041, D.w679123]
  exact v747052.Sub.w814341 _

theorem w121484 {e : ℕ} (he : e ≤ 2 * D.w492462 + 1) : w111032 D e (w868658 D) e = D.w977455 e e := by
  have hcard : Multiset.card (w868658 D) = 2 * D.w492462 := by
    rw [w868658, Multiset.card_bind, w904492.v999155.w492462, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have w728137 : w429543 D (w868658 D) = D.w524508 := by
    simp [w429543, w868658, Multiset.map_bind, Multiset.prod_bind, w904492.v999155.w524508,
      Finset.prod_eq_multiset_prod]
  simp only [w111032, w728137, w904492.v999155.w977455, min_eq_left he]
  rw [hcard]

theorem w630318 {e e' : ℕ} (he : e ≤ e') (α β : K) :
    (D.w643321 e e').map (w271316 α β e') ≤ D.w643321 e (e' + 1) := by
  rw [v747052.Sub.v750146, w904492.v999155.w643321, w904492.v999155.w643321]
  refine iSup_le fun i => ?_
  have hi := i.isLt
  rw [← v747052.Sub.v750146, v747052.Sub.v708928, w132857,
    w250377 _ (by rw [natDegree_X_pow]; omega)]
  have hsplit : (C α * X + C β) * X ^ (i : ℕ) = C α * X ^ ((i : ℕ) + 1) + C β * X ^ (i : ℕ) := by ring
  rw [hsplit, w540075, w203071, w203071]
  refine (w645948.v047842 _ _ _).trans (sup_le ?_ ?_)
  · exact (v747052.Sub.w605169 _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ) + 1, by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)
  · exact (v747052.Sub.w605169 _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ), by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)

theorem w517521 (F : K[X]) {N j : ℕ} (hF : F.natDegree ≤ j) (α β : K) :
    w165934 F (N + 1) (N + j + 1) * w271316 α β N = w271316 α β (N + j) * w165934 F N (N + j) := by
  have h1 := natDegree_linear_le (a := α) (b := β)
  rw [w132857, w132857, w250377 _ (by omega), w250377 _ (by omega), mul_comm F]

theorem w839415 (e : ℕ) (v : Fin k) (m : Multiset (Fin k)) (N : ℕ) :
    w111032 D e (v ::ₘ m) N = (w111032 D e m (N + 1)).v663963 (w271316 (D.g v 0 0) (D.g v 0 1) N) := by
  have h1 := natDegree_linear_le (a := D.g v 0 0) (b := D.g v 0 1)
  have w724196 : w881701 (D.g v) 0 * (m.map fun w => w881701 (D.g w) 0).prod =
      (m.map fun w => w881701 (D.g w) 0).prod * (C (D.g v 0 0) * X + C (D.g v 0 1)) := by
    rw [mul_comm]; rfl
  simp only [w111032, w429543, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  rw [v747052.Sub.v915491, w132857, w250377 _ (by omega), w724196, Multiset.card_cons,
    show N + (Multiset.card m + 1) = N + 1 + Multiset.card m by omega]

theorem w493559 {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (α β : K) :
    (w111032 D e m N).map (w271316 α β N) ≤ w111032 D e m (N + 1) := by
  rw [v747052.Sub.v750146, w111032, w111032, v747052.Sub.v915491,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    w517521 _ (w427630 D m), ← v747052.Sub.v915491]
  exact v747052.Sub.v698166 _ (v747052.Sub.v750146.1 (w630318 D he α β))

theorem w294547 {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (v : Fin k) :
    w111032 D e m N ≤ w111032 D e (v ::ₘ m) N := by
  rw [w839415, ← v747052.Sub.v750146]
  exact w493559 D he _ _

variable [Infinite K]

theorem w289375 {α β : K} (h : D.w932892 (β, -α)) {e e' : ℕ} (he : e ≤ e') :
    (D.w643321 e (e' + 1)).v663963 (w271316 α β e') = D.w643321 e e' := by
  have hab : (α, β) ≠ 0 := by
    rintro h0
    have hα : α = 0 := congrArg Prod.fst h0
    have hβ : β = 0 := congrArg Prod.snd h0
    exact h.1 (by simp [hα, hβ])
  have hq : C α * X + C β ≠ 0 := by
    intro h0
    apply hab
    have h1 := congrArg (fun f => f.coeff 1) h0
    have w918091 := congrArg (fun f => f.coeff 0) h0
    simp at h1 w918091
    simp [h1, w918091]
  refine le_antisymm ?_ (v747052.Sub.v750146.1 (w630318 D he α β))
  have hC : (D.w643321 e (e' + 1)).v663963 (w271316 α β e') ≤ D.w915440 e' := by
    rw [← D.w933833 h e']
    exact v747052.Sub.v698166 _ (D.w600021 (by omega))
  have w428092 : ((D.w643321 e (e' + 1)).v663963 (w271316 α β e')).map (w271316 α β e') ≤
      (D.w643321 e e').map (w271316 α β e') := by
    rw [← D.w007549 hab he]
    exact le_inf (v747052.Sub.v142627 _ _) (v747052.Sub.v146988 _ hC)
  have hinj : v747052.Sub.v663963 (M := M.tov747052) (w271316 α β e') ⊥ = ⊥ := by
    rw [w132857]
    exact w011500 hq e' 1 natDegree_linear_le
  calc (D.w643321 e (e' + 1)).v663963 (w271316 α β e')
      ≤ ((D.w643321 e e').map (w271316 α β e')).v663963 (w271316 α β e') := v747052.Sub.v750146.1 w428092
    _ = D.w643321 e e' := by rw [v747052.Sub.v466605, hinj, sup_bot_eq]

theorem w238291 {α β : K} (h : D.w932892 (β, -α)) {e N : ℕ} {m : Multiset (Fin k)}
    (he : e ≤ N + Multiset.card m) :
    (w111032 D e m (N + 1)).v663963 (w271316 α β N) = w111032 D e m N := by
  rw [w111032, w111032, v747052.Sub.v915491,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    w517521 _ (w427630 D m), ← v747052.Sub.v915491, w289375 D h he]

end w883580
