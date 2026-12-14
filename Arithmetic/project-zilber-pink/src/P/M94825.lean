module
public import P.M55494

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def w375392 : {B : ℕ} → (Fin B → S → S → w654877) → (S → w654877) → S → w654877
  | 0, _, v => v
  | _ + 1, w193074, v => fun s => ∑ s', w193074 0 s s' * w375392 (fun c => w193074 c.succ) v s'

lemma w755164 {B : ℕ} (w193074 : Fin (B + 1) → S → S → w654877) (v : S → w654877) (s : S) :
    w375392 w193074 v s = ∑ s', w193074 0 s s' * w375392 (fun c => w193074 c.succ) v s' := rfl

lemma w529281 {B : ℕ} (u : S → w654877) (w193074 : Fin (B + 1) → S → S → w654877) (v : S → w654877) :
    ∑ s, u s * w375392 w193074 v s = ∑ s', (∑ s, u s * w193074 0 s s') * w375392 (fun c => w193074 c.succ) v s' := by
  simp only [w755164, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma w493989 {n : ℕ} (G : (Fin (n + 1) → S) → w654877) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma w249946 {B : ℕ} (u : S → w654877) (w193074 : Fin B → S → S → w654877) (v : S → w654877) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, w193074 c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * w375392 w193074 v s := by
  induction B generalizing u with
  | zero => rw [w493989]; simp [w375392]
  | succ B ih =>
    rw [w529281, ← ih, w493989, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero,
      ← Fin.succ_castSucc]
    ring

lemma w979641 {B : ℕ} {w193074 : Fin B → S → S → w654877} {v : S → w654877} (h : ∀ c s s', w988864 lo hi (w193074 c s s'))
    (w573381 : ∀ s, w988864 lo hi (v s)) (s : S) : w988864 lo hi (w375392 w193074 v s) := by
  induction B generalizing s with
  | zero => exact w573381 s
  | succ B ih => exact w988864.v078602 fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma w576507 {B g m : ℕ} {w193074 : Fin B → S → S → w654877} {v : S → w654877} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', w225675 D (w193074 c s s') ≤ 2 ^ m) (w573381 : ∀ s, w225675 D (v s) ≤ 2 ^ m) (s : S) :
    w225675 D (w375392 w193074 v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [w375392] using w573381 s
  | succ B ih =>
    calc w225675 D (w375392 w193074 v s)
        ≤ ∑ s', w225675 D (w193074 0 s s' * w375392 (fun c => w193074 c.succ) v s') := w645316 _ _
      _ ≤ 2 ^ (g + (m + (B * (g + m) + m))) :=
        w243307 hS fun s' => w186693 (h 0 s s') (ih (fun c => h c.succ) s')
      _ = 2 ^ ((B + 1) * (g + m) + m) := by congr 1; ring

end
end w357961.v810778
