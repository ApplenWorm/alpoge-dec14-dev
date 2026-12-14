module

public import P.M02025
public import P.M40806
public import P.M74115
public import P.M56281
public import P.M04081
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756
public import P.M74183

@[expose] public section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w296662.w565755.v249888

open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (w623087 w287216 w816164)

namespace w166246

variable {p : ℕ} [Fact p.Prime]

open w416202

theorem w517262 {σ : Type} [DecidableEq σ] (α γ : σ) : w601374 α γ (0 : v608917 p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [w601374, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [w601374, Matrix.updateRow_ne hk]

theorem w636880 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (w080701.w702044 p)ˣ) :
    w601374 α γ ((p : v608917 p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : w080701.w702044 p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : w080701.w702044 p))) *
        w601374 α γ ((p : v608917 p) ^ i * WittVector.teichmuller p (t : w080701.w702044 p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [w601374, h, mul_comm]
    · simp [w601374, Pi.single_apply, hl, h]
  · simp [w601374, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem w306511 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (w601374 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → v608917 p) = w601374 α γ ((p : v608917 p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [w601374, Pi.single_apply]
  · simp [w601374, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem w636528 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → w131897 → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((w601374 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [w601374, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [w601374, Matrix.one_apply, hk]

theorem w281562 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → w131897 → ZMod q}
    (hE : w369767 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    w369767 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (w080701.w546029 f)

end w166246

open w166246 w416202 in
theorem w975893 : w166246 := by
  intro lim w253493 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t w713276 hE w378092
  show ξ E (w601374 α γ ((p : v608917 p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : v608917 p, w012146 (w601374 α γ c) := fun c =>
    w791816.w008069 _ (by rw [w414201 w713276]; exact isUnit_one)
  have hU := w281562 hE w713276 ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := w636528 (p := p) w713276 i E
  have int : ξ E (w601374 α γ ((p : v608917 p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → w131897 → ZMod (p ^ n) => w369767 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (w601374 α γ ((p : ℤ) ^ i)) 1 a hE hU' (w791816.w008069 1 (by simp))
    have e : 1 * (w601374 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → v608917 p) = w601374 α γ ((p : v608917 p) ^ i) := by
      rw [Matrix.one_mul, w306511]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.w381272 E a α γ i 1 w713276 hE w378092)
  by_cases ht : t = 0
  · subst ht
    have e : w601374 α γ ((p : v608917 p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, w517262]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (w080701.w702044 p)ˣ := Units.mk0 t ht
  have w753228 : WittVector.teichmuller p t = WittVector.teichmuller p (u : w080701.w702044 p) := rfl
  have diag : ∀ E' : σ → w131897 → ZMod (p ^ n), w369767 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : w080701.w702044 p)))) a = ζ E' a := by
    intro E' w745764
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (w080701.w702044 p)ˣ) γ u) w745764
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (w080701.w702044 p)ˣ) γ u k : (w080701.w702044 p)ˣ) : w080701.w702044 p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : w080701.w702044 p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := w253493 lim p W n ζ ξ κ hn hp hex hR hT _ a (w122698.w935803 γ u) diag E _ hE
    (frame ((p : v608917 p) ^ i * WittVector.teichmuller p (u : w080701.w702044 p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : w080701.w702044 p))) *
      w601374 α γ ((p : v608917 p) ^ i * WittVector.teichmuller p (u : w080701.w702044 p)) =
      w419834 γ u (w601374 α γ ((p : v608917 p) ^ i)) := by
    rw [← w636880 w713276 i u, w122698.w416043]
  obtain ⟨N, keep, tor⟩ := hR.w208618 E γ hE
  have h := tor (w601374 α γ ((p : v608917 p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [w753228]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| w721124.w666648 lim N (keep a) _ h

end w920300.w296662.w565755.v249888
