import P.M67588

set_option autoImplicit false
noncomputable section
namespace w399838.K
open Finset w060607 Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [v405338 K α] [v405338 K β] [v405338 K γ] [v405338 K δ] [v405338 K E]

theorem v132842 (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : w299855 K s f j] (l : j ≤ n := by first | decide | omega) : w704041 K (s.v836415 n) f :=
  mono h.p.h (s.up l)
theorem v015092 (s : Sc) (n : ℕ) {b : β} {j : ℕ} [h : w299855 K s (fun _ : Unit => b) j] (l : j ≤ n := by first | decide | omega) :
    w436018 K (s.v836415 n) b := fun x =>
  let ⟨P, p, e⟩ := v132842 s n (h := h) l x
  (congrArg _ ((e ()).trans ((congrArg _ (MvPolynomial.eq_C_of_isEmpty (σ := Empty) P)).trans (MvPolynomial.eval_C _)))).mpr (p.2 0)
instance w299855.v376620 {f : α → β} [h : v921748 K s f i] : w299855 K s f i := ⟨h⟩
namespace v921748
theorem up {f : α → β} (h : v921748 K s f i) (l : i ≤ j := by omega) : v921748 K s f j := ⟨h.c.trans (s.up l), mono h.h (s.up l)⟩
theorem v376620 {f : α → β} [w219439 s (v811181 K α) i] {R : ℕ} (h : w704041 K R f) [w219439 s R j] : v921748 K s f (max i j) := ⟨o097893 s _ _, mono h (o097893 s _ _)⟩
theorem w733626 {f : α → β} (c : v811181 K α ≤ s.v836415 i) (h : w704041 K (w857491^[k] (s.v836415 i)) f) (l : k ≤ 99 := by omega) : v921748 K s f (i + 1) :=
  ⟨c.trans s.up, mono h (s.v512875 i k l)⟩
theorem v694194 {f g : α → β} (h : v921748 K s f i) (e : ∀ a, g a = f a) : v921748 K s g i := funext e ▸ h
theorem comp {g : β → γ} (h : v921748 K s g i) (α : Type) [v405338 K α] (f : α → β) (j : ℕ) [h' : w299855 K s f j] :
    v921748 K s (fun a => g (f a)) (max i j + 1) := w733626 h'.p.up.c (P.comp h'.p.up.c h.up.c (v224196 (s.w774495 _)) h'.p.up.h h.up.h)
section
variable [Fintype σ] [Fintype τ]
local instance (priority := 20) v361912 {f : α → σ → β} [w219439 s (v811181 K α) i] [h : ∀ x, v921748 K s (fun a => f a x) j] : v921748 K s f (max i j) :=
  ⟨o097893 s _ _, fun y => (h y.1).up.h y.2⟩
instance (priority := 30) v987712 {f : α → σ → β} {x : σ} [h : v921748 K s f i] : v921748 K s (fun a => f a x) i := ⟨h.c, fun y => h.h (x, y)⟩
instance (priority := 30) row {f : α → Matrix σ τ β} {x : σ} [h : v921748 K s f i] : v921748 K s (fun a => (f a x : τ → β)) i :=
  ⟨h.c, fun y => h.h (x, y)⟩
theorem w536605 {f : α → Matrix σ τ β} (h : v921748 K s f i) (x y) : v921748 K s (fun a => f a x y) i := ⟨h.c, fun z => h.h (x, y, z)⟩
theorem v152324 {f : α → Matrix σ τ β} (c : v811181 K α ≤ s.v836415 i) (h : ∀ x y, v921748 K s (fun a => f a x y) i) : v921748 K s f i :=
  ⟨c, fun y => (h y.1 y.2.1).h y.2.2⟩
local instance of' {f : α → σ → τ → β} [h : v921748 K s f i] : v921748 K s (fun a => Matrix.of (f a)) i := ⟨h.c, h.h⟩
instance v159054 {f : α → Matrix σ τ β} [h : v921748 K s f i] : v921748 K s (fun a => (f a)ᵀ) i := v152324 h.c fun x y => h.w536605 y x
instance w756507 {σ' τ' : Type} [Fintype σ'] [Fintype τ'] {f : α → Matrix σ τ β} {p : σ' → σ} {q : τ' → τ} [h : v921748 K s f i] :
    v921748 K s (fun a => (f a).submatrix p q) i := v152324 h.c fun x y => h.w536605 (p x) (q y)
local instance v387518 {f : α → σ → β} {p : τ → σ} [h : v921748 K s f i] : v921748 K s (fun a => f a ∘ p) i := ⟨h.c, fun y => h.h (p y.1, y.2)⟩
local instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : v921748 K s f i] [h' : v921748 K s g j] :
    v921748 K s (fun a => Sum.elim (f a) (g a)) (max i j) :=
  ⟨h.up.c, fun | (.inl x, y) => h.up.h (x, y) | (.inr x, y) => h'.up.h (x, y)⟩
instance v182749 {f : α → Matrix σ τ β} {g : β → γ} [h' : v921748 K s g j] [h : v921748 K s f i] : v921748 K s (fun a => (f a).map g) (max j i + 1) :=
  v152324 h.up.c fun x y => h'.comp α (fun a => f a x y) i
end
instance v206528 {f : α → β × γ} [h : v921748 K s f i] : v921748 K s (fun a => (f a).1) i := ⟨h.c, fun y => h.h (.inl y)⟩
instance snd {f : α → β × γ} [h : v921748 K s f i] : v921748 K s (fun a => (f a).2) i := ⟨h.c, fun y => h.h (.inr y)⟩
local instance mk' {f : α → β} {g : α → γ} [h : v921748 K s f i] [h' : v921748 K s g j] : v921748 K s (fun a => (f a, g a)) (max i j) :=
  ⟨h.up.c, Sum.rec h.up.h h'.up.h⟩
local instance v947633 {p : Prop} {_ : Decidable p} {f g : α → β} [h : v921748 K s f i] [h' : v921748 K s g j] :
    v921748 K s (fun a => if p then f a else g a) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance (priority := 2000) id' [h : w219439 s (v811181 K α) i] : v921748 K s (fun a : α => a) i := ⟨h.le, w393698 (v224196 (s.w774495 i))⟩
instance w390269 [h : w219439 s (v811181 K α) i] : v921748 K s (id : α → α) i := id'
instance w805198 [h : w219439 s (v811181 K (α × β)) i] : v921748 K s (Prod.fst : α × β → α) i := v206528 (h := id')
instance w604218 [h : w219439 s (v811181 K (α × β)) i] : v921748 K s (Prod.snd : α × β → β) i := snd (h := id')
instance (priority := 2000) const {b : β} [h : w779472 K s b j] [w219439 s (v811181 K α) i] : v921748 K s (fun _ : α => b) (max i j) := ⟨o097893 s _ _, w220534 h.up⟩
theorem comp₂ {g : β → γ → δ} (h : v921748 K s (fun p : β × γ => g p.1 p.2) i) (α : Type) [v405338 K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : w299855 K s f j] [v : w299855 K s f' k] : v921748 K s (fun a => g (f a) (f' a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨mk' (h := u.p) (h' := v.p)⟩)
section
variable [AddCommGroup β] [v : w900565 K β] {f g : α → β}
theorem sum' {t : Finset ι} {f : ι → α → β} (c : v811181 K α ≤ s.v836415 i) (u : t.card ≤ s.v836415 i) (h : ∀ x ∈ t, v921748 K s (f x) i) :
    v921748 K s (fun a => ∑ x ∈ t, f x a) (i + 1) := w733626 c (w791413 fun y => by
  simpa only [← Finset.sum_apply, ← fun a => show v405338.e _ = ∑ x ∈ t, v405338.e (f x a) from map_sum (AddMonoidHom.mk' _ v.add) _ t] using
    P.v078602 u fun x m => co (h x m).h y)
local instance v078602 {t : Finset ι} {f : α → ι → β} [w219439 s (v811181 K α) i] [w219439 s t.card k] [h : ∀ x, v921748 K s (fun a => f a x) j] :
    v921748 K s (fun a => t.sum (f a)) (max i (max k j) + 1) := sum' (o097893 s _ _) (o097893 s _ _) fun x _ => (h x).up
variable [h : v921748 K s f i] [h' : v921748 K s g j]
local instance add : v921748 K s (fun a => f a + g a) (max i j + 1) := (sum' (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (v224196 (s.w774495 _) (k := 2))
  fun | true, _ => h.up | false, _ => h'.up).v694194 fun _ => by simp
omit h' in
local instance v480196 : v921748 K s (fun a => -f a) (i + 1) := w733626 (k := 8) h.c (w791413 fun y => (congrArg _ (funext fun a => (congrFun (map_neg (AddMonoidHom.mk' _ v.add) _) y).trans
  (by simp))).mpr (P.v227210 (t := univ) (f := fun b a => cond b (v405338.e (K := K) (f a) y) ((-1 : ℤ) : K)) h.c (v224196 (s.w774495 i) (k := 2))
    fun | true, _ => co h.h y | false, _ => w220534 fun _ => w511838 (by simpa using v224196 (s.w774495 i) (k := 1)) (v224196 (s.w774495 i))))
local instance v121055 : v921748 K s (fun a => f a - g a) (max i (j + 1) + 1) := (add (g := fun a => -g a)).v694194 fun _ => sub_eq_add_neg _ _
end
variable [CommRing E] [r : w682062 K E]
theorem w453232 {t : Finset ι} {f : ι → α → E} (c : v811181 K α ≤ s.v836415 i) (u : t.card ≤ s.v836415 i) (h : ∀ x ∈ t, v921748 K s (f x) i) :
    v921748 K s (fun a => ∏ x ∈ t, f x a) (i + 1) := w733626 c (r.prod (s.w774495 i) c u fun x m => (h x m).h)
instance v227210 {t : Finset ι} {f : α → ι → E} [w219439 s (v811181 K α) i] [w219439 s t.card k] [h : ∀ x, v921748 K s (fun a => f a x) j] :
    v921748 K s (fun a => t.prod (f a)) (max i (max k j) + 1) := w453232 (o097893 s _ _) (o097893 s _ _) fun x _ => (h x).up
instance mul {f g : α → E} [h : v921748 K s f i] [h' : v921748 K s g j] : v921748 K s (fun a => f a * g a) (max i j + 1) :=
  (w453232 (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (v224196 (s.w774495 _) (k := 2)) fun | true, _ => h.up | false, _ => h'.up).v694194
    fun _ => by simp
instance pow {f : α → E} [h : v921748 K s f i] [w219439 s n j] : v921748 K s (fun a => f a ^ n) (max i j + 1) :=
  (w453232 (t := range n) (f := fun _ => f) h.up.c (o097893 s _ _) fun _ _ => h.up).v694194 fun _ => by simp
instance v964276 {E : Type} [v405338 K E] [Field E] [w682062 K E] {f : α → E} {c : E} [w779472 K s c j] [h : v921748 K s f i] :
    v921748 K s (fun a => f a / c) (max i (max i (j + 1)) + 1) :=
  have : w219439 s (v811181 K α) i := ⟨h.c⟩
  mul.v694194 fun _ => div_eq_mul_inv _ _
section
variable [Fintype σ] [Fintype τ] [Fintype υ] [w219439 s (Fintype.card τ) k]
local instance v580090 {f g : α → τ → E} [h : v921748 K s f i] [v921748 K s g j] : v921748 K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) :=
  sum' h.up.c (o097893 s (Fintype.card τ) _) fun _ _ => mul.up
local instance v481252 {f : α → Matrix σ τ E} {g : α → τ → E} [h : v921748 K s f i] [v921748 K s g j] :
    v921748 K s (fun a => f a *ᵥ g a) (max k (max i j + 1) + 1) := ⟨h.up.c, fun y => (v580090 (h := row (h := h))).h y.2⟩
local instance w951490 {f : α → τ → E} {g : α → Matrix τ σ E} [h : v921748 K s f i] [v921748 K s g j] :
    v921748 K s (fun a => f a ᵥ* g a) (max k (max j i + 1) + 1) := v481252.v694194 fun _ => (mulVec_transpose _ _).symm
instance v817012 {f : α → Matrix σ τ E} {g : α → Matrix τ υ E} [h : v921748 K s f i] [h' : v921748 K s g j] :
    v921748 K s (fun a => f a * g a) (max k (max i j + 1) + 1) := v152324 h.up.c fun x y => v580090 (f := fun a => f a x) (g := fun a => (g a)ᵀ y)
instance w033404 {f : α → Matrix τ τ E} [h : v921748 K s f i] : v921748 K s (fun a => (f a).trace) (max k i + 1) :=
  sum' h.up.c (o097893 s (Fintype.card τ) _) fun _ _ => (v987712 (h := row (h := h))).up
variable [DecidableEq τ]
instance w260374 {f g : α → Matrix τ τ E} [v921748 K s f i] [v921748 K s g j] :
    v921748 K s (fun a => @HMul.hMul _ _ _ instHMul (f a) (g a)) (max k (max i j + 1) + 1) := v817012
instance v728589 {f : α → Matrix τ τ E} [v921748 K s f i] : v921748 K s (fun a => f a ^ 2) (max k (max i i + 1) + 1) := v817012.v694194 fun _ => pow_two _
instance w778835 {f : α → Matrix τ τ E} [v921748 K s f i] : v921748 K s (fun a => f a ^ 3) (max k (max i (max k (max i i + 1) + 1) + 1) + 1) :=
  v817012.v694194 fun _ => pow_three _
instance det {f : α → Matrix τ τ E} [h : v921748 K s f i] : v921748 K s (fun a => (f a).det) (max k i + 3) :=
  have : w219439 s (v811181 K α) i := ⟨h.c⟩
  (sum' h.up.c (Fintype.card_perm.trans_le (o097893 s _ _)) fun p _ =>
    have : w219439 s (Equiv.Perm.sign p : ℤ).natAbs 0 := ⟨(Int.units_natAbs _).trans_le (v224196 s.w641148)⟩
    mul.up).v694194 fun _ => det_apply' _
omit [w219439 s (Fintype.card τ) k]
local instance v201174 {f : α → τ → E} [h : v921748 K s f i] : v921748 K s (fun a => diagonal (f a)) i :=
  have : w219439 s (v811181 K α) i := ⟨h.c⟩
  v152324 h.c fun _ _ => v947633.up
instance _root_.w399838.K.w779472.w387720 : w779472 K s (1 : Matrix τ τ E) 1 := ⟨fun y => by
  change w123946 _ (v405338.e (if y.1 = y.2.1 then (1 : E) else 0) y.2.2)
  split_ifs; exacts [w779472.v122109.al _, w779472.v665726.up (by omega) _]⟩
instance _root_.w399838.K.w779472.w979631 {x : τ} : w779472 K s (Pi.single x 1 : τ → E) 1 :=
  (funext fun _ => one_eq_pi_single : (1 : Matrix τ τ E) x = Pi.single x 1) ▸ w779472.row (h := w779472.w387720)
end
end v921748
variable (K E β) in
class w179820 [SMul E β] : Prop where
  h : ∀ {α : Type} [v405338 K α] {s i} {f : α → E} {g : α → β}, v921748 K s f i → v921748 K s g i → v921748 K s (fun a => f a • g a) (i + 1)
section
variable [SMul E β] [SMul E γ] [u : w179820 K β E] [v : w179820 K γ E] [Fintype σ] [Fintype τ]
instance : w179820 K (σ → β) E := ⟨fun h h' => ⟨h.up.c, fun y => (u.h h (.v987712 (h := h'))).h y.2⟩⟩
instance : w179820 K (Matrix σ τ β) E := inferInstanceAs (w179820 K (σ → τ → β) E)
instance : w179820 K (β × γ) E := ⟨fun h h' => ⟨h.up.c, Sum.rec (u.h h (.v206528 (h := h'))).h (v.h h (.snd (h := h'))).h⟩⟩
local instance v921748.smul {f : α → E} {g : α → β} [h : v921748 K s f i] [h' : v921748 K s g j] : v921748 K s (fun a => f a • g a) (max i j + 1) := u.h h.up h'.up
end
instance [CommRing E] [w682062 K E] : w179820 K E E := ⟨fun h h' => (v921748.mul (h := h) (h' := h')).up⟩

namespace w299855
variable [Fintype σ] [Fintype τ]
instance (priority := 20) v361912 {f : α → σ → β} [w219439 s (v811181 K α) i] [h : ∀ x, w299855 K s (fun a => f a x) j] : w299855 K s f (max i j) :=
  ⟨.v361912 (h := fun x => (h x).p)⟩
instance (priority := 20) mk' {f : α → β} {g : α → γ} [h : w299855 K s f i] [h' : w299855 K s g j] : w299855 K s (fun a => (f a, g a)) (max i j) :=
  ⟨.mk' (h := h.p) (h' := h'.p)⟩
instance of' {f : α → σ → τ → β} [h : w299855 K s f i] : v921748 K s (fun a => Matrix.of (f a)) i := .of' (h := h.p)
instance v387518 {f : α → σ → β} {p : τ → σ} [h : w299855 K s f i] : v921748 K s (fun a => f a ∘ p) i := .v387518 (h := h.p)
instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : w299855 K s f i] [h' : w299855 K s g j] :
    v921748 K s (fun a => Sum.elim (f a) (g a)) (max i j) := .elim (h := h.p) (h' := h'.p)
section
variable {f g : α → β} [h : w299855 K s f i] [h' : w299855 K s g j]
instance v947633 {p : Prop} {_ : Decidable p} : v921748 K s (fun a => if p then f a else g a) (max i j) := .v947633 (h := h.p) (h' := h'.p)
instance smul [SMul E β] [w179820 K β E] {c : α → E} [v921748 K s c k] : v921748 K s (fun a => c a • g a) (max k j + 1) := .smul (h' := h'.p)
variable [AddCommGroup β] [w900565 K β]
instance add : v921748 K s (fun a => f a + g a) (max i j + 1) := .add (h := h.p) (h' := h'.p)
instance v121055 : v921748 K s (fun a => f a - g a) (max i (j + 1) + 1) := .v121055 (h := h.p) (h' := h'.p)
instance v480196 : v921748 K s (fun a => -f a) (i + 1) := .v480196 (h := h.p)
instance v078602 {t : Finset ι} {f : α → ι → β} [w219439 s (v811181 K α) i] [w219439 s t.card k] [h : ∀ x, w299855 K s (fun a => f a x) j] :
    v921748 K s (fun a => t.sum (f a)) (max i (max k j) + 1) := .v078602 (h := fun x => (h x).p)
end
variable [CommRing E] [w682062 K E] {f g : α → τ → E} [h : w299855 K s f i] [h' : w299855 K s g j]
instance v201174 [DecidableEq τ] : v921748 K s (fun a => diagonal (f a)) i := .v201174 (h := h.p)
variable [w219439 s (Fintype.card τ) k]
instance v580090 : v921748 K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) := have := h'.p; .v580090 (h := h.p)
instance v481252 {M : α → Matrix σ τ E} [v921748 K s M l] : v921748 K s (fun a => M a *ᵥ g a) (max k (max l j + 1) + 1) := have := h'.p; .v481252
instance w951490 {M : α → Matrix τ σ E} [v921748 K s M l] : v921748 K s (fun a => f a ᵥ* M a) (max k (max l i + 1) + 1) := .w951490 (h := h.p)
end w299855
end w399838.K
