module

public import P.M58773

@[expose] public section

namespace w357961.v810778.w421218
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def w333211 (s a : ℕ) (f : (ι → F) → w654877) (g : (κ → F) → w654877) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → w654877) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ w646382 s L ∧
    (∀ x, w849728 (L x)) ∧ (∀ k, w843220 (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def w841702 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → w654877) : Prop :=
  w333211 s a (fun x : ι ⊕ μ → F => v777704 ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def v908891 (f : (ι → F) → w654877) (g : (κ → F) → w654877) (x : ι ⊕ κ → F) : w654877 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def w278476 (Q : Type) [Fintype Q] (f : (ι → F) → w654877) (x : Q × ι → F) : w654877 := ∏ q, f fun i => x (q, i)

lemma w887706 {f : (κ → F) → F} (hf : w843220 f) {r : (ι → F) → κ → F} (hr : ∀ k, w843220 (r · k)) :
    w843220 fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace w333211
variable {f f' : (ι → F) → w654877} {g : (κ → F) → w654877} {g' : (κ' → F) → w654877}

lemma mono (H : w333211 s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : w333211 s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, w550935 p h1, o⟩

lemma congr (H : w333211 s a f g) (e : ∀ x, f' x = f x) : w333211 s a f' g := by rwa [funext e]

lemma v376620 [IsEmpty κ] (H : w646382 s f) (hf : ∀ x, w849728 (f x)) (hg : ∀ y, g y = 1) : w333211 s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, w609473 H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : w333211 s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, w843220 (ρ · i)) :
    w333211 s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, w843220 fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).w876644 Sum.inl, .v910903 _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => w887706 (l k) hl, fun x => e _⟩

lemma target (H : w333211 s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, w843220 (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    w333211 s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => w887706 (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : w333211 s a f g) (H' : w333211 s' a' f' g') :
    w333211 (s + s') (a + a') (fun x => f x * f' x) (v908891 g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', w432980, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (w609473 p (Sum.map id .inl)).mul (w609473 p' (Sum.map id .inr)),
    fun _ => (sg _).mul (w432980 _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).w876644 _, (l' k).w876644 _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [w968454]
  simp only [e x, e' x, sum_mul_sum, e1, e2, v908891, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma v078602 [Fintype μ] {f : (ι ⊕ μ → F) → w654877} (H : w333211 s a f g) :
    w333211 s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    w609473 p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).w876644 _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [w968454]
  simp only [e1, e]

lemma v227210 (Q : Type) [Fintype Q] (H : w333211 s a f g) : w333211 (card Q * s) (card Q * a) (w278476 Q f) (w278476 Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, w613196 fun q : Q => w609473 p (Sum.map (q, ·) (q, ·)),
    fun _ => w849728.v227210 fun _ => sg _, fun k => (l k.2).w876644 _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [w278476, e, e1, ← prod_mul_distrib, ← w763400, ← w058609]

lemma w104874 (T : ℕ) (H : w333211 s a f g) :
    w777142 s 0 a (fun x : v188849 T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, w379299.v807956 p, fun _ => w849728.v227210 fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← w763400]

lemma v107255 (H : w333211 s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, w843220 (ρ · i)) :
    w333211 (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : w843220 fun x : ι' ⊕ Unit → F => x (.inr ()) := .v910903 _
  have Z : w333211 1 0 (fun x : ι' ⊕ Unit → F => v777704 (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    v376620 (w722664 v v v fun a _ _ => a = 0) (fun _ => w849728.v777704 _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).v078602.target (fun y k => y (.inr k)) (fun _ => .v910903 _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, w967944]

lemma v084743 {w976281 : Type} {g'' : (w976281 → F) → w654877} (H : w333211 s a f (v908891 g (v908891 g' g''))) :
    w333211 s a f (v908891 (v908891 g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .v910903 _) fun _ => (mul_assoc ..).symm

lemma v189870 {r : ℕ} (H : w333211 s a f (v908891 g (w278476 (Fin r) g))) : w333211 s a f (w278476 (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .v910903 _) fun y => by
    simp only [v908891, w278476, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end w333211

lemma w841702.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → w654877} {g : (κ → F) → w654877} {g' : (κ' → F) → w654877}
    (H : w841702 s a φ g) (H' : w333211 s' a' f g') :
    w333211 (s + s') (card μ + (a + a')) (fun x => f (φ x)) (v908891 g g') :=
  (w333211.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .v910903 _)).v078602.congr
    fun x => (w967944 (φ x) f).symm

end
end w357961.v810778.w421218
