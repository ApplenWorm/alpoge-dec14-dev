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
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → w654877) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    w646382 s L ∧ (∀ x, w849728 (L x)) ∧ (∀ k, w843220 (r · k)) ∧
    ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def w841702 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → w654877) : Prop :=
  w333211 s a (fun x : ι ⊕ μ → F => v777704 ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def v908891 (f : (ι → F) → w654877) (g : (κ → F) → w654877) (x : ι ⊕ κ → F) : w654877 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def w278476 (Q : Type) [Fintype Q] (f : (ι → F) → w654877) (x : Q × ι → F) : w654877 := ∏ q, f fun i => x (q, i)

lemma w887706 {f : (κ → F) → F} (hf : w843220 f) {r : (ι → F) → κ → F} (hr : ∀ k, w843220 (r · k)) :
    w843220 fun x => f (r x) :=
  let ⟨k, φ, e⟩ := hf; let ⟨i, ψ, e'⟩ := (hr k).map φ; ⟨i, ψ, fun x => (e _).trans (e' x)⟩

namespace w333211
variable {f f' : (ι → F) → w654877} {g : (κ → F) → w654877} {g' : (κ' → F) → w654877}

lemma mono (H : w333211 s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : w333211 s' a' f g :=
  let ⟨A, i, L, r, hA, hL, R⟩ := H; ⟨A, i, L, r, hA.trans h2, w550935 hL h1, R⟩

lemma congr (H : w333211 s a f g) (e : ∀ x, f' x = f x) : w333211 s a f' g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, h⟩ := H; ⟨A, i, L, r, hA, hL, hs, hr, fun x => (e x).trans (h x)⟩

lemma v376620 [IsEmpty κ] (H : w646382 s f) (hf : ∀ x, w849728 (f x)) (hg : ∀ y, g y = 1) : w333211 s 0 f g := by
  refine ⟨Empty, inferInstance, fun x => f fun i => x (.inl i), fun _ => isEmptyElim, by simp,
    w609473 H Sum.inl, fun _ => hf _, isEmptyElim, fun x => ?_⟩
  simp [hg]

lemma comp (H : w333211 s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, w843220 (ρ · i)) :
    w333211 s a (fun x => f (ρ x)) g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  have hσ : ∀ j, w843220 fun y : ι' ⊕ A → F => Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr) j := by
    rintro (i | b)
    exacts [(hρ i).w876644 _, .v910903 _]
  ⟨A, _, fun y => L (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)),
    fun y => r (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)), hA, w516496.comp hL hσ,
    fun _ => hs _, fun k => w887706 (hr k) hσ, fun x => e (ρ x)⟩

lemma target (H : w333211 s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, w843220 (ρ · k))
    (e' : ∀ y, g y = g' (ρ y)) :
    w333211 s a f g' :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  ⟨A, i, L, fun x => ρ (r x), hA, hL, hs, fun k => w887706 (hρ k) hr,
    fun x => by simp [e, e']⟩

lemma mul (H : w333211 s a f g) (H' : w333211 s' a' f' g') :
    w333211 (s + s') (a + a') (fun x => f x * f' x) (v908891 g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y => L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y => Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp; omega, w516496.mul (w609473 hL _) (w609473 hL' _),
    fun y => (hs _).mul (hs' _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(hr k).w876644 _, (hr' k).w876644 _]
  · dsimp only
    rw [e, e', sum_mul_sum, w968454]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [Sum.elim_comp_map, v908891]
    ring

lemma v078602 [Fintype μ] {f : (ι ⊕ μ → F) → w654877} (H : w333211 s a f g) :
    w333211 s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j => Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    funext j; rcases j with (_ | _) | _ <;> rfl
  refine ⟨μ ⊕ A, inferInstance, fun y => L fun j => y (Equiv.sumAssoc ι μ A j),
    fun y => r fun j => y (Equiv.sumAssoc ι μ A j), by simp; omega,
    w609473 hL (Equiv.sumAssoc ι μ A), fun _ => hs _, fun k => (hr k).w876644 (Equiv.sumAssoc ι μ A),
    fun x => ?_⟩
  simp only [e, w968454, h]

lemma v227210 (Q : Type) [Fintype Q] (H : w333211 s a f g) :
    w333211 (card Q * s) (card Q * a) (w278476 Q f) (w278476 Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y => ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p => r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    w613196 fun q => w609473 hL (Sum.map (q, ·) (q, ·)), fun _ => w849728.v227210 fun _ => hs _,
    fun p => (hr p.2).w876644 (Sum.map (p.1, ·) (p.1, ·)), fun x => ?_⟩
  simp only [w278476, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← w763400, ← w058609]
  rfl

lemma w104874 (T : ℕ) (H : w333211 s a f g) :
    w777142 s 0 a (fun x : v188849 T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x => ∏ c, L (x c), r, hA, w379299.v807956 hL, fun _ => w849728.v227210 fun _ => hs _, hr,
    fun x => ?_⟩
  simp only [e, ← w763400, prod_mul_distrib]

lemma v107255 (H : w333211 s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, w843220 (ρ · i)) :
    w333211 (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : w843220 fun y : ι' ⊕ Unit → F => y (.inr ()) := .v910903 _
  have Z : w333211 1 0 (fun y : ι' ⊕ Unit → F => v777704 (y (.inr ()) = 0))
      fun _ : Empty → F => (1 : w654877) :=
    v376620 (w722664 v v v fun b _ _ => b = 0) (fun _ => w849728.v777704 _) fun _ => rfl
  refine ((((Z.mul (H.comp ρ hρ)).v078602).target (fun y k => y (.inr k)) (fun k => .v910903 _)
    fun y => by simp [v908891]).mono le_rfl (by simp)).congr fun x => (w967944 (0 : Unit → F)
    fun b => f (ρ (Sum.elim x b))).symm.trans
    (sum_congr rfl fun b _ => ?_)
  rw [funext_iff, Unique.forall_iff]
  rfl

lemma v084743 {w976281 : Type} {g'' : (w976281 → F) → w654877} (H : w333211 s a f (v908891 g (v908891 g' g''))) :
    w333211 s a f (v908891 (v908891 g g') g'') :=
  H.target (fun y j => y (Equiv.sumAssoc κ κ' w976281 j)) (fun _ => w843220.v910903 _) fun y => by
    simp [v908891, mul_assoc]

lemma v189870 {r : ℕ} (H : w333211 s a f (v908891 g (w278476 (Fin r) g))) :
    w333211 s a f (w278476 (Fin (r + 1)) g) :=
  H.target (fun y p => y (if h : p.1 = 0 then .inl p.2 else .inr (p.1.pred h, p.2)))
    (fun _ => .v910903 _) fun y => by simp [v908891, w278476, Fin.prod_univ_succ]
end w333211

lemma w841702.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → w654877} {g : (κ → F) → w654877}
    {g' : (κ' → F) → w654877} (H : w841702 s a φ g) (H' : w333211 s' a' f g') :
    w333211 (s + s') (card μ + (a + a')) (fun x => f (φ x)) (v908891 g g') :=
  (w333211.v078602 (w333211.mul H (H'.comp (fun x k => x (Sum.inr k)) fun k => .v910903 _))).congr
    fun x => (w967944 (φ x) f).symm

end
end w357961.v810778.w421218
