module

public import P.M42219
import P.M18493

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section

def v860484 (D i : ℕ) (p : w049791) (u m : ℕ) {X A : Type} [Fintype A] (f : X → w654877) (f' : X → A → w654877)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → w654877) (I : Y → U → Prop) (g : Y → U → w599270 → w654877),
    card U ≤ u ∧ (∀ y, w988864 0 i (L y)) ∧ ∑ y, w225675 D (L y) ≤ 2 ^ m ∧ (∀ y v, w279396 D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, v777704 (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → w599270, v777704 (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, v777704 (n x a = k) * f' x a

namespace v860484
variable {D i u u' m m' : ℕ} {p : w049791} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → w654877} {f' : X → A → w654877} {n : X → A → Bool → ℕ}

private lemma v666667 (h : v860484 D i p u m f f' n) (x : X) : w644181 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine w644181.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have w134979 : w014297 (fun t : Y × (U → w599270) => w869110 t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← w853694 L g fun c => v777704 (c = k)]
    simp only [funext_iff, w869110]
  rw [w853694, w134979.v668546 G]
private lemma w718167 {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, w644181 D i p U m (f x) (f' x) (n x)) :
    v860484 D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => v777704 (c = k)]
  simp only [funext_iff, w869110]

lemma mono (h : v860484 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : v860484 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, w433116⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), w433116⟩
lemma congr (h : v860484 D i p u m f f' n) {g : X → w654877} {g' : X → A' → w654877} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, v777704 (n' x a = k) * g' x a = ∑ a, v777704 (n x a = k) * f' x a) : v860484 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma v122109 {I : X → Prop} {g : X → w599270 → w654877} (h : ∀ x, w279396 D i p (I x) (g x)) :
    v860484 D i p 1 0 (fun x => v777704 (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine w718167 (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => w849728.v122109.f670928, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit w599270) _ _ fun st => ?_
  have count : w869110 st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [w869110, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, w988864 0 i (f x)) (hn : ∀ x, w225675 D (f x) ≤ 2 ^ m) :
    v860484 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine w718167 (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → w599270) : w869110 st = fun _ => 0 := funext fun c => by simp [w869110]
  simp [none, mul_comm]
lemma v227210 {f : J → X → w654877} {f' : J → X → A → w654877} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, v860484 D i p u m (f j) (f' j) (n j)) :
    v860484 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine w718167 (U := J × Fin u) (by simp) fun x => ?_
  convert w644181.v227210 fun j => (h j).v666667 x using 2
  funext c
  rw [Finset.sum_apply]
lemma v586620 (h : v860484 D i p u m f f' n) (M : X' → B → w654877) (r : X' → B → X) (he : ∀ x b, w988864 0 i (M x b))
    (hn : ∀ x, ∑ b, w225675 D (M x b) ≤ 2 ^ m') : v860484 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  w718167 (U := Fin u) (by simp) fun x => w644181.v586620 (fun b => h.v666667 (r x b)) (M x) (he x) (hn x)
theorem rw {w196953 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → w654877}
    {f' : Z × T × T → A → w654877} {n} (H : v860484 w196953.D i p u m f f' n) (hF : w196953.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + w196953.s ≤ h') (hp : p.w077896 h' u σ) :
    w379601 w196953 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, v777704 (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.v666667
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (w379601.v891008 (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => v777704 (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (w849728.v777704 _).f670928.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [w689352 e, zero_mul, w986523]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [w689352 e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [w689352 e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => v777704 (∀ c, k c ≤ σ)]
    simp only [w841908, one_mul, w528058, w869110]
end v860484

end
end w357961.v810778
