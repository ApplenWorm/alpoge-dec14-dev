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

private lemma w477789 {U : Type} [Fintype U] (st : U → w599270) (k : Bool → ℕ) :
    (v777704 (w869110 st = k) : w654877) = v777704 (∀ c, #{v | st v = some c} = k c) :=
  w279204 funext_iff

private lemma w507422 {K Q : Type} [CommRing K] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)] (q : Q)
    (F : ∀ q, Y q → K) : ∑ y : (Σ q, Y q), v777704 (y.1 = q) * F y.1 y.2 = ∑ y, F q y := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq; simp [w689352 hq]
  · simp

private lemma w406323 (P : Prop) (w : w654877) : w225675 D (v777704 P * w) = v777704 P * w225675 D w := by
  by_cases hP : P <;> simp [w147641, w689352, hP]

private lemma v666667 (h : v860484 D i p u m f f' n) (x : X) : w644181 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine w644181.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G => ?_⟩ hU
  have hT : w014297 (fun t : Y × (U → w599270) => w869110 t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    have e := w853694 L g fun h => v777704 (h = k)
    beta_reduce at e
    rw [← h5 k, ← e]
    simp only [w477789]
  rw [w853694, hT.v668546]
private lemma w718167 {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, w644181 D i p U m (f x) (f' x) (n x)) :
    v860484 D i p u m f f' n := by
  intro x
  obtain ⟨Y, _, L, I, g, h1, h2, h3, h4, h5⟩ := h x
  refine ⟨Y, U, inferInstance, inferInstance, L, I, g, hU, h1, h2, h3, h4, fun k => ?_⟩
  simpa only [w477789] using h5 fun h => v777704 (h = k)

lemma mono (h : v860484 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : v860484 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hg, he, hk⟩
lemma congr (h : v860484 D i p u m f f' n) {g : X → w654877} {g' : X → A' → w654877} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, v777704 (n' x a = k) * g' x a = ∑ a, v777704 (n x a = k) * f' x a) : v860484 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, (e x).trans he, fun k => (hk k).trans (e' x k).symm⟩
lemma v122109 {I : X → Prop} {g : X → w599270 → w654877} (h : ∀ x, w279396 D i p (I x) (g x)) :
    v860484 D i p 1 0 (fun x => v777704 (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine w718167 (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => by simpa using w988864.v456241 (lo := 0) (hi := i) 1, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit w599270) _ _ fun st => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]
  congr 2
  funext c
  simp only [w869110, Finset.univ_unique, PUnit.default_eq_unit, Finset.filter_singleton]
  split_ifs <;> rfl
lemma const (he : ∀ x, w988864 0 i (f x)) (hn : ∀ x, w225675 D (f x) ≤ 2 ^ m) :
    v860484 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine w718167 (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, fun _ v => v.elim,
    fun _ v => v.elim, fun _ => he x, by simpa using hn x, fun _ v => v.elim, by simp, fun G => ?_⟩
  have e : ∀ st : Empty → w599270, w869110 st = fun _ => 0 := fun st => funext fun c => by simp [w869110]
  simp [e, mul_comm]
lemma v227210 {f : J → X → w654877} {f' : J → X → A → w654877} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, v860484 D i p u m (f j) (f' j) (n j)) :
    v860484 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) => ∑ j, n j x (a j) c) = fun x a => ∑ j, n j x (a j) := by
    funext x a c; simp [Finset.sum_apply]
  rw [e]
  exact w718167 (U := J × Fin u) (by simp) fun x => w644181.v227210 fun j => v666667 (h j) x
lemma v586620 (h : v860484 D i p u m f f' n) (M : X' → B → w654877) (r : X' → B → X) (he : ∀ x b, w988864 0 i (M x b))
    (hn : ∀ x, ∑ b, w225675 D (M x b) ≤ 2 ^ m') : v860484 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  w718167 (U := Fin u) (by simp) fun x => w644181.v586620 (fun b => v666667 h (r x b)) (M x) (he x) (hn x)
theorem rw {w196953 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → w654877}
    {f' : Z × T × T → A → w654877} {n} (H : v860484 w196953.D i p u m f f' n) (hF : w196953.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + w196953.s ≤ h') (hp : p.w077896 h' u σ) :
    w379601 w196953 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, v777704 (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  have hN := fun q => v666667 H q
  unfold w644181 at hN
  choose Y iY L I g hL hn hg he hG using hN
  refine (w379601.v891008 (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y => v777704 (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => ?_) (fun z a b => ?_)
    (fun _ _ _ y v => hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [w147641 hy] using hL y.1 y.2
    · simpa [w689352 hy] using (w988864.v665726 : w988864 0 i 0)
  · simp only [w406323]
    exact (w507422 (z, a, b) fun q y => w225675 w196953.D (L q y)).trans_le (hn _)
  · simp only [mul_assoc]
    exact (he _).trans (w507422 (z, a, b) fun q y => L q y * ∏ v, v777704 (I q y v)).symm
  · have h1 := hG (z, a, b) fun k => v777704 (∀ c, k c ≤ σ)
    have h2 := w507422 (z, a, b) fun q y => L q y * ∑ st : Fin u → w599270, v777704 (w528058 σ st) * ∏ v, g q y v (st v)
    simp only [mul_assoc]
    exact h1.symm.trans h2.symm
end v860484

end
end w357961.v810778
