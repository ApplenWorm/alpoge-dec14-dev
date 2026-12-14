module

public import P.M41636
public import P.M03255
import P.M54139
import P.M51933

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def v879065.v760593 (e : v879065 A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (w501155 : ∀ p, A → M p)
    (q : Q → v297605) : v879065 A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  w433045 := Sum.rec e.w433045 inferInstance
  T ω z := if ∀ p, z (.inr p) = w501155 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w579066 := e.w579066

def v879065.w151290 (e' e : v879065 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (w501155 : ∀ p, A → M p) (q : Q → v297605),
    e'.w671985 (e.v760593 M w501155 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = w501155 p ω

def v879065.w921124 (R : ℝ) (e' e : v879065 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → v297605), (∀ p, ‖q p‖ ≤ R) ∧ e'.w671985 (e.v760593 (fun _ => Unit) (fun _ _ => ()) q)

namespace v879065
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem w326589 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) (ω z) :
    (e.v760593 M w501155 q).T ω z = w344779 (∀ p, z (.inr p) = w501155 p ω) * e.T ω fun l => z (.inl l) := w184558 _

private theorem w921478 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) (z) :
    (e.v760593 M w501155 q).v764731 z = e.v764731 fun l => z (.inl l) := by
  refine congrArg (· + e.w579066) ((Fintype.sum_sum_type fun l => (e.v760593 M w501155 q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def w426217 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.v760593 M w501155 q).X l := Sum.rec y fun p => w501155 p ω

private theorem w587317 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) (ω y) :
    (e.v760593 M w501155 q).v764731 (w426217 e w501155 q ω y) = e.v764731 y := w921478 ..

private theorem w678714.v760593 {P : A → Type} [∀ ω, Fintype (P ω)] {e : v879065 A} {n c} (h : e.w678714 (P := P) n c)
    (w501155 : ∀ p, A → M p) (q : Q → v297605) :
    (e.v760593 M w501155 q).w678714 (fun ω y => w426217 e w501155 q ω (n ω y)) c := fun ω x => by
  refine (w326589 ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (w171781 _ _).symm.trans (congrArg w344779 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem w380200 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) : e.w671985 (e.v760593 M w501155 q) :=
  ((w678714.self e).v807956 ((w678714.self e).v760593 w501155 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (w587317 ..).ge).w373349 fun l => .inr ⟨.inl l, rfl⟩

private theorem w774499 {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : v879065 A) (f : v879065 B)
    (w501155 : ∀ p, A → M p) (q : Q → v297605) (w980239 : ∀ p, B → M' p) (q' : Q' → v297605) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → w501155 p ω.1 = w501155 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → w980239 p ω.2 = w980239 p ω'.2) :
    ((e.v760593 M w501155 q).mul (f.v760593 M' w980239 q')).w671985 ((e.mul f).v760593 N lb (Sum.elim q q')) := by
  refine ((((w678714.self e).v760593 w501155 q).mul ((w678714.self f).v760593 w980239 q')).v807956
    (((w678714.self e).mul (w678714.self f)).v760593 lb _) ?_ fun ω y => le_of_eq ?_).w373349 ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [w107814, w587317, w587317, w587317, w107814]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem w665724 (a : ι → v879065 A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (w501155 : ∀ i p, A → M i p) (q : ∀ i, Q i → v297605) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ w501155 i p ω.2 = w501155 i p ω'.2) :
    (w683382 fun i => (a i).v760593 (M i) (w501155 i) (q i)).w671985 ((w683382 a).v760593 N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).v760593 (M i) (w501155 i) (q i)
  have w570199 (i l j ω) (y : ∀ l, (a j).X l) :
      v602423 a' j (w426217 (a j) (w501155 j) (q j) ω y) (some ⟨i, .inl l⟩) = v602423 a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (w711972 (a := a') _ _).trans (w711972 y l).symm
    · exact (w848586 (a := a') _ hj _).trans (w848586 y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      v602423 a' i (w426217 (a i) (w501155 i) (q i) ω y) (some ⟨i, .inr p⟩) = some (w501155 i p ω) := w711972 (a := a') _ _
  refine ((w678714.w683382 fun i => (w678714.self (a i)).v760593 (w501155 i) (q i)).v807956
    ((w678714.w683382 fun i => w678714.self (a i)).v760593 lb _) ?_ fun ω y => le_of_eq ?_).w373349 ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (w570199 i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (w570199 i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (w848586 (a := a') _ (Ne.symm hj) _).trans (w848586 (a := a') _ hj'.symm _).symm
  · exact (w230208 (a := a') _).trans ((w587317 ..).trans ((w587317 ..).trans (w230208 y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem w813339 (e : v879065 A) {N : Type} [Nonempty N] (w501155 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = w501155 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = w501155 ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = w501155 ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end v879065

section
set_option linter.unusedSectionVars false
theorem v879065.w671985.w404879 {e e' : v879065 A} (h : e'.w671985 e) : e'.w151290 e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (v879065.w380200 ..),
    fun p => p.elim⟩
theorem v879065.w671985.w692302 {e e' : v879065 A} (h : e'.w671985 e) (R : ℝ) : e'.w921124 R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (v879065.w380200 ..)⟩
theorem v879065.w151290.up {e e' : v879065 A} (h : e'.w151290 e) (c : ℝ) : (e'.up c).w151290 (e.up c) :=
  let ⟨Q, _, M, _, w501155, q, h, hq⟩ := h
  ⟨Q, _, M, _, w501155, q, h.up le_rfl, hq⟩
theorem v879065.w921124.up {R : ℝ} {e e' : v879065 A} (h : e'.w921124 R e) (c : ℝ) : (e'.up c).w921124 R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem v879065.w151290.mul {e e' : v879065 A} {f f' : v879065 B} (h : e'.w151290 e) (h' : f'.w151290 f) :
    (e'.mul f').w151290 (e.mul f) := by
  obtain ⟨Q, _, M, _, w501155, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, w980239, q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (w501155 p ω.1)) fun p ω => some (w980239 p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (v879065.w774499 e f w501155 q w980239 q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (v879065.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (v879065.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem v879065.w921124.mul {R : ℝ} {e e' : v879065 A} {f f' : v879065 B} (h : e'.w921124 R e) (h' : f'.w921124 R f) :
    (e'.mul f').w921124 R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (v879065.w774499 e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem v879065.w015413 {a a' : ι → v879065 A} (h : ∀ i, (a' i).w151290 (a i)) : (w683382 a').w151290 (w683382 a) := by
  choose Q _ M _ w501155 q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (w501155 p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (w958705 h).trans
    (w665724 a w501155 q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (w501155 i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have w399353 : ω'.1 = i := not_not.1 fun w399353 => by cases e'.trans (ite_eq_right w399353)
    exact ⟨w399353, Option.some.inj (e'.trans (ite_eq_left w399353))⟩
  · obtain ⟨r', hr'⟩ := w813339 (w683382 a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := w513030 hx
      by_cases hj : j = i
      · subst hj
        rw [w977514] at hx
        exact (congrArg _ (w711972 y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (w848586 y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ)
include hG

private theorem w806411 {M Q : Type} [Fintype M] [Fintype Q] (w501155 : A → M) (q : Q → v297605) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = w501155 ω) {δ : ℝ}
    (hδ : w772680 (u.d '' S ∪ Set.range q) ≤ w772680 (u.d '' S) + δ) :
    (v796793 s t (u.v760593 (fun _ => M) (fun _ => w501155) q) k).ex F G ≤
      (v796793 s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨w644953⟩⟩
  · rw [w930260.w045268 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (w930260.w068577 ..) (Real.exp_pos _).le
  let a := v796793 s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => w501155 w644953) r
  have hc : a.w602114 S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have w573381 : ∀ v ∈ S', c v (z v) = w501155 α := fun v w573381 => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 w573381).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (w573381 v h).trans (w573381 w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, w573381⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 w573381).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (v796793 s t (u.v760593 (fun _ => M) (fun _ => w501155) q) k).w671985 (a.w426217 (.inr l₀) (c (.inr l₀)) q) := by
    refine w930260.w671985.w071958 (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((w184558 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (v879065.w326589 ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => w344779 (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((w008458 ..).trans (Eq.symm ((w930260.w587317 ..).trans ((w008458 ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (v879065.w921478 u (fun _ => w501155) q fun l => z (.inr l)).symm
  refine (h₁.w222813 F hG).trans ((w930260.w378895 F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [w661398, w661398, Set.Sum.elim_range, hS']
  have h₂ := w930260.w068577 F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem w371905 {u' : v879065 A} (h : u'.w151290 u) : (v796793 s t u' k).ex F G ≤ (v796793 s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, w501155, q, h, hq⟩ := h
  refine ((w167854 (v879065.w671985.v419109 t) h k).w222813 F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨w644953⟩⟩
  · rw [w930260.w045268 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact w930260.w068577 ..
  suffices H : ∀ D : Finset Q, (v796793 s t (u.v760593 M (D.piecewise w501155 fun p _ => w501155 p w644953) q) k).ex F G ≤
      (v796793 s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (w986831 (v879065.Loc.v419109 t) (((v879065.w678714.self u).v760593 _ q).v807956 (v879065.w678714.self u) ?_
      fun _ _ => (v879065.w587317 ..).le) k).w373349.w222813 F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise w501155 fun p _ => w501155 p w644953
    have w700477 : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := w806411 (F := F) (s := s) hG t (u.v760593 M lb q) k (w501155 p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => w501155 p w644953) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((v879065.w326589 ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.v760593 M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← w307519 w700477]
        exact w217900 (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 w700477))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((w986831 (v879065.Loc.v419109 t) (((v879065.w678714.self u).v760593 _ q).v807956
      (((v879065.w678714.self u).v760593 lb q).v760593 _ _) ?_ fun _ _ => le_of_eq ?_) k).w373349.w222813 F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise w501155 (fun p _ => w501155 p w644953) p' ω =
          (insert p D).piecewise w501155 (fun p _ => w501155 p w644953) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [v879065.w587317, v879065.w587317, v879065.w587317]

private theorem w875199 {R : ℝ} (hR : 0 ≤ R) {a a' : ι → v879065 A} (h : ∀ i, (a' i).w921124 R (a i))
    (k : B → ι × A → ℚ) : (v796793 s t (v879065.w683382 a') k).ex F G ≤
      (v796793 s t (v879065.w683382 a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((w167854 (v879065.w671985.v419109 t) ((v879065.w958705 h).trans (v879065.w665724 a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).w222813 F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [w930260.w045268 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (w930260.w068577 ..) (Real.exp_pos _).le
  refine w806411 hG t (v879065.w683382 a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt v879065.w503394 hx)
  · refine (w268418 (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem w437336 {s G : ℝ} (hG : 0 < G) {b b' : κ → v879065 A} {a a' : ι → v879065 A} (hb : ∀ k, (b' k).w151290 (b k))
    (ha : ∀ i, (a' i).w151290 (a i)) (m : Matrix κ ι ℚ) : (w482381 s b' a' m).ex F G ≤ (w482381 s b a m).ex F G := by
  rw [w482381, w482381, w930260.w079485, w930260.w079485]
  refine mul_le_mul_of_nonneg_left ((w371905 hG _ _ _ (v879065.w015413 ha)).trans ?_) (Real.exp_pos _).le
  rw [w821707, w821707 F G s (v879065.w683382 b)]
  exact w371905 hG _ _ _ (v879065.w015413 hb)

theorem w810831 {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → v879065 A} {a a' : ι → v879065 A}
    (hb : ∀ k, (b' k).w921124 R (b k)) (ha : ∀ i, (a' i).w921124 R (a i)) (m : Matrix κ ι ℚ) :
    (w482381 s b' a' m).ex F G ≤ (w482381 s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [w482381, w482381, w930260.w079485, w930260.w079485, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (w930260.ex ..)]
  refine mul_le_mul_of_nonneg_left ((w875199 hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [w821707, w821707 F G s (v879065.w683382 b)]
  exact w875199 hG _ hR hb _

variable {I : Finset w656522} {j : ℕ} {x : w142571 w656522} {E E' : Finset ℝ}

private def w887809 (x : w142571 w656522) (E : Finset ℝ) (ω : w731238 I j) : ∀ l, (w936871 I j x E).X l :=
  Option.rec ω fun e => ω.w501155 (x e)

private theorem w241618 (x : w142571 w656522) (E : Finset ℝ) :
    (w936871 I j x E).w678714 (fun ω (_ : Unit) => w887809 x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (w184558 1).trans (congrArg (w344779 · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem w135458 (z) : (w936871 I j x E).v764731 z = -w514920 x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem w617222 (h : E ⊆ E') : (w936871 I j x E).w671985 (w936871 I j x E') := by
  refine ((w241618 x E).v807956 (w241618 x E') ?_ fun _ _ => ((w135458 _).trans (w135458 _).symm).le).w373349 ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem w839488 (hx : x.v818032) (hE : w947874 x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem w479292 (hx : x.v818032) (hE : w947874 x E) (w745764 : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * v489123 j ≤ R) :
    ∃ e, (w936871 I j x E').w921124 R e ∧ e.w151290 (w936871 I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let w501155 (t : Q) (ω : w731238 I j) : w199009 I j := ω.w501155 (x t.1)
  let q (t : E') : v297605 := !₂[t * v489123 j, 0]
  refine ⟨(w936871 I j x E).v760593 (fun _ => w199009 I j) w501155 fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, w501155, _, v879065.w671985.v419109 _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * v489123 j := mul_nonneg (w745764 t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((w241618 x E').v807956 (((w241618 x E).v760593 _ _).v760593 _ q) ?_ fun _ _ => le_of_eq ?_).w373349 ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.w501155 (x t) = ω'.w501155 (x t)
        rw [w839488 hx hE (w745764 t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [v879065.w587317, v879065.w587317, w135458, w135458]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, w159613⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := w745764 t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => w159613 u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (w731238.w501155 (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * v489123 j, 0] : v297605) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := w154526.1 (left_ne_zero_of_mul ((w184558 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (w731238.w501155 (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.w501155 hxe.symm)

end w357961.v174784
