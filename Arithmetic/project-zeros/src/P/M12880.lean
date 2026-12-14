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
def v879065.v760593 (e : v879065 A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (w501155 : ∀ p, A → M p)
    (q : Q → v297605) : v879065 A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  w433045 := Sum.rec e.w433045 inferInstance
  T ω z := if ∀ p, z (.inr p) = w501155 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w579066 := e.w579066

def v879065.w151290 (e' e : v879065 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (w501155 : ∀ p, A → M p)
      (q : Q → v297605),
    e'.w671985 (e.v760593 M w501155 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ
        (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = w501155 p ω

def v879065.w921124 (R : ℝ) (e' e : v879065 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → v297605), (∀ p, ‖q p‖ ≤ R) ∧ e'.w671985 (e.v760593 (fun _ => Unit)
      (fun _ _ => ()) q)

namespace v879065
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem w326589 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) (ω z) :
    (e.v760593 M w501155 q).T ω z = w344779 (∀ p, z (.inr p) = w501155 p ω) * e.T ω fun l => z (.inl l) :=
  w184558 _

private theorem w921478 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) (z) :
    (e.v760593 M w501155 q).v764731 z = e.v764731 fun l => z (.inl l) := by
  show ∑ l : e.L ⊕ Q, _ + _ = _
  rw [Fintype.sum_sum_type]
  simp [v764731, v879065.v760593]

private def w426217 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.v760593 M w501155 q).X l := Sum.rec y fun p => w501155 p ω

private theorem w587317 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) (ω y) :
    (e.v760593 M w501155 q).v764731 (w426217 e w501155 q ω y) = e.v764731 y :=
  w921478 e w501155 q _

private theorem w678714.v760593 {P : A → Type} [∀ ω, Fintype (P ω)] {e : v879065 A} {n c} (h : e.w678714
    (P := P) n c)
    (w501155 : ∀ p, A → M p) (q : Q → v297605) :
    (e.v760593 M w501155 q).w678714 (fun ω y => w426217 e w501155 q ω (n ω y)) c := by
  intro ω z
  refine (w326589 e w501155 q ω z).trans ((congrArg _ (h ω _)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← w171781]
  congr 1
  refine congrArg w344779 (propext ⟨fun ⟨h₁, h₂⟩ => funext fun l => ?_, ?_⟩)
  · rcases l with l | p'
    exacts [congrFun h₂ l, h₁ p']
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem w380200 (e : v879065 A) (w501155 : ∀ p, A → M p) (q : Q → v297605) : e.w671985 (e.v760593 M w501155 q) :=
  ((w678714.self e).v807956 ((w678714.self e).v760593 w501155 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun ω y => (w587317 e w501155 q ω y).ge).w373349 fun l => .inr ⟨.inl l, rfl⟩

private theorem w774499 {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)]
    (e : v879065 A) (f : v879065 B)
    (w501155 : ∀ p, A → M p) (q : Q → v297605) (w980239 : ∀ p, B → M' p) (q' : Q' → v297605) {N : Q ⊕ Q' → Type}
        {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → w501155 p ω.1 = w501155 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → w980239 p ω.2 = w980239 p ω'.2) :
    ((e.v760593 M w501155 q).mul (f.v760593 M' w980239 q')).w671985 ((e.mul f).v760593 N lb (Sum.elim q q')) := by
  refine ((((w678714.self e).v760593 w501155 q).mul ((w678714.self f).v760593 w980239 q')).v807956
    (((w678714.self e).mul (w678714.self f)).v760593 lb _) ?_ fun ω y => le_of_eq ?_).w373349 ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' hd
    exacts [hd (.inl (.inl l)) rfl, h p ω ω' (hd (.inr (.inl p)) rfl), hd (.inl (.inr l)) rfl,
      h' p ω ω' (hd (.inr (.inr p)) rfl)]
  · simp only [w107814, w587317]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem w665724 (a : ι → v879065 A) {Q : ι → Type} [∀ i, Fintype (Q i)]
    {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (w501155 : ∀ i p, A → M i p) (q : ∀ i, Q i → v297605) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ w501155 i p ω.2 = w501155 i p ω'.2) :
    (w683382 fun i => (a i).v760593 (M i) (w501155 i) (q i)).w671985 ((w683382 a).v760593 N lb fun p => q p.1 p.2) := by
  refine ((w678714.w683382 fun i => (w678714.self (a i)).v760593 (w501155 i) (q i)).v807956
    ((w678714.w683382 fun i => w678714.self (a i)).v760593 lb _) ?_ fun ω y => le_of_eq ?_).w373349 ?_
  · let T i := (a i).v760593 (M i) (w501155 i) (q i)
    rintro (_ | ⟨j, l | p⟩) ⟨i, ω⟩ y ⟨i', ω'⟩ y' hd
    · exact hd (.inl none) rfl
    · have key i y ω : v602423 T i (w426217 (a i) (w501155 i) (q i) ω y) (some ⟨j, .inl l⟩) = v602423 a i y (some
        ⟨j, l⟩) := by
        by_cases hj : j = i
        · subst hj
          exact (w711972 (a := T) _ (.inl l : (T j).L)).trans (w711972 _ l).symm
        · exact (w848586 (a := T) _ hj (.inl l : (T j).L)).trans (w848586 _ hj l).symm
      exact (key i y ω).trans ((hd (.inl (some ⟨j, l⟩)) rfl).trans (key i' y' ω').symm)
    · have he := hd (.inr ⟨j, p⟩) rfl
      by_cases hj : j = i
      · subst hj
        obtain ⟨rfl, h₂⟩ := h j p (j, ω) (i', ω') he rfl
        exact (w711972 (a := T) _ (.inr p : (T _).L)).trans ((congrArg some h₂).trans
          (w711972 (a := T) (w426217 (a _) (w501155 _) (q _) _ y') (.inr p : (T _).L)).symm)
      · by_cases hj' : j = i'
        · exact absurd (h j p (i', ω') (i, ω) he.symm hj'.symm).1 (Ne.symm hj)
        · exact (w848586 (a := T) _ hj (.inr p : (T j).L)).trans (w848586 (a := T) _ hj' (.inr p :
            (T j).L)).symm
  · simp only [w230208, w587317]
  · rintro (_ | ⟨j, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨j, l⟩), rfl⟩, .inr ⟨.inr ⟨j, p⟩, rfl⟩]

private theorem w813339 (e : v879065 A) {N : Type} [Nonempty N] (w501155 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = w501155 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = w501155 ω := by
  choose! r hr using h
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end v879065

section
theorem v879065.w671985.w404879 {e e' : v879065 A} (h : e'.w671985 e) : e'.w151290 e :=
  ⟨Empty, _, fun _ => Unit, _, fun _ _ => (), Empty.elim, h.trans (v879065.w380200 e _ _), nofun⟩
theorem v879065.w671985.w692302 {e e' : v879065 A} (h : e'.w671985 e) (R : ℝ) : e'.w921124 R e :=
  ⟨Empty, _, Empty.elim, nofun, h.trans (v879065.w380200 e _ _)⟩
theorem v879065.w151290.up {e e' : v879065 A} (h : e'.w151290 e) (c : ℝ) : (e'.up c).w151290 (e.up c) :=
  let ⟨Q, _, M, _, w501155, q, hi, hp⟩ := h
  ⟨Q, _, M, _, w501155, q, hi.up le_rfl, hp⟩
theorem v879065.w921124.up {R : ℝ} {e e' : v879065 A} (h : e'.w921124 R e) (c : ℝ) : (e'.up c).w921124 R
    (e.up c) :=
  let ⟨Q, _, q, hq, hi⟩ := h
  ⟨Q, _, q, hq, hi.up le_rfl⟩
theorem v879065.w151290.mul {e e' : v879065 A} {f f' : v879065 B} (h : e'.w151290 e) (h' : f'.w151290 f) :
    (e'.mul f').w151290 (e.mul f) := by
  obtain ⟨Q, _, M, _, w501155, q, hi, hp⟩ := h
  obtain ⟨Q', _, M', _, w980239, q', hi', hp'⟩ := h'
  let lb : ∀ p : Q ⊕ Q', A × B → Sum.elim (fun p => Option (M p)) (fun p => Option (M' p)) p :=
    fun p => match p with
    | .inl p => fun ω => some (w501155 p ω.1)
    | .inr p => fun ω => some (w980239 p ω.2)
  refine ⟨Q ⊕ Q', _, _, fun p => by cases p <;> exact inferInstanceAs (Fintype (Option _)), lb,
    Sum.elim q q',
    (hi.mul hi').trans (v879065.w774499 e f w501155 q w980239 q' lb (fun _ _ _ h => Option.some.inj h)
      fun _ _ _ h => Option.some.inj h), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hq, hr⟩ := hp p
    refine ⟨Sum.inl '' S, fun l => match l with
        | .inl l => fun x => some (r l x)
        | .inr _ => fun _ => none,
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.1 _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hq, hr⟩ := hp' p
    refine ⟨Sum.inr '' S, fun l => match l with
        | .inl _ => fun _ => none
        | .inr l => fun x => some (r l x),
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.2 _ (right_ne_zero_of_mul hx) l hl)
theorem v879065.w921124.mul {R : ℝ} {e e' : v879065 A} {f f' : v879065 B} (h : e'.w921124 R e)
    (h' : f'.w921124 R f) :
    (e'.mul f').w921124 R (e.mul f) := by
  obtain ⟨Q, _, q, hq, hi⟩ := h
  obtain ⟨Q', _, q', hq', hi'⟩ := h'
  exact ⟨Q ⊕ Q', _, Sum.elim q q', Sum.rec hq hq', (hi.mul hi').trans
    (v879065.w774499 e f _ q _ q' (N := fun _ => Unit) (fun _ _ => ())
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem v879065.w015413 {a a' : ι → v879065 A} (h : ∀ i, (a' i).w151290 (a i)) : (w683382 a').w151290
    (w683382 a) := by
  choose Q w268104 M w524152 w501155 q hi hp using h
  let lb : ∀ p : Σ i, Q i, ι × A → Option (M p.1 p.2) :=
    fun p ω => if ω.1 = p.1 then some (w501155 p.1 p.2 ω.2) else none
  refine ⟨Σ i, Q i, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2,
    (v879065.w958705 hi).trans (v879065.w665724 a w501155 q lb fun i p ω ω' he hω => ?_), ?_⟩
  · by_cases h' : ω'.1 = i <;> simp_all [lb]
  rintro ⟨i, p⟩
  obtain ⟨S, r, hq, hr⟩ := hp i p
  obtain ⟨r', hr'⟩ := v879065.w813339 (w683382 a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S) <| by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨fun o => o.map (r l), ?_⟩
    rintro ⟨j, ω⟩ x hx
    obtain ⟨y, rfl⟩ := v879065.w513030 hx
    by_cases hj : j = i
    · subst hj
      simp only [lb, ite_true, v879065.w711972]
      exact congrArg some (hr ω y (by rwa [v879065.w977514] at hx) l hl)
    · simp [lb, hj, v879065.w848586 _ (Ne.symm hj)]
  exact ⟨_, r', by convert hq using 2; exact Set.image_image _ _ _, hr'⟩
end

private theorem w543031 [IsEmpty A] (s G : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) :
    (v796793 s t u k).ex F G = 0 :=
  w930260.w045268 F G (funext fun _ => by simp [v796793])

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ)
include hG

private theorem w806411 {M Q : Type} [Fintype M] [Fintype Q] (w501155 : A → M) (q : Q → v297605)
    {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l
        (x l) = w501155 ω) {δ : ℝ}
    (hδ : w772680 (u.d '' S ∪ Set.range q) ≤ w772680 (u.d '' S) + δ) :
    (v796793 s t (u.v760593 (fun _ => M) (fun _ => w501155) q) k).ex F G ≤
      (v796793 s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨w644953⟩⟩
  · rw [w543031]
    exact mul_nonneg (w930260.w068577 F G _) (Real.exp_pos _).le
  set a := v796793 s t u k
  let S' : Finset a.V := Finset.univ.filter fun v => ∃ l ∈ S, v = .inr l
  let c : ∀ v, a.X v → M := fun v => match v with
    | .inl _ => fun _ => w501155 w644953
    | .inr l => r l
  have hc : a.w602114 S' c := fun x hx => by
    obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have key v (w573381 : v ∈ S') : c v (x v) = w501155 α := by
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 w573381).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v w573381 w hw => (key v w573381).trans (key w hw).symm
  have w102701 : (v796793 s t (u.v760593 (fun _ => M) (fun _ => w501155) q) k).w671985 (a.w426217 (.inr l₀) (c
      (.inr l₀)) q) := by
    refine w930260.w671985.w071958 (fun v => match v with
        | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p))
      (by rintro ((l | l) | p) <;> rfl) (fun _ _ => 1)
      (fun v => match v with
        | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
      fun z _ => le_of_eq ?_
    · simp only [w930260.w426217, a, v796793, v879065.v760593, id, Finset.prod_const_one, one_mul, w184558,
        Finset.mul_sum]
      have key (P P' : Prop) (b Y : ℚ) (h : Y ≠ 0 → (P ↔ P')) :
          b * (w344779 P * Y) = w344779 P' * (b * Y) := by
        by_cases hY : Y = 0
        · simp [hY]
        · rw [propext (h hY)]; ring
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => key _ _ _ _ fun hu =>
          ?_
      have := hr α _ hu l₀ h₀
      exact ⟨fun h p => (h p).trans this.symm, fun h p => (h p).trans this⟩
    · refine ((w008458 s t _ k z).trans (congrArg _ (v879065.w921478 u _ q _))).trans ?_
      refine Eq.trans ?_ (w930260.w587317 a (.inr l₀) (c (.inr l₀)) q _).symm
      exact Eq.symm (w008458 s t u k _)
  have hrange : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext
    constructor
    · rintro ⟨⟨v, w573381⟩, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 w573381).2
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨.inr l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩⟩, rfl⟩
  refine (w930260.w671985.w222813 F w102701 hG).trans ((w930260.w378895 F a S' c hc
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  gcongr
  · exact w930260.w068577 F G a
  rw [w661398, w661398, Set.Sum.elim_range, hrange]
  linarith

private theorem w371905 {u' : v879065 A} (h : u'.w151290 u) : (v796793 s t u' k).ex F G ≤
    (v796793 s t u k).ex F G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨w644953⟩⟩
  · rw [w543031]
    exact w930260.w068577 F G _
  obtain ⟨Q, _, M, _, w501155, q, hi, hp⟩ := h
  refine (w930260.w671985.w222813 F (w167854 (v879065.w671985.v419109 t) hi k) hG).trans ?_
  let w627752 : Finset Q → ∀ p, A → M p := fun D => D.piecewise w501155 fun p _ => w501155 p w644953
  suffices ∀ D, (v796793 s t (u.v760593 M (w627752 D) q) k).ex F G ≤ (v796793 s t u k).ex F G by
    simpa [w627752] using this Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine w930260.w671985.w222813 F (w930260.v155653.w373349 (w986831 (v879065.Loc.v419109 t) ?_ k)) hG
    refine ((v879065.w678714.self u).v760593 _ q).v807956 (v879065.w678714.self u) (fun l ω y ω' y' hd => ?_)
      fun ω y => (v879065.w587317 u _ q ω y).le
    rcases l with l | p
    · exact hd l rfl
    · show w627752 ∅ p ω = w627752 ∅ p ω'
      simp [w627752]
  | @insert p D w105227 ih =>
    obtain ⟨S, r, hq, hr⟩ := hp p
    obtain ⟨l₀, h₀⟩ := (convexHull_nonempty_iff.1 ⟨_, hq⟩).of_image
    have : Nonempty (M p) := ⟨w501155 p w644953⟩
    obtain ⟨r', hr'⟩ := v879065.w813339 (u.v760593 M (w627752 D) q) (w501155 p) (Sum.inl '' S) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨r l, fun ω x hx => hr ω (fun l => x (.inl l))
        (fun h0 => hx ((v879065.w326589 u _ q ω x).trans (by rw [h0, mul_zero]))) l hl⟩
    have hK : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have hδ : w772680 (u.d '' S ∪ Set.range fun _ : Unit => q p) ≤ w772680 (u.d '' S) + 0 := by
      rw [add_zero, ← w307519 hK]
      exact w217900 (Set.union_subset (subset_convexHull ℝ _) (Set.range_subset_iff.2 fun _ => hq))
        (isBounded_convexHull.2 hK)
    have step := w806411 (F := F) (s := s) hG t (u.v760593 M (w627752 D) q) k (w501155 p)
        (fun _ : Unit => q p) (S := Sum.inl '' S)
      ⟨l₀, h₀, rfl⟩ r' hr' (δ := 0) (by convert hδ using 4 <;> exact Set.image_image _ _ _)
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one] at step
    refine (w930260.w671985.w222813 F (w930260.v155653.w373349 (w986831 (v879065.Loc.v419109 t) ?_ k)) hG).trans (step.trans ih)
    refine ((v879065.w678714.self u).v760593 _ q).v807956 (((v879065.w678714.self u).v760593 _ q).v760593 _ _)
      (fun l ω y ω' y' hd => ?_) fun ω y => le_of_eq (by simp only [v879065.w587317])
    rcases l with l | p'
    · exact hd (.inl (.inl l)) rfl
    · show w627752 (insert p D) p' ω = w627752 (insert p D) p' ω'
      by_cases hp' : p' = p
      · subst hp'
        have h₁ : w501155 p' ω = w501155 p' ω' := hd (.inr ()) rfl
        simpa [w627752] using h₁
      · have h₁ : w627752 D p' ω = w627752 D p' ω' := hd (.inl (.inr p')) rfl
        simpa [w627752, Finset.piecewise, hp'] using h₁

private theorem w875199 {R : ℝ} (hR : 0 ≤ R) {a a' : ι → v879065 A} (h : ∀ i, (a' i).w921124 R
    (a i))
    (k : B → ι × A → ℚ) : (v796793 s t (v879065.w683382 a') k).ex F G ≤
      (v796793 s t (v879065.w683382 a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [w543031]
    exact mul_nonneg (w930260.w068577 F G _) (Real.exp_pos _).le
  choose Q w268104 q hq hi using h
  have w102701 : (v879065.w683382 a').w671985
      ((v879065.w683382 a).v760593 (fun _ : (Σ i, Q i) => ι) (fun _ => Prod.fst) fun p => q p.1 p.2) :=
    (v879065.w958705 hi).trans (v879065.w665724 a (M := fun _ _ => Unit) (fun _ _ _ => ()) q
        (fun _ => Prod.fst)
      fun _ _ _ _ he hω => ⟨he.symm.trans hω, rfl⟩)
  refine (w930260.w671985.w222813 F (w167854 (v879065.w671985.v419109 t) w102701 k) hG).trans ?_
  let r : ∀ o, (v879065.w683382 a).X o → ι := fun o => match o with
    | none => id
    | some _ => fun _ => i₀
  refine w806411 hG t (v879065.w683382 a) k Prod.fst _ (Set.mem_singleton none) r
    (fun ω x hx o ho => by
      rw [Set.mem_singleton_iff.1 ho]; exact not_not.1 fun w713276 => hx (v879065.w503394 w713276)) ?_
  have key : w772680 ({0} ∪ Set.range fun p : (Σ i, Q i) => q p.1 p.2) ≤ w772680 ({0} : Set v297605) + 7 * R := by
    rw [w809100, zero_add]
    refine (w268418 (K' := {(0 : v297605)}) Bornology.isBounded_singleton hR
      fun p hp => ⟨0, rfl, ?_⟩).trans ?_
    · rcases hp with rfl | ⟨⟨i, p⟩, rfl⟩ <;> simp [hR, hq]
    · rw [w809100, zero_add]
      nlinarith [Real.pi_le_four]
  convert key using 3 <;> exact Set.image_singleton
end link

theorem w437336 {s G : ℝ} (hG : 0 < G) {b b' : κ → v879065 A} {a a' : ι → v879065 A} (hb : ∀ k,
    (b' k).w151290 (b k))
    (ha : ∀ i, (a' i).w151290 (a i)) (m : Matrix κ ι ℚ) : (w482381 s b' a' m).ex F G ≤
        (w482381 s b a m).ex F G := by
  unfold w482381
  rw [w930260.w079485, w930260.w079485]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (w371905 hG _ _ _ (v879065.w015413 ha)).trans ?_
  rw [w821707 F G s, w821707 F G s (v879065.w683382 b)]
  exact w371905 hG _ _ _ (v879065.w015413 hb)

theorem w810831 {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → v879065 A} {a a' : ι → v879065 A}
    (hb : ∀ k, (b' k).w921124 R (b k)) (ha : ∀ i, (a' i).w921124 R (a i)) (m : Matrix κ ι ℚ) :
    (w482381 s b' a' m).ex F G ≤ (w482381 s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  unfold w482381
  rw [w930260.w079485, w930260.w079485, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add, add_div, Real.exp_add]
  refine (w875199 hG _ hR ha _).trans ?_
  rw [w821707 F G s, w821707 F G s (v879065.w683382 b), mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (w875199 hG _ hR hb _) (Real.exp_pos _).le

variable {I : Finset w656522} {j : ℕ} {x : w142571 w656522} {E E' : Finset ℝ}

private def w887809 (x : w142571 w656522) (E : Finset ℝ) (ω : w731238 I j) : ∀ l, (w936871 I j x E).X l :=
  Option.rec ω fun e => ω.w501155 (x e)

private theorem w241618 (x : w142571 w656522) (E : Finset ℝ) :
    (w936871 I j x E).w678714 (fun ω (_ : Unit) => w887809 x E ω) fun _ _ => 1 := by
  intro ω z
  rw [Fintype.sum_unique, mul_one]
  refine (w184558 1).trans ((mul_one _).trans (congrArg w344779 (propext ⟨fun
      ⟨h₁, h₂⟩ => funext fun o => ?_, ?_⟩)))
  · rcases o with _ | e
    exacts [h₁, h₂ e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem w135458 (z) : (w936871 I j x E).v764731 z = -w514920 x I j := by
  simp [v879065.v764731, w936871]

theorem w617222 (h : E ⊆ E') : (w936871 I j x E).w671985 (w936871 I j x E') := by
  refine ((w241618 x E).v807956 (w241618 x E') ?_ fun _ _ => (w135458 _).trans_le
      (w135458 _).ge).w373349 ?_
  · rintro (_ | e) ω _ ω' _ hd
    exacts [hd none rfl, hd (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem w839488 (hx : x.v818032) (hE : w947874 x E) {t : ℝ} (ht : 0 < t)
    (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hI⟩ := hx
  obtain ⟨T, hT⟩ := hI.high
  rcases le_total t T with h₁ | h₁
  · exact (hE.2 t T ht h₁ fun e he => .inl (h e he)).trans hT
  · exact top_le_iff.1 (hT ▸ hI.mono h₁)

theorem w479292 (hx : x.v818032) (hE : w947874 x E) (w745764 : ∀ e ∈ E', 0 < e) {R : ℝ}
    (hR : ∀ e ∈ E', e * v489123 j ≤ R) :
    ∃ e, (w936871 I j x E').w921124 R e ∧ e.w151290 (w936871 I j x E) := by
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let _ : Fintype Q := Fintype.ofFinite Q
  let pl : ℝ → v297605 := fun t => !₂[t * v489123 j, 0]
  have hw : 0 ≤ v489123 j := Real.sqrt_nonneg _
  refine ⟨(w936871 I j x E).v760593 (fun _ : Q => w199009 I j) (fun t ω => ω.w501155 (x t.1)) fun t => pl t.1,
    ⟨E', inferInstance, fun t => pl t, fun t => ?_, ?_⟩, Q, inferInstance, _, inferInstance, _, _,
        v879065.w671985.v419109 _, ?_⟩
  · have ht := (w745764 t t.2).le
    simpa [pl, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg hw] using hR t t.2
  · refine (((w241618 x E').v807956 (((w241618 x E).v760593 _ _).v760593 _ _) ?_
      fun ω _ => le_of_eq (by simp only [v879065.w587317, w135458])).w373349 ?_)
    · rintro (_ | ⟨t, ht⟩) ω _ ω' _ hd
      · exact hd (.inl (.inl none)) rfl
      · by_cases hb : ∃ e ∈ E, t ≤ e
        · exact hd (.inl (.inr ⟨⟨t, ht⟩, hb⟩)) rfl
        · push Not at hb
          show ω.w501155 (x t) = ω'.w501155 (x t)
          rw [w839488 hx hE (w745764 t ht) hb]
          funext i
          simp [w731238.w501155, v500975]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  · rintro ⟨⟨t, ht⟩, hb⟩
    have w713276 : (E.filter fun e => t ≤ e).Nonempty :=
      let ⟨e, he, hte⟩ := hb
      ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
    obtain ⟨he₀, w400167⟩ := Finset.mem_filter.1 (Finset.min'_mem _ w713276)
    set e₀ := (E.filter fun e => t ≤ e).min' w713276
    have w846707 : 0 < t := w745764 t ht
    have hxe : x t = x e₀ := hE.2 t e₀ w846707 w400167 fun e he =>
      (lt_or_ge e t).imp_right fun hte => Finset.min'_le _ e (Finset.mem_filter.2 ⟨he, hte⟩)
    refine ⟨{none, some ⟨e₀, he₀⟩}, fun o => match o with
      | none => fun ω => ω.w501155 (x t)
      | some _ => id, ?_, ?_⟩
    · have hs := subset_convexHull ℝ ((w936871 I j x E).d '' {none, some ⟨e₀, he₀⟩})
      convert (convex_convexHull ℝ _).smul_mem_of_zero_mem (hs ⟨none, Or.inl rfl, rfl⟩)
        (hs ⟨some ⟨e₀, he₀⟩, Or.inr rfl, rfl⟩)
        ⟨div_nonneg w846707.le (w846707.trans_le w400167).le, div_le_one_of_le₀ w400167
            (w846707.trans_le w400167).le⟩ using 1
      ext i
      fin_cases i <;> simp [pl, w936871]
      rw [div_mul_eq_mul_div, eq_div_iff (w846707.trans_le w400167).ne']
      ring
    · rintro ω z hz o (rfl | rfl) <;> simp_all [w936871]

end w357961.v174784
