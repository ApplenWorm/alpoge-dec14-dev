module

public import P.M11015

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w266426
open Flat (w844658)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : w930260} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def w169289 (a : w930260) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def w925860 (a : w930260) (φ : S → ∀ v, a.X v) (p : v297605) {M : Type} (w501155 : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → w501155 s = w501155 s'

theorem w169289.v688826 (h : w169289 a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra w713276
  push Not at w713276
  exact hx (by rw [h x]; exact sum_eq_zero fun s _ => ite_eq_right (w713276 s))

theorem w881078 (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : w169289 a μ φ := fun x => by
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [sum_eq_single s (fun s' _ w713276 => ite_eq_right fun h => w713276 (hφ h).symm) (by simp), ite_eq_left rfl, h1]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩]
    exact not_not.1 fun h => hx (h0 x h)

theorem w169289.up (h : w169289 a μ φ) (c : ℝ) : w169289 (a.up c) μ φ := h

theorem w169289.v182645 {S' : Type} [Fintype S'] (h : w169289 a μ φ) (e : S' ≃ S) : w169289 a (μ ∘ e) (φ ∘ e) := fun x => by
  classical
  rw [h x, ← e.sum_comp]
  rfl

theorem w169289.v243971 {S' : Type} [Fintype S'] (h : w169289 a μ φ) {f : S' → S} (hf : Function.Injective f)
    (h0 : ∀ s ∉ Set.range f, μ s = 0) : w169289 a (μ ∘ f) (φ ∘ f) := fun x =>
  (h x).trans (Fintype.sum_of_injective f hf _ _ (fun s hs => by rw [h0 s hs, ite_self]) fun _ => rfl).symm

theorem w169289.w733964 [IsEmpty S] (h : w169289 a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 := by
  have : a.T = 0 := funext fun x => by rw [h x]; simp
  simp [w930260.ex, this]

theorem w240276 (a : w930260) (c : ℝ) (x) : (a.up c).v764731 x = a.v764731 x + c :=
  (add_assoc _ _ _).symm

open Classical in
def w020682 (a b : w930260) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : v324924 ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset v297605)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun w573381 => by rw [h v (Subtype.ext w573381)]
    · exact forall_congr' fun v => forall_congr' fun w573381 => by rw [h' v (Subtype.ext w573381)]

theorem w999322 (hk : ∀ v, w925860 b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (w020682 a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have hz := h ((w020682 a b φ ψ).p v)
  simp only [w020682, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨s', h1, h2⟩ := hz
  exact (h1 v rfl).trans (hk v s' s fun u hu => (h2 u hu).symm)

open Classical in
theorem w222466 (hk : ∀ v, w925860 b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (w020682 a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hx
  · exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun v _ => congrFun hx v, fun _ _ => rfl⟩
  · by_contra w713276
    exact hx (w999322 hk fun z => prod_ne_zero_iff.1 w713276 z (mem_univ z))

theorem w169289.w373349 (ha : w169289 a μ φ) (hb : w169289 b μ ψ) (hk : ∀ v, w925860 b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.v764731 (φ s) ≤ b.v764731 (ψ s)) : a.w671985 b := by
  classical
  refine w930260.v155653.w373349 ⟨w020682 a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp only [hb _, mul_sum]
    rw [ha x, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ w713276 => by rw [ite_eq_right w713276, mul_zero]) (by simp), w222466 hk,
      ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    congr
  · obtain ⟨s, rfl⟩ := hb.v688826 hx'
    rw [w999322 hk hA]
    exact hw s

theorem w169289.w222813 (ha : w169289 a μ φ) (hb : w169289 b μ ψ) (hk : ∀ v, w925860 b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.v764731 (φ s) ≤ b.v764731 (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← w930260.w079485]
  exact (ha.w373349 (hb.up c) hk fun s => (hw s).trans_eq (w240276 b c _).symm).w222813 F hG

def w939326 {S' : Type} (a b : w930260) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') : ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem w169289.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : w169289 a μ φ)
    (hb : w169289 b ν ψ) : w169289 (a.mul b) (fun s => μ s.1 * ν s.2) (w939326 a b φ ψ) := fun x => by
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h : x = w939326 a b φ ψ (s, s')
  · subst h
    exact (congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra w713276
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 w713276
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (not_not.1 fun h => h1 (ite_eq_right h)) v, congrFun (not_not.1 fun h => h2 (ite_eq_right h)) v]

theorem w130292 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M] (y : V → v297605) :
    w169289 (w930260.v791575 M y) (fun _ : M => 1) fun m _ => m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine w881078 (fun _ _ h => congrFun h v₀) (fun _ => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  refine ⟨x v₀, funext fun v => ?_⟩
  by_contra w713276
  exact hx (ite_eq_right fun h => w713276 (h v v₀))

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : w930260) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (w501155 : S → M) (q : Q → v297605) : w930260 where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  w433045 := Sum.rec a.w433045 fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => w501155 s)
    if x = Sum.rec (φ s) (fun _ => w501155 s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  w579066 := a.w579066

def w725329 (a : w930260) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (w501155 : S → M) (q : Q → v297605) (s : S) :
    ∀ v, (ext a μ φ w501155 q).X v := Sum.rec (φ s) fun _ => w501155 s

theorem w430269 (w501155 : S → M) (q : Q → v297605) : w169289 (ext a μ φ w501155 q) μ (w725329 a μ φ w501155 q) := fun _ => rfl

theorem w033401 (w501155 : S → M) (q : Q → v297605) (s : S) :
    (ext a μ φ w501155 q).v764731 (w725329 a μ φ w501155 q s) = a.v764731 (φ s) :=
  congrArg (· + a.w579066) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

theorem w925860.ext {p : v297605} {N : Type} {l : S → N} (h : w925860 a φ p l) (w501155 : S → M) (q : Q → v297605) :
    w925860 (ext a μ φ w501155 q) (w725329 a μ φ w501155 q) p l :=
  fun s s' hs => h s s' fun v w573381 => hs (.inl v) w573381

theorem w496870 (w501155 : S → M) (q : Q → v297605) (p : Q) :
    w925860 (ext a μ φ w501155 q) (w725329 a μ φ w501155 q) (q p) w501155 :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem w668983 (v : a.V) : w925860 a φ (a.y v) fun s => φ s v := fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem w925860.mono {p : v297605} {N N' : Type} {l : S → N} {l' : S → N'} (h : w925860 a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : w925860 a φ p l' := fun s s' hs => hl s s' (h s s' hs)

def w861920 (a : w930260) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → v297605) (s : S) :
    ∀ v, (a.w426217 v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem w169289.w426217 (h : w169289 a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → v297605) :
    w169289 (a.w426217 v₀ c q) μ (w861920 a φ v₀ c q) := fun x => by
  classical
  simp only [w930260.w426217]
  split_ifs with hx
  · refine (h _).trans <| sum_congr rfl fun s _ => if_congr ⟨fun h => funext ?_, fun h => ?_⟩ rfl rfl
    · rintro (v | p)
      exacts [congrFun h v, (hx p).trans (congrArg c (congrFun h v₀))]
    · subst h
      rfl
  · exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx (by subst h; exact fun _ => rfl)).symm

omit [Fintype S] in
theorem w587317 (v₀ : a.V) (c : a.X v₀ → M) (q : Q → v297605) (s : S) :
    (a.w426217 v₀ c q).v764731 (w861920 a φ v₀ c q s) = a.v764731 (φ s) :=
  congrArg (· + a.w579066) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

end w357961.v174784.w266426
