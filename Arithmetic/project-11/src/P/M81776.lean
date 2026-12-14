module

public import P.M32705
public import P.M00772

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w190916
open w930260
open Flat (w844658)
variable (F : Flat) (a : w930260) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem w941390 {a : w930260} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (w501155 a v₀ c n k).T z ≠ 0) : w361913 c (z v₀) = k ∧ w857491 n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem w239707 (n : ℕ) (k : M → ℕ) : (w501155 a v₀ c n k).v155653 (pow a n) := by
  refine v155653.w932081 (a := w501155 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, w361913 c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (w941390 hz).1

theorem w679479 (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (w501155 a v₀ c n k).T ≠ 0) :
    (w501155 a v₀ c n k).w830936 F ≤ n * a.w830936 F :=
  (v155653.w015842 F (w239707 a v₀ c n k) h).trans_eq (w653076 F ha n)

theorem w515109 (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.w998683 v₀ g).v764731 x = a.v764731 x + g (x v₀) := by
  have : (a.w998683 v₀ g).v764731 x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.w579066 := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), v764731, add_right_comm]

variable [Fintype M]

theorem w061098 (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (w501155 a v₀ c n k).T ≠ 0) :
    (w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n k).w830936 F = (w501155 a v₀ c n k).w830936 F + ∑ m, k m * g m := by
  classical
  have w446516 (z : ∀ v, Fin n → a.X v) (hz : (w501155 a v₀ c n k).T z ≠ 0) :
      (pow (a.w998683 v₀ fun x => g (c x)) n).v764731 z = (pow a n).v764731 z + ∑ m, k m * g m := by
    refine (w487397 ..).trans <| (sum_congr rfl fun i _ => w515109 a v₀ _ _).trans ?_
    rw [sum_add_distrib, w487397, w508539 c (z v₀) g, (w941390 hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n k).v155653 ((w501155 a v₀ c n k).up (∑ m, k m * g m)) :=
    v155653.w932081 (a := w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((w446516 z hz).trans (add_assoc ..)).le
  have h2 : ((w501155 a v₀ c n k).up (∑ m, k m * g m)).v155653 (w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n k) :=
    v155653.w932081 (b := w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((w446516 z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (v155653.w015842 F h1 h) (v155653.w015842 F h2 h)).trans (add_assoc ..).symm

variable (Y : M → w930260)

theorem w172641 (z : ∀ v, (a.v509552 v₀ c Y).X v) : (a.v509552 v₀ c Y).v764731 z = a.v764731 (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).w579066 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.v509552 v₀ c Y).v764731 z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.v509552 v₀ c Y).wt v (z v) + a.w579066 := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (w515109 a v₀ (fun x => (Y (c x)).w579066) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.v509552 v₀ c Y).X v}

theorem pattern (hz : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(v892529 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ v892529 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := w941390 hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [w168149]
  exact w644858 (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(v892529 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, v005280 (v892529 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem w029821 : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).T z =
    (w501155 a v₀ c n k).T (fun v => z (.inl v)) * (v361912 fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (w083809 Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem w703423 : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).v764731 z =
    (w501155 a v₀ c n k).v764731 (fun v => z (.inl v)) + (v361912 fun m => pow (Y m) (k m)).v764731 ξ := by
  refine (w487397 (a.v509552 v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => w172641 a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (w487397 a n _).symm (w520243 Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem w198462 :
    ((w501155 a v₀ c n k).mul (v361912 fun m => pow (Y m) (k m))).v155653 (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.v509552 v₀ c Y).X v} (hz : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, v005280 P h (z (.inr p)) ξ) :
      v005280 (v892529 (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = v892529 (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.v956345 i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine v155653.w416153 ⟨(a.v509552 v₀ c Y).V, (a.v509552 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, v005280 P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, v005280 P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((w029821 _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((w703423 _ hc).trans <| Eq.symm <| (w974871 ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.v813901 h2
  · have h : ∀ m, #(v892529 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (w941390 (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => w962053 (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.v509552 v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (w029821 (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def w662837 : w930260 := a.w426217 v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem w084587 {x : ∀ v, Fin n → (w662837 a v₀ c Y).X v}
    (hx : (w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (w941390 hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem w169011 {x : ∀ v, Fin n → (w662837 a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).T x = (w501155 a v₀ c n k).T fun v => x (.inl v) := by
  have h : w857491 n (w662837 a v₀ c Y).T x = w857491 n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem w037884 (x : ∀ v, Fin n → (w662837 a v₀ c Y).X v) :
    (w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).v764731 x = (w501155 a v₀ c n k).v764731 fun v => x (.inl v) := by
  classical
  exact (w487397 _ n x).trans ((sum_congr rfl fun i _ => w587317 ..).trans (w487397 a n _).symm)

theorem w474326 : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).v155653
    ((w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).mul (v361912 fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.v509552 v₀ c Y).X v} {x : ∀ v, Fin n → (w662837 a v₀ c Y).X v}
      (hx : (w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, v005280 (v892529 (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, v005280 (v892529 (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [w084587 hx, e] at hξ
  refine v155653.w416153 ⟨(a.v509552 v₀ c Y).V, (a.v509552 v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, v005280 (v892529 (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, v005280 (v892529 (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, v005280 (v892529 μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(v892529 (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (w361913 c) (hA (.inl v₀))).symm.trans (w941390 h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(w029821 h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (w169011 (w084587 h0)).trans (congrArg _ e),
      ((w703423 h hc).trans <| Eq.symm <| (w974871 ..).trans <| congrArg (· + _) <|
        (w037884 ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (w084587 (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (w084587 (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.v291865
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => w446489 (h p.1) (hp p)
    let x : ∀ v, Fin n → (w662837 a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((w029821 h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (w169011 (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem w295544 : (v361912 fun m => pow (Y m) (k m)).T ≠ 0 := v666559 fun m => w825182 (hY m) _

theorem w395467 : (v361912 fun m => pow (Y m) (k m)).w830936 F = ∑ m, k m * (Y m).w830936 F :=
  (w569598 F _ fun m => w825182 (hY m) _).trans (sum_congr rfl fun m _ => w653076 F (hY m) _)

include ha

theorem w952209 : (a.v509552 v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (w844210 (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem w046692 : (a.w998683 v₀ fun x => (Y (c x)).w830936 F).w830936 F ≤ (a.v509552 v₀ c Y).w830936 F := by
  refine w911821 F (a := a.w998683 v₀ fun x => (Y (c x)).w830936 F) ha v₀ c fun n k h => ?_
  have h0 := v930846 (a := w501155 a v₀ c n k) h (w295544 k hY)
  have hs := w198462 a v₀ c Y n k
  have h1 := (v155653.w015842 F hs h0).trans (w679479 F _ _ _ (w952209 v₀ c ha hY) (v155653.v915263 hs h0))
  rw [w498572 F (a := w501155 a v₀ c n k) h (w295544 k hY), w395467 F k hY] at h1
  exact (w061098 F a v₀ c (fun m => (Y m).w830936 F) h).trans_le h1

theorem w186570 :
    (a.v509552 v₀ c Y).w830936 F ≤ ((w662837 a v₀ c Y).w998683 (.inl v₀) fun x => (Y (c x)).w830936 F).w830936 F := by
  have hB : (w662837 a v₀ c Y).T ≠ 0 := by
    classical
    exact v155653.v915263 (w530466 ..) ha
  refine w911821 F (w952209 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := w474326 a v₀ c Y n k
  have h0 : (w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    v155653.v915263 hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := v155653.w015842 F hs h
  rw [w498572 F h0 (w295544 k hY), w395467 F k hY] at h1
  exact (h1.trans_eq (w061098 F _ _ _ (fun m => (Y m).w830936 F) h0).symm).trans
    (w679479 F ((w662837 a v₀ c Y).w998683 (.inl v₀) fun x => (Y (c x)).w830936 F) (.inl v₀) c hB h0)

omit ha hY in
theorem w744316 {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → v297605) (g : a.X v₀ → ℝ) :
    ((a.w426217 v₀ c q).w998683 (.inl v₀) g).v155653 ((a.w998683 v₀ g).w426217 v₀ c q) :=
  v155653.w932081 (a := (a.w426217 v₀ c q).w998683 (.inl v₀) g) (b := (a.w998683 v₀ g).w426217 v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((w515109 ..).trans <| Eq.symm <| (w587317 (a.w998683 v₀ g) v₀ c q z).trans <| (w515109 ..).trans <|
      congrArg (· + _) (w587317 a v₀ c q z).symm).le

end w357961.v174784.w190916
