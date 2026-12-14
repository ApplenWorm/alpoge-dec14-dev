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
theorem w941390 {a : w930260} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ}
    {z : ∀ v, Fin n → a.X v} (hz : (w501155 a v₀ c n k).T z ≠ 0) : w361913 c (z v₀) = k ∧ w857491 n a.T z ≠ 0 :=
        by
  dsimp only [w501155] at hz
  split_ifs at hz with h
  exacts [⟨h, hz⟩, absurd rfl hz]

theorem w679479 (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (w501155 a v₀ c n k).T ≠ 0) :
    (w501155 a v₀ c n k).w830936 F ≤ n * a.w830936 F :=
  (v155653.w015842 F (v155653.w932081 (a := w501155 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, w361913 c (h ▸ x) = k) (fun _ x => x) (fun _ hz => ite_eq_left (hz v₀
        rfl))
    (fun _ hz v w573381 => by subst v; exact (w941390 hz).1) fun _ _ => le_rfl) h).trans (w653076 F
        ha n).le

theorem w515109 (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.w998683 v₀ g).v764731 x = a.v764731 x + g (x v₀) :=
    by
  show ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.w579066 = ∑ v, a.wt v (x v) +
      a.w579066 + _
  rw [sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _)]
  ring

variable [Fintype M]

theorem w061098 (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (w501155 a v₀ c n k).T ≠ 0) :
    (w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n k).w830936 F = (w501155 a v₀ c n k).w830936 F + ∑ m, k m * g m := by
  have e (z : ∀ v, Fin n → a.X v) (hz : (w501155 a v₀ c n k).T z ≠ 0) :
      (w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n k).v764731 z = ((w501155 a v₀ c n k).up (∑ m, k m * g
          m)).v764731 z := by
    rw [show ((w501155 a v₀ c n k).up _).v764731 z = (pow a n).v764731 z + _ from (add_assoc _ _ _).symm]
    change (pow (a.w998683 v₀ fun x => g (c x)) n).v764731 z = _
    rw [w487397]
    refine (w487397 (a.w998683 v₀ fun x => g (c x)) n z).trans ?_
    refine (sum_congr rfl fun i _ => w515109 a v₀ (fun x => g (c x)) fun v => z v i).trans ?_
    rw [sum_add_distrib, w508539 c (z v₀) g, (w941390 hz).1]
    simp only [mul_comm]
  have s₁ : (w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n k).v155653 ((w501155 a v₀ c n k).up (∑ m, k m * g
      m)) :=
    v155653.w932081 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).le
  have s₂ : ((w501155 a v₀ c n k).up (∑ m, k m * g m)).v155653 (w501155 (a.w998683 v₀ fun x => g (c x)) v₀ c n
      k) :=
    v155653.w932081 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).ge
  exact le_antisymm ((v155653.w015842 F s₁ h).trans_eq (add_assoc _ _ _).symm)
    ((add_assoc _ _ _).trans_le (v155653.w015842 F s₂ h))

variable (Y : M → w930260)

theorem w172641 (z : ∀ v, (a.v509552 v₀ c Y).X v) : (a.v509552 v₀ c Y).v764731 z =
    a.v764731 (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).w579066 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have e := w515109 a v₀ (fun x => (Y (c x)).w579066) fun v => z (.inl v)
  refine (congrArg (· + a.w579066) (Fintype.sum_sum_type fun v => (a.v509552 v₀ c Y).wt v (z v))).trans ?_
  exact (add_right_comm _ _ _).trans ((congrArg (· + _) e).trans (add_assoc _ _ _))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.v509552 v₀ c Y).X v}

theorem pattern (hz : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(v892529 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ v892529 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := w941390 hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  exact (w644858 (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ _)))
      p).trans
    (w168149 (ω := fun i => c (z (.inl v₀) i))).symm

private theorem v070722 {A n k} {P P' : Finset (Fin n)} {h : #P = k} {h' : #P' = k} {η : _ →
    Option A}
    {ξ} (e : P = P') (hc : v005280 P h η ξ) : v005280 P' h' η ξ := by
  subst e; exact hc

private theorem w924053 (hz : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) {ω : Fin n → M}
    (hω : ∀ i, c (z (.inl v₀) i) = ω i) {p P} {hP : #P = k p.1} {ξ}
    (hc : v005280 P hP (z (.inr p)) ξ) : P = v892529 ω p.1 := by
  ext i
  exact (hc.v956345 i).symm.trans (((pattern hz).2 p i).trans (by simp only [w168149, hω]))

variable (h : ∀ m, #(v892529 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, v005280 (v892529 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem w029821 : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).T z =
    (w501155 a v₀ c n k).T (fun v => z (.inl v)) * (v361912 fun m => pow (Y m) (k m)).T ξ := by
  have hk : w361913 c (z (.inl v₀)) = k := funext h
  simp only [w857491, ite_eq_left hk, w930260.v509552, prod_mul_distrib]
  congr 1
  exact w083809 Y h hc

theorem w703423 : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).v764731 z =
    (w501155 a v₀ c n k).v764731 (fun v => z (.inl v)) + (v361912 fun m => pow (Y m) (k m)).v764731 ξ := by
  refine (w487397 (a.v509552 v₀ c Y) n z).trans ((sum_congr rfl fun i _ => w172641 a v₀ c Y
      _).trans ?_)
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (w487397 a n _).symm (w520243 Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem w198462 :
    ((w501155 a v₀ c n k).mul (v361912 fun m => pow (Y m) (k m))).v155653 (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n
        k) := by
  refine v155653.w416153 ⟨(a.v509552 v₀ c Y).V, (a.v509552 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl v)
      | .inr p => ∃ P h, v005280 P h (x' (.inr p)) (x (.inr p)),
    by rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only <;> rw [h _ rfl, h' _ rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have hc p : v005280 (v892529 (fun i => c (x' (.inl v₀) i)) p.1) ((pattern hx').1 p.1) (x' (.inr p)) (x
        (.inr p)) := by
      obtain ⟨P, hP, hc⟩ := hA (.inr p)
      exact v070722 (w924053 hx' (fun _ => rfl) hc) hc
    have e : (fun v => x' (.inl v)) = fun v => x (.inl v) := funext fun v => (hA (.inl v)).symm
    rw [w029821 _ hc, w703423 _ hc, e, w974871]
    exact ⟨rfl, le_rfl⟩
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl v) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl v) := fun v => hA₂ (.inl v)
    funext v
    rcases v with v | p
    · rw [← e₁, ← e₂]
    · obtain ⟨P₁, hP₁, hc₁⟩ := hA₁ (.inr p)
      obtain ⟨P₂, hP₂, hc₂⟩ := hA₂ (.inr p)
      obtain rfl := w924053 (ω := fun i => c (x (.inl v₀) i)) h₁ (fun i => by rw [e₁]) hc₁
      obtain rfl := w924053 (ω := fun i => c (x (.inl v₀) i)) h₂ (fun i => by rw [e₂]) hc₂
      exact hc₁.v813901 hc₂
  · intro x hx
    have hk : ∀ m, #(v892529 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (w941390 (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => w962053 (hk p.1) (x (.inr p))
    let x' : ∀ v, Fin n → (a.v509552 v₀ c Y).X v := fun s => match s with
      | .inl v => x (.inl v)
      | .inr p => η p
    refine ⟨x', ?_, fun s => ?_⟩
    · rw [w029821 (z := x') hk hη]; exact hx
    · rcases s with v | p
      exacts [rfl, ⟨_, _, hη p⟩]

open Classical in
def w662837 : w930260 := a.w426217 v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem w084587 {x : ∀ v, Fin n → (w662837 a v₀ c Y).X v}
    (hx : (w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  funext i
  by_contra w713276
  exact prod_ne_zero_iff.1 (w941390 hx).2 i (mem_univ _) (ite_eq_right fun h' => w713276 (h' p))

variable {a v₀ c Y n k} in
theorem w169011 {x : ∀ v, Fin n → (w662837 a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).T x = (w501155 a v₀ c n k).T fun v => x (.inl v) := by
  dsimp only [w501155]
  congr 1
  exact prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i

open Classical in
theorem w037884 (x : ∀ v, Fin n → (w662837 a v₀ c Y).X v) :
    (w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).v764731 x = (w501155 a v₀ c n k).v764731 fun v => x (.inl v) :=
  (w487397 (w662837 a v₀ c Y) n x).trans ((sum_congr rfl fun _ _ => w587317 a v₀ c _ _).trans
    (w487397 a n _).symm)

theorem w474326 : (w501155 (a.v509552 v₀ c Y) (.inl v₀) c n k).v155653
    ((w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).mul (v361912 fun m => pow (Y m) (k m))) := by
  refine v155653.w416153 ⟨(a.v509552 v₀ c Y).V, (a.v509552 v₀ c Y).y, id, Sum.elim id Sum.inr, fun _ =>
      rfl,
    by rintro ((v | p) | p) <;> rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl (.inl v))
      | .inr p => ∃ h, v005280 (v892529 (x' (.inl (.inr p))) p.1) h (x (.inr p)) (x' (.inr p)),
    by
      rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only
      · rw [h _ rfl, h' (.inl (.inl v)) rfl]
      · rw [h _ rfl, h' (.inl (.inr p)) rfl, h' (.inr p) rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have e : ∀ v, x (.inl v) = x' (.inl (.inl v)) := fun v => hA (.inl v)
    have hs := w084587 (left_ne_zero_of_mul hx')
    have hk : ∀ m, #(v892529 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun ((e v₀).symm ▸ (w941390 (left_ne_zero_of_mul hx')).1)
    have hc p : v005280 (v892529 (fun i => c (x (.inl v₀) i)) p.1) (hk p.1) (x (.inr p)) (x' (.inr p)) :=
        by
      obtain ⟨h, hc⟩ := hA (.inr p)
      refine v070722 ?_ hc
      rw [hs p, ← e]
      rfl
    have e' := funext e
    refine ⟨?_, ?_⟩
    · rw [w029821 hk hc, e']
      exact congrArg (· * _) (w169011 (x := fun v => x' (.inl v)) hs).symm
    · rw [w703423 hk hc, w974871, e']
      exact (congrArg (· + _) (w037884 a v₀ c Y n k fun v => x' (.inl v)).symm).le
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl (.inl v)) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl (.inl v)) := fun v => hA₂ (.inl v)
    have s₁ := w084587 (left_ne_zero_of_mul h₁)
    have s₂ := w084587 (left_ne_zero_of_mul h₂)
    funext v
    rcases v with (v | p) | p
    · rw [← e₁, ← e₂]
    · rw [s₁, s₂, ← e₁, ← e₂]
    · obtain ⟨h₁', hc₁⟩ := hA₁ (.inr p)
      obtain ⟨h₂', hc₂⟩ := hA₂ (.inr p)
      have w188036 : v892529 (x₁ (.inl (.inr p))) p.1 = v892529 (x₂ (.inl (.inr p))) p.1 := by
        rw [s₁ p, s₂ p, ← e₁, ← e₂]
      exact (v070722 w188036 hc₁).v291865 hc₂
  · intro x hx
    obtain ⟨hk, hpat⟩ := pattern hx
    choose ξ hξ using fun p : Σ m, (Y m).V => w446489 (hk p.1) (hpat p)
    let x' : ∀ v, ((w501155 (w662837 a v₀ c Y) (.inl v₀) c n k).mul (v361912 fun m => pow (Y m) (k m))).X v
        :=
      fun s => match s with
        | .inl (.inl v) => x (.inl v)
        | .inl (.inr _) => fun i => c (x (.inl v₀) i)
        | .inr p => ξ p
    refine ⟨x', ?_, fun s => ?_⟩
    · have := w029821 hk hξ ▸ hx
      exact (congrArg (· * _) (w169011 (x := fun v => x' (.inl v)) fun _ => rfl)).trans_ne this
    · rcases s with v | p
      exacts [rfl, ⟨hk p.1, hξ p⟩]

private theorem w397903 {b : w930260} (hb : b.T ≠ 0) (m : ℕ) : (pow b m).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨fun v _ => x v, by simp only [w857491, prod_const]; exact pow_ne_zero _ hx⟩

private theorem w340888 {b b' : w930260} (h : (b.mul b').T ≠ 0) : b.T ≠ 0 := fun h0 =>
  h (funext fun x => show b.T _ * _ = 0 by rw [h0]; exact zero_mul _)

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem w295544 : (v361912 fun m => pow (Y m) (k m)).T ≠ 0 :=
  v666559 fun m => w397903 (hY m) _

theorem w395467 : (v361912 fun m => pow (Y m) (k m)).w830936 F = ∑ m, k m * (Y m).w830936 F :=
  (w569598 F _ fun m => w397903 (hY m) _).trans (sum_congr rfl fun m _ => w653076 F (hY m) _)

include ha

theorem w952209 : (a.v509552 v₀ c Y).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose y hy using fun m => Function.ne_iff.1 (hY m)
  classical
  refine Function.ne_iff.2 ⟨fun s => match s with
    | .inl v => x v
    | .inr p => if p.1 = c (x v₀) then some (y p.1 p.2) else none, ?_⟩
  exact (congrArg (a.T x * ·) (w844210 (x := y _) (fun j l hj => ite_eq_right hj)
    fun l => ite_eq_left rfl)).trans_ne (_root_.mul_ne_zero hx (hy _))

theorem w046692 : (a.w998683 v₀ fun x => (Y (c x)).w830936 F).w830936 F ≤ (a.v509552 v₀ c Y).w830936 F := by
  refine w911821 F (a := a.w998683 v₀ fun x => (Y (c x)).w830936 F) ha v₀ c fun n k h => ?_
  replace h : (w501155 a v₀ c n k).T ≠ 0 := h
  have hm := w190916.v930846 h (w295544 k hY)
  have hs := w198462 a v₀ c Y n k
  refine (w061098 F a v₀ c (fun m => (Y m).w830936 F) h).trans_le ?_
  rw [← w395467 F k hY, ← w498572 F h (w295544 k hY)]
  exact (v155653.w015842 F hs hm).trans
    (w679479 F (a.v509552 v₀ c Y) (.inl v₀) c (w952209 v₀ c ha hY) (v155653.v915263 hs hm))

theorem w186570 :
    (a.v509552 v₀ c Y).w830936 F ≤ ((w662837 a v₀ c Y).w998683 (.inl v₀) fun x => (Y (c x)).w830936 F).w830936 F := by
  refine w911821 F (w952209 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := w474326 a v₀ c Y n k
  have hl := w340888 (v155653.v915263 hs h)
  refine (v155653.w015842 F hs h).trans ?_
  rw [w498572 F hl (w295544 k hY), w395467 F k hY, ← w061098 F (w662837 a v₀ c Y)
      (.inl v₀) c (fun m => (Y m).w830936 F) hl]
  have ht : (w662837 a v₀ c Y).T ≠ 0 := by classical exact v155653.v915263 (w530466 a v₀ c _) ha
  exact w679479 F ((w662837 a v₀ c Y).w998683 (.inl v₀) fun x => (Y (c x)).w830936 F) (.inl v₀) c ht hl

omit ha hY in
theorem w744316 {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → v297605) (g : a.X v₀ → ℝ) :
    ((a.w426217 v₀ c q).w998683 (.inl v₀) g).v155653 ((a.w998683 v₀ g).w426217 v₀ c q) :=
  v155653.w932081 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
      trivial)
    fun z _ => ((w515109 (a.w426217 v₀ c q) (.inl v₀) g z).trans ((congrArg (· + _) (w587317 a v₀ c
        q z)).trans
      ((w515109 a v₀ g _).symm.trans (w587317 (a.w998683 v₀ g) v₀ c q z).symm))).le

end w357961.v174784.w190916
