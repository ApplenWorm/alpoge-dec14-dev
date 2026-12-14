module

public import P.M59340

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w266426
open Flat (w844658)

variable (F : Flat) {q : ℕ}

abbrev w242071 (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem w185613 {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (w242071 n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

open Classical in
def w444685 (n : Fin q → ℕ) (p₀ : v297605) (p : Fin q → v297605) (c : ℝ) : v879065 (w242071 n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  w433045 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  w579066 := c

variable {n : Fin q → ℕ}

def w868569 (p₀ : v297605) (p : Fin q → v297605) (c : ℝ) (ω : w242071 n) : ∀ l, (w444685 n p₀ p c).X l := Option.rec ω ω

theorem w222411 (p₀ : v297605) (p : Fin q → v297605) (c : ℝ) : w409081 (w444685 n p₀ p c) (w868569 p₀ p c) := by
  refine w902857 (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun w713276 => hz (ite_eq_right w713276)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem w013217 (p₀ : v297605) (p : Fin q → v297605) (c : ℝ) (x) : (w444685 n p₀ p c).v764731 x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def v241572 (n : Fin q → ℕ) (y : Fin q → U → v297605) : w930260 where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : w242071 n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  w579066 := 0

theorem w677904 (y : Fin q → U → v297605) :
    w169289 (v241572 n y) (fun _ : w242071 n => 1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem w562149 (y : Fin q → U → v297605) (x) : (v241572 n y).v764731 x = 0 := (add_zero _).trans sum_const_zero

theorem w713754 [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → v297605) (G : ℝ) :
    (w930260.v791575 M y).ex F G = Real.exp (w844658 y * Real.log (Fintype.card M) / G) := by
  have hT : (w930260.v791575 M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [w930260.ex, ite_eq_right hT, w930260.w383758]

theorem w691708 (n : Fin 0 → ℕ) (y : Fin 0 → U → v297605) {G : ℝ} (hG : 0 < G) : (v241572 n y).ex F G = 1 := by
  have h := (w130292 Unit fun _ : Unit => (0 : v297605)).v182645 (Equiv.ofUnique (w242071 n) Unit)
  have w446516 : ∀ x, (w930260.v791575 Unit fun _ : Unit => (0 : v297605)).v764731 x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (w677904 y).w373349 h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((w562149 y _).trans (w446516 _).symm).le
  have h2 := h.w373349 (w677904 y) (fun _ _ _ _ => rfl) fun _ => ((w562149 y _).trans (w446516 _).symm).ge
  rw [le_antisymm (h1.w222813 F hG) (h2.w222813 F hG), w713754]
  simp

theorem w707015 [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → v297605) {G : ℝ} (hG : 0 < G) :
    (v241572 n y).ex F G = (w930260.v791575 (Fin (n 0)) (y 0)).ex F G * (v241572 (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((w130292 (Fin (n 0)) (y 0)).mul (w677904 (n := Fin.tail n) (Fin.tail y))).v182645
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × w242071 (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have w446516 : ∀ x, ((w930260.v791575 (Fin (n 0)) (y 0)).mul (v241572 (Fin.tail n) (Fin.tail y))).v764731 x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (w677904 y).w373349 h ?_ fun _ => ((w562149 y _).trans (w446516 _).symm).le
  have h2 := h.w373349 (w677904 y) ?_ fun _ => ((w562149 y _).trans (w446516 _).symm).ge
  · rw [le_antisymm (h1.w222813 F hG) (h2.w222813 F hG), w930260.w354129]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem w543517 [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → v297605) {G : ℝ} (hG : 0 < G) :
    (v241572 n y).ex F G = Real.exp ((∑ r, w844658 (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [w691708 F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [w707015 F n y hG, w713754, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem w233482 (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : v297605) (p p' : Fin q → v297605) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (v908891 s (w444685 n p₀' p' c') (w444685 n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (w844658 ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → v297605 := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := w035613 s (w222411 (n := n) p₀' p' c') (w222411 p₀ p c)
  have hu := (w677904 (n := n) y).up (c' + c - s * Real.log (Fintype.card (w242071 n)))
  have w446516 : ∀ ω x, (v908891 s (w444685 n p₀' p' c') (w444685 n p₀ p c)).v764731 (w674897 s (w868569 p₀' p' c') (w868569 p₀ p c) ω) =
      ((v241572 n y).up (c' + c - s * Real.log (Fintype.card (w242071 n)))).v764731 x := fun ω x => by
    rw [w760582, w013217, w013217]
    exact (((w240276 _ _ x).trans (congrArg (· + _) (w562149 y x))).trans (zero_add _)).symm
  have h1 := hp.w373349 hu ?_ fun _ => (w446516 _ _).le
  have h2 := hu.w373349 hp ?_ fun _ => (w446516 _ _).ge
  · rw [le_antisymm (h1.w222813 F hG) (h2.w222813 F hG), w930260.w079485, w543517 F hn y hG, ← Real.exp_add, ← add_div,
      w185613 hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem w403829 {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : v297605)
    (p p' : ι → Fin q → v297605) (c c' : ι → ℝ) (t t' : κ → Fin q → v297605) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (w482381 s (fun k => w444685 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => w444685 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (w482381 s (fun k => w444685 n p₀ (t k) (d k)) (fun i => w444685 n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (w482381 s (fun k => w444685 n p₀ (t' k) (d' k)) (fun i => w444685 n p₀ (p' i) (c' i)) m).ex F G ^ θ := by
  let P := w482381 s (fun k => w444685 n p₀ (t k) (d k)) (fun i => w444685 n p₀ (p i) (c i)) m
  let P' := w482381 s (fun k => w444685 n p₀ (t' k) (d' k)) (fun i => w444685 n p₀ (p' i) (c' i)) m
  let w126093 := w482381 s (fun k => w444685 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => w444685 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → v297605 := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have w257099 : ∀ x : v297605, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : w126093.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact w257099 _
    · exact w257099 _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact w257099 _
    · exact w257099 _
    · rfl
  have w579418 : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : w126093.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, w579418 x, rfl, w579418 x]
  have h0 : w126093.w579066 = (1 - θ) * P.w579066 + θ * P.w579066 := by
    change P.w579066 = _
    ring
  have h := w930260.w289403 F P P.y y' P.wt w' P.w579066 P.w579066 hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end w357961.v174784.w266426
