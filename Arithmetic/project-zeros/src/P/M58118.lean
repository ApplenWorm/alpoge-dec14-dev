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
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  exact Real.log_prod fun r _ => by exact_mod_cast (hn r).ne'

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

def w868569 (p₀ : v297605) (p : Fin q → v297605) (c : ℝ) (ω : w242071 n) : ∀ l, (w444685 n p₀ p c).X l :=
  Option.rec ω ω

theorem w222411 (p₀ : v297605) (p : Fin q → v297605) (c : ℝ) : w409081 (w444685 n p₀ p c) (w868569 p₀ p c) := by
  refine w902857 (fun ω => by simp [w444685, w868569]) fun ω z h => ?_
  simp only [w444685] at h
  split_ifs at h with hz
  · funext o
    cases o with
    | none => exact hz.1
    | some i => exact hz.2 i
  · exact absurd rfl h

theorem w013217 (p₀ : v297605) (p : Fin q → v297605) (c : ℝ) (x) : (w444685 n p₀ p c).v764731 x = c := by
  simp [v879065.v764731, w444685]

private theorem w561169 {S : Type} [Fintype S] {μ : S → ℚ} {a b : w930260} {φ : S → ∀ v, a.X v}
    {ψ : S → ∀ v, b.X v} (ha : w169289 a μ φ) (hb : w169289 b μ ψ)
    (hab : ∀ v, w925860 b ψ (a.y v) fun s => φ s v) (hba : ∀ v, w925860 a φ (b.y v) fun s => ψ s v)
    (hw : ∀ s, a.v764731 (φ s) = b.v764731 (ψ s)) {G : ℝ} (hG : 0 < G) : a.ex F G = b.ex F G :=
  le_antisymm (by simpa using ha.w222813 hb hab (c := 0) (fun s => by simp [hw]) F hG)
    (by simpa using hb.w222813 ha hba (c := 0) (fun s => by simp [hw]) F hG)

private theorem w848806 {a : w930260} (hw : ∀ v x, a.wt v x = 0) (h0 : a.w579066 = 0) (x) : a.v764731 x = 0 := by
  simp [w930260.v764731, hw, h0]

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
    w169289 (v241572 n y) (fun _ : w242071 n => 1) fun ω (v : Fin q × U) => ω v.1 :=
  fun _ => rfl

theorem w562149 (y : Fin q → U → v297605) (x) : (v241572 n y).v764731 x = 0 := by
  simp [w930260.v764731, v241572]

theorem w713754 [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → v297605) (G : ℝ) :
    (w930260.v791575 M y).ex F G = Real.exp (w844658 y * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hT : (w930260.v791575 M y).T ≠ 0 := fun h => by
    have := congrFun h fun _ => m
    simp [w930260.v791575] at this
    exact one_ne_zero this
  rw [w930260.w668142 F G hT, w930260.w383758]

theorem w691708 (n : Fin 0 → ℕ) (y : Fin 0 → U → v297605) {G : ℝ} (hG : 0 < G) :
    (v241572 n y).ex F G = 1 := by
  have hb := (w130292 Unit fun _ : Unit => (0 : v297605)).v182645 (Equiv.ofUnique (w242071 n) Unit)
  rw [w561169 F (w677904 y) hb (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ => (w848806 (fun _ _ => rfl) rfl _).trans (w848806 (fun _ _ => rfl) rfl _).symm) hG,
    w713754]
  simp

theorem w707015 [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → v297605) {G : ℝ}
    (hG : 0 < G) : (v241572 n y).ex F G =
      (w930260.v791575 (Fin (n 0)) (y 0)).ex F G * (v241572 (Fin.tail n) (Fin.tail y)).ex F G := by
  have hb := (w130292 (Fin (n 0)) (y 0)).mul (w677904 (n := Fin.tail n) (Fin.tail y))
  simp only [mul_one] at hb
  have ha := (w677904 (n := n) y).v182645 (Fin.consEquiv fun r => Fin (n r))
  rw [← w930260.w354129, w561169 F ha hb ?_ ?_ (fun _ => (w848806 (fun _ _ => rfl) rfl _).trans
    (w848806 (by rintro (v | v) x <;> rfl) (by simp [w930260.mul, w930260.v791575, v241572]) _).symm) hG]
  · rintro ⟨r, u⟩
    cases r using Fin.cases with
    | zero => exact fun s s' hs => hs (.inl u) rfl
    | succ r => exact fun s s' hs => hs (.inr (r, u)) rfl
  · rintro (u | ⟨r, u⟩) s s' hs
    · exact hs (0, u) rfl
    · exact hs (r.succ, u) rfl

theorem w543517 [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → v297605) {G : ℝ} (hG : 0 < G) :
    (v241572 n y).ex F G = Real.exp ((∑ r, w844658 (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [w691708 F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [w707015 F n y hG, w713754, ih (n := Fin.tail n) (fun r => hn r.succ),
      Fin.sum_univ_succ, add_div, Real.exp_add, Fintype.card_fin]
    rfl
end units

theorem w233482 (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : v297605) (p p' : Fin q → v297605) (c c' : ℝ)
    {G : ℝ} (hG : 0 < G) :
    (v908891 s (w444685 n p₀' p' c') (w444685 n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (w844658 ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  have ha := w035613 s (w222411 (n := n) p₀' p' c') (w222411 p₀ p c)
  have hb := (w677904 (n := n) fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]).up
    (c' + c - s * Real.log (Fintype.card (w242071 n)))
  rw [w561169 F ha hb ?_ ?_ ?_ hG, w930260.w079485, w543517 F hn _ hG, w185613 hn,
    ← Real.exp_add, ← add_div]
  · congr 2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    · exact funext fun r => hs (r, 2) rfl
    · exact hs (r, 3) rfl
    · exact funext fun r => hs (r, 0) rfl
    · exact hs (r, 1) rfl
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    · exact congrFun (hs (.inr none) rfl) r
    · exact hs (.inr (some r)) rfl
    · exact congrFun (hs (.inl none) rfl) r
    · exact hs (.inl (some r)) rfl
  · intro ω
    rw [w760582, w013217, w013217]
    simp [w930260.v764731, w930260.up, v241572]

theorem w403829 {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : v297605) (p p' : ι → Fin q → v297605) (c c' : ι → ℝ) (t t' : κ → Fin q → v297605) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (w482381 s (fun k => w444685 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => w444685 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (w482381 s (fun k => w444685 n p₀ (t k) (d k)) (fun i => w444685 n p₀ (p i) (c i)) m).ex F G
          ^ (1 - θ) *
        (w482381 s (fun k => w444685 n p₀ (t' k) (d' k)) (fun i => w444685 n p₀ (p' i) (c' i)) m).ex F G
          ^ θ := by
  let P := w482381 s (fun k => w444685 n p₀ (t k) (d k)) (fun i => w444685 n p₀ (p i) (c i)) m
  let P' := w482381 s (fun k => w444685 n p₀ (t' k) (d' k)) (fun i => w444685 n p₀ (p' i) (c' i)) m
  convert w930260.w289403 F P P.y P'.y P.wt P'.wt P.w579066 P'.w579066 hθ hG using 3
  · simp only [P, P', w482381, v796793, w930260.up, w930260.w511638]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, v879065.w683382, w444685, Option.elim_none, Option.elim_some,
          Pi.add_apply, Pi.smul_apply] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by ring : (0 : ℝ) = (1 - θ) * 0 + θ * 0)
    · simp [v879065.w683382]
      ring
  · rfl
  · rfl

end w357961.v174784.w266426
