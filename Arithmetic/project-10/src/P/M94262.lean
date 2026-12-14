module

public import P.M03255
public import P.M50156
public import P.M03774

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w034888
open Flat (w844658)

variable (F : Flat) {A : Type} [Fintype A]

theorem w933345 {a b : w930260} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.v764731 x ≤ b.v764731 (ψ x)) : a.w671985 b := by
  refine (w930260.w025644 (K := fun x x' => w344779 (x' = ψ x)) (w801482 b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).w373349
  · rw [w013819, hT]
  · obtain rfl : x' = ψ x := w154526.1 h'
    exact hw x (hT x ▸ h)

theorem w274689 (a : w930260) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → v297605) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.w511638 y a.wt a.w579066).w830936 F ≤ a.w830936 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := w747703 F.tov412880 h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.w749239, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (w819932 F.tov412880 y).w167355 a.T a.wt + a.w579066 ≤ (w819932 F.tov412880 a.y).w167355 a.T a.wt + a.w579066 + _
  linarith

private theorem w595456 {a b : w930260} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.w830936 F ≤ b.w830936 F + s := by
  rw [w930260.w668142 F 1 ha, w930260.w668142 F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem w610657 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : w930260) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → v297605) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.w426217 v₀ c q).w830936 F ≤ a.w830936 F + Real.pi * R * Real.log (Fintype.card M) :=
  w595456 F ((w930260.w946311 a v₀ c q).v915263 h0) h0 (w930260.w419207 F a v₀ c q hR hq one_pos)

theorem w836250 (a : w930260) (h0 : a.T ≠ 0) (y y' : a.V → v297605) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.w511638 (s • y + t • y') (s • w + t • w') (s * c + t * c')).w830936 F ≤
      s * (a.w511638 y w c).w830936 F + t * (a.w511638 y' w' c').w830936 F := by
  have h := (w332007 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (w819932 F.tov412880 (s • y + t • y')).w167355 a.T (s • w + t • w') ≤
    s * (w819932 F.tov412880 y).w167355 a.T w + t * (w819932 F.tov412880 y').w167355 a.T w' at h
  change (w819932 F.tov412880 (s • y + t • y')).w167355 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((w819932 F.tov412880 y).w167355 a.T w + c) + t * ((w819932 F.tov412880 y').w167355 a.T w' + c')
  linarith

theorem w581839 (a : w930260) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.w511638 y w c = a.w511638 y' w' c' := by rw [hy, hw, hc]

theorem w703572 (s t : ℝ) : (!₂[0, s] : v297605) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem w738390 (s t : ℝ) : s • (!₂[0, t] : v297605) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem w744290 : (!₂[0, 0] : v297605) = 0 := by
  ext i
  fin_cases i <;> simp

theorem w749166 {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : v297605)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def v970709 (s : ℝ) (t u : v879065 A) : w930260 := v796793 s t u fun β α => w344779 (β = α)

theorem w377601 (s : ℝ) (t u : v879065 A) :
    (v908891 s t u).w830936 F + s * Real.log (Fintype.card A) = (v970709 s t u).w830936 F :=
  (congrArg (· + _) (w930260.w221883 F (v970709 s t u) _)).trans (neg_add_cancel_right ..)

theorem w541174 (s : ℝ) (t u : v879065 A) (z) :
    (v970709 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (w902014 β _)

theorem w308912 (ω : A) (z) : (v879065.v425603 A).T ω z = w344779 (z () = ω) := (w184558 1).trans (mul_one _)

theorem w004285 (z) : (v879065.v425603 A).v764731 z = 0 := (add_zero _).trans sum_const_zero

theorem w854155 [Nonempty A] : ∃ ω, (v879065.v425603 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (w308912 ..).trans_ne (w154526.2 rfl)⟩⟩

def w386586 (s : ℝ) (u : v879065 A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (v970709 s (v879065.v425603 A) u).X v := Sum.rec (fun _ => ω) x

theorem w030558 (s : ℝ) (u : v879065 A) (ω x) : (v970709 s (v879065.v425603 A) u).T (w386586 s u ω x) = u.T ω x :=
  (w541174 ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (w308912 ..)).trans (w902014 _ _))

theorem w857544 (s : ℝ) (u : v879065 A) (ω x) : (v970709 s (v879065.v425603 A) u).v764731 (w386586 s u ω x) = u.v764731 x :=
  (w008458 ..).trans ((congrArg (· + _) (w004285 _)).trans (zero_add _))

theorem w023125 (s : ℝ) {u : v879065 A} (hu : ∃ ω, u.T ω ≠ 0) : (v970709 s (v879065.v425603 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨w386586 s u ω x, (w030558 ..).trans_ne hx⟩

section w412903
variable (s : ℝ) (u : v879065 A) (m : ℕ)

def w412903 : w930260 := w190916.v361912 fun _ : Fin m => v970709 s (v879065.v425603 A) u

variable {m} in
def w411066 (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (w412903 s u m).X v :=
  fun p => w386586 s u (ω p.1) (x p.1) p.2

theorem w401998 (ω x) : (w412903 s u m).T (w411066 s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (v970709 s (v879065.v425603 A) u).T (w386586 s u (ω p) (x p))) _ fun p => w030558 s u (ω p) (x p)

theorem w649617 (ω x) : (w412903 s u m).v764731 (w411066 s u ω x) = ∑ p, u.v764731 (x p) :=
  (w190916.w856518 ..).trans (sum_congr rfl fun p _ => w857544 s u (ω p) (x p))

variable {u}
theorem w371774 (hu : ∃ ω, u.T ω ≠ 0) : (w412903 s u m).T ≠ 0 := w190916.v666559 fun _ => w023125 s hu

theorem w583631 (hu : ∃ ω, u.T ω ≠ 0) : (w412903 s u m).w830936 F = m * (v970709 s (v879065.v425603 A) u).w830936 F := by
  rw [w412903, w190916.w569598 F _ fun _ => w023125 s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end w412903

theorem w999278 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (v970709 s (v879065.v425603 A) (v879065.v425603 A)).w830936 F = s * Real.log (Fintype.card A) := by
  have h := w465424 (A := A) F hs 1
  rw [w930260.w668142 F 1 (a := v908891 s _ _) (w023125 s w854155), div_one, Real.exp_eq_one_iff] at h
  rw [← w377601, h, zero_add]

end w357961.v174784.w034888
