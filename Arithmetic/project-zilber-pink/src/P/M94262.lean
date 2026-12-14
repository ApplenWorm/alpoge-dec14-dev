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
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v')
    (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.v764731 x ≤ b.v764731 (ψ x)) : a.w671985 b := by
  refine (w930260.w025644 (K := fun x x' => w344779 (x' = ψ x)) ?_ (fun x => ?_) ?_).w373349
  · refine w801482 b.y (fun j x x' => x' j = ψ x j) (fun j x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff
    show (x₁' j = ψ x₁ j) = (x₂' j = ψ x₂ j)
    rw [h' j rfl, hψ j x₁ x₂ h]
  · rw [hT, w013819]
  · intro x x' hb hK
    obtain rfl := w154526.1 hK
    exact hw x (hT x ▸ hb)

theorem w274689 (a : w930260) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → v297605)
    (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.w511638 y a.wt a.w579066).w830936 F ≤ a.w830936 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have hu : y = Function.update a.y v (y v) := Function.eq_update_iff.2 ⟨rfl, hy⟩
  have := w747703 F.tov412880 h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [card_univ, F.w749239, ← hu, mul_comm] at this
  change (w819932 F.tov412880 y).w167355 a.T a.wt + a.w579066 ≤ (w819932 F.tov412880 a.y).w167355 a.T a.wt + a.w579066 + _
  linarith

theorem w610657 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : w930260)
    (h0 : a.T ≠ 0) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → v297605) {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.w426217 v₀ c q).w830936 F ≤ a.w830936 F + Real.pi * R * Real.log (Fintype.card M) := by
  have h := w930260.w419207 F a v₀ c q hR hq one_pos
  rw [w930260.w668142 F 1 ((a.w946311 v₀ c q).v915263 h0), w930260.w668142 F 1 h0,
    ← Real.exp_add, Real.exp_le_exp] at h
  simpa using h

theorem w836250 (a : w930260) (h0 : a.T ≠ 0) (y y' : a.V → v297605) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.w511638 (s • y + t • y') (s • w + t • w') (s * c + t * c')).w830936 F ≤
      s * (a.w511638 y w c).w830936 F + t * (a.w511638 y' w' c').w830936 F := by
  have h := (w332007 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  change (w819932 F.tov412880 (s • y + t • y')).w167355 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((w819932 F.tov412880 y).w167355 a.T w + c) + t * ((w819932 F.tov412880 y').w167355 a.T w' + c')
  linarith

theorem w581839 (a : w930260) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.w511638 y w c = a.w511638 y' w' c' := by
  subst hy hw hc; rfl

theorem w703572 (s t : ℝ) : (!₂[0, s] : v297605) + !₂[0, t] = !₂[0, s + t] := by
  ext i; fin_cases i <;> simp

theorem w738390 (s t : ℝ) : s • (!₂[0, t] : v297605) = !₂[0, s * t] := by
  ext i; fin_cases i <;> simp

theorem w744290 : (!₂[0, 0] : v297605) = 0 := by
  ext i; fin_cases i <;> simp

theorem w749166 {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : v297605)‖ = s := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hs]

def v970709 (s : ℝ) (t u : v879065 A) : w930260 := v796793 s t u fun β α => w344779 (β = α)

theorem w377601 (s : ℝ) (t u : v879065 A) :
    (v908891 s t u).w830936 F + s * Real.log (Fintype.card A) = (v970709 s t u).w830936 F := by
  simp only [v908891, w930260.w221883, neg_add_cancel_right]; rfl

theorem w541174 (s : ℝ) (t u : v879065 A) (z) :
    (v970709 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  simp only [v970709, v796793, mul_assoc]
  exact sum_congr rfl fun β _ => w902014 β fun α => t.T β _ * u.T α _

theorem w308912 (ω : A) (z) : (v879065.v425603 A).T ω z = w344779 (z () = ω) := by
  rfl

theorem w004285 (z) : (v879065.v425603 A).v764731 z = 0 := by
  simp [v879065.v764731, v879065.v425603]

theorem w854155 [Nonempty A] : ∃ ω, (v879065.v425603 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  exact ⟨ω, Function.ne_iff.2 ⟨fun _ => ω, show w344779 (ω = ω) ≠ 0 by simp [w344779]⟩⟩

def w386586 (s : ℝ) (u : v879065 A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (v970709 s (v879065.v425603 A) u).X v :=
  Sum.rec (fun _ => ω) x

theorem w030558 (s : ℝ) (u : v879065 A) (ω x) : (v970709 s (v879065.v425603 A) u).T (w386586 s u ω x) = u.T ω x := by
  rw [w541174]
  simp only [w386586]
  exact w902014 ω fun ω' => u.T ω' x

theorem w857544 (s : ℝ) (u : v879065 A) (ω x) :
    (v970709 s (v879065.v425603 A) u).v764731 (w386586 s u ω x) = u.v764731 x := by
  exact (w008458 s _ u _ (w386586 s u ω x)).trans
    ((congrArg (· + _) (w004285 _)).trans (zero_add _))

theorem w023125 (s : ℝ) {u : v879065 A} (hu : ∃ ω, u.T ω ≠ 0) : (v970709 s (v879065.v425603 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨w386586 s u ω x, by rwa [w030558]⟩

section w412903
variable (s : ℝ) (u : v879065 A) (m : ℕ)

def w412903 : w930260 := w190916.v361912 fun _ : Fin m => v970709 s (v879065.v425603 A) u

variable {m} in
def w411066 (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (w412903 s u m).X v :=
  fun p => w386586 s u (ω p.1) (x p.1) p.2

theorem w401998 (ω x) : (w412903 s u m).T (w411066 s u ω x) = ∏ p, u.T (ω p) (x p) := by
  show ∏ p, (v970709 s (v879065.v425603 A) u).T (w386586 s u (ω p) (x p)) = _
  exact prod_congr rfl fun p _ => w030558 s u (ω p) (x p)

theorem w649617 (ω x) : (w412903 s u m).v764731 (w411066 s u ω x) = ∑ p, u.v764731 (x p) := by
  exact (w190916.w856518 _ (w411066 s u ω x)).trans
    (sum_congr rfl fun p _ => w857544 s u (ω p) (x p))

variable {u}
theorem w371774 (hu : ∃ ω, u.T ω ≠ 0) : (w412903 s u m).T ≠ 0 := by
  exact w190916.v666559 fun _ => w023125 s hu

theorem w583631 (hu : ∃ ω, u.T ω ≠ 0) : (w412903 s u m).w830936 F = m * (v970709 s (v879065.v425603 A) u).w830936 F := by
  unfold w412903
  rw [w190916.w569598 F _ fun _ => w023125 s hu, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
end w412903

theorem w999278 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (v970709 s (v879065.v425603 A) (v879065.v425603 A)).w830936 F = s * Real.log (Fintype.card A) := by
  have h := w465424 F (A := A) hs 1
  unfold w930260.ex at h
  split_ifs at h with hT
  · norm_num at h
  rw [div_one, Real.exp_eq_one_iff] at h
  rw [← w377601, h, zero_add]

end w357961.v174784.w034888
