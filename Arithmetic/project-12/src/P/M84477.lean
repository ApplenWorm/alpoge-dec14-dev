module

public import P.M99404

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w740556

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem w429633 (e : v879065 A) (a b : ℝ) : (e.v563462 a).v563462 b = e.v563462 (b * a) := by
  simp only [v879065.v563462, smul_smul, mul_assoc]

omit [Fintype A] in
theorem w972818 (e : v879065 A) : e.up 0 = e := by
  simp only [v879065.up, add_zero]

omit [Fintype A] in
theorem w798042 (e : v879065 A) (c t : ℝ) : (e.up c).v563462 t = (e.v563462 t).up (t * c) := by
  simp only [v879065.up, v879065.v563462, mul_add]
  rfl

theorem w644428 (t : ℝ) : (v879065.v425603 A).v563462 t = v879065.v425603 A := by
  simp only [v879065.v425603, v879065.v563462, smul_zero, mul_zero]

theorem w551072 : (v879065.v425603 A).w570589 = 0 := by
  simp [v879065.v425603, v879065.w570589]

theorem w369246 {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, v879065 (B p)) (c : P → ℝ) :
    (v879065.v361912 fun p => (e p).up (c p)) = (v879065.v361912 e).up (∑ p, c p) := by
  simp only [v879065.v361912, v879065.up, sum_add_distrib]
  rfl

theorem w854155 [Nonempty A] : ∃ ω, (v879065.v425603 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (v879065.v425603 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [v879065.v425603] at h1

theorem w088745 (s : ℝ) {u : v879065 A} (hu : ∃ ω, u.T ω ≠ 0) : (v908891 s (v879065.v425603 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (v908891 s (v879065.v425603 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [v908891, v796793, w930260.up, v879065.v425603, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem w575474 (s t : ℝ) (τ u : v879065 A) : v908891 (t * s) (τ.v563462 t) (u.v563462 t) = (v908891 s τ u).v563462 t := by
  simp only [v908891, v796793, w930260.up, w930260.v563462, w930260.w511638, v879065.v563462]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem w468552 (hF : F.w735106) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : v879065 A) :
    (v908891 (t * s) (τ.v563462 t) (u.v563462 t)).w830936 F = t * (v908891 s τ u).w830936 F := by
  rw [w575474, w930260.w535829 F hF _ ht]

theorem w941903 (s c : ℝ) (τ u : v879065 A) : (v908891 s (τ.up c) u).w830936 F = (v908891 s τ u).w830936 F + c := by
  rw [← w930260.w221883]
  congr 1
  simp only [v908891, v796793, w930260.up, v879065.up]
  congr 1
  ring

theorem w242115 (hF : F.w735106) {t : ℝ} (ht : 0 ≤ t) (τ : v879065 A) : (τ.v563462 t).w464261 F = t * τ.w464261 F := by
  have h := w468552 F hF 0 ht τ (v879065.v425603 A)
  rwa [mul_zero, w644428] at h

theorem w822542 (c : ℝ) (τ : v879065 A) : (τ.up c).w464261 F = τ.w464261 F + c := w941903 F 0 c τ _

theorem w623490 {a : w930260} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.w830936 F / G) := by simp [w930260.ex, h]

theorem w121034 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (v908891 s (v879065.v425603 A) (v879065.v425603 A)).w830936 F = 0 := by
  have h := w465424 (A := A) F hs 1
  rwa [w623490 F (w088745 s w854155), div_one, Real.exp_eq_one_iff] at h

theorem w503222 (s : ℝ) {τ u : v879065 A} (h : (v908891 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (v908891 0 τ (v879065.v425603 A)).T ≠ 0) :
    (v908891 s τ u).w830936 F ≤ (v908891 s (v879065.v425603 A) u).w830936 F + τ.w464261 F := by
  have cut := w930260.w671985.w015842 F (w485205 s τ u) h
  rwa [w930260.w498572 F (w088745 s hu) (by exact hτ), w930260.w006697 F _ hτ] at cut

theorem w836250 (a : w930260) (h : a.T ≠ 0) (y y' : a.V → v297605) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.w511638 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).w830936 F ≤
      (1 - θ) * (a.w511638 y w c).w830936 F + θ * (a.w511638 y' w' c').w830936 F := by
  have key := w930260.w289403 F a y y' w w' c c' hθ one_pos
  rw [w623490 F (by exact h), w623490 F (by exact h), w623490 F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem w853545 {τ u : v879065 A} (h : (v908891 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (v908891 ((1 - θ) * s + θ * s') τ (u.v563462 ((1 - θ) * a + θ * a'))).w830936 F ≤
      (1 - θ) * (v908891 s τ (u.v563462 a)).w830936 F + θ * (v908891 s' τ (u.v563462 a')).w830936 F := by
  refine le_of_eq_of_le ?_ (w836250 F (v908891 0 τ u) h (v908891 s τ (u.v563462 a)).y (v908891 s' τ (u.v563462 a')).y
    (v908891 s τ (u.v563462 a)).wt (v908891 s' τ (u.v563462 a')).wt (v908891 s τ (u.v563462 a)).w579066 (v908891 s' τ (u.v563462 a')).w579066 hθ)
  congr 1
  simp only [v908891, v796793, w930260.up, w930260.w511638, v879065.v563462]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end w357961.v174784.w740556
