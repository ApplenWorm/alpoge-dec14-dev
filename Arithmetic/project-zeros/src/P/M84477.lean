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
  simp only [v879065.v563462, v879065.up, mul_add]
  rfl

theorem w644428 (t : ℝ) : (v879065.v425603 A).v563462 t = v879065.v425603 A := by
  simp only [v879065.v425603, v879065.v563462, smul_zero, mul_zero]

theorem w551072 : (v879065.v425603 A).w570589 = 0 := by
  simp only [v879065.w570589, v879065.v425603, norm_zero, ciSup_const]

theorem w369246 {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, v879065 (B p)) (c : P → ℝ) :
    (v879065.v361912 fun p => (e p).up (c p)) = (v879065.v361912 e).up (∑ p, c p) := by
  simp only [v879065.v361912, v879065.up, sum_add_distrib]
  rfl

theorem w854155 [Nonempty A] : ∃ ω, (v879065.v425603 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [v879065.v425603, ite_true] at this
    exact this⟩

theorem w088745 (s : ℝ) {u : v879065 A} (hu : ∃ ω, u.T ω ≠ 0) :
    (v908891 s (v879065.v425603 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  simp only [v908891, v796793, w930260.up, v879065.v425603] at this
  classical
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  exact hx this

theorem w575474 (s t : ℝ) (τ u : v879065 A) :
    v908891 (t * s) (τ.v563462 t) (u.v563462 t) = (v908891 s τ u).v563462 t := by
  unfold v908891 v796793 w930260.up w930260.v563462 w930260.w511638 v879065.v563462
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem w468552 (hF : F.w735106) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : v879065 A) :
    (v908891 (t * s) (τ.v563462 t) (u.v563462 t)).w830936 F = t * (v908891 s τ u).w830936 F := by
  rw [w575474, w930260.w535829 F hF _ ht]

theorem w941903 (s c : ℝ) (τ u : v879065 A) :
    (v908891 s (τ.up c) u).w830936 F = (v908891 s τ u).w830936 F + c := by
  rw [← w930260.w221883]
  congr 1
  unfold v908891 v796793 w930260.up v879065.up
  congr 1
  dsimp only
  ring

theorem w242115 (hF : F.w735106) {t : ℝ} (ht : 0 ≤ t) (τ : v879065 A) :
    (τ.v563462 t).w464261 F = t * τ.w464261 F := by
  simpa only [v879065.w464261, mul_zero, w644428] using w468552 F hF 0 ht τ (v879065.v425603 A)

theorem w822542 (c : ℝ) (τ : v879065 A) : (τ.up c).w464261 F = τ.w464261 F + c :=
  w941903 F 0 c τ (v879065.v425603 A)

theorem w623490 {a : w930260} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.w830936 F / G) :=
  w930260.w668142 F G h

theorem w121034 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (v908891 s (v879065.v425603 A) (v879065.v425603 A)).w830936 F = 0 := by
  have h := w465424 (A := A) F hs 1
  rwa [w623490 F (w088745 s (w854155 (A := A))), Real.exp_eq_one_iff, div_one] at h

theorem w503222 (s : ℝ) {τ u : v879065 A} (h : (v908891 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (v908891 0 τ (v879065.v425603 A)).T ≠ 0) :
    (v908891 s τ u).w830936 F ≤ (v908891 s (v879065.v425603 A) u).w830936 F + τ.w464261 F := by
  refine (w930260.w671985.w015842 F (w485205 s τ u) h).trans_eq ?_
  rw [w930260.w498572 F (b := (v908891 0 τ _).shift !₂[0, s]) (w088745 s hu) hτ,
    w930260.w006697 F _ hτ]
  rfl

private theorem w222868 (a : w930260) (h0 : a.T ≠ 0) (y y' : a.V → v297605) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.w511638 (s • y + t • y') (s • w + t • w') (s * c + t * c')).w830936 F ≤
      s * (a.w511638 y w c).w830936 F + t * (a.w511638 y' w' c').w830936 F := by
  have := (w332007 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  show (w819932 F.tov412880 (s • y + t • y')).w167355 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((w819932 F.tov412880 y).w167355 a.T w + c) + t * ((w819932 F.tov412880 y').w167355 a.T w' + c')
  linarith

private theorem w581839 (a : w930260) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.w511638 y w c = a.w511638 y' w' c' := by
  subst hy hw hc
  rfl

theorem w853545 {τ u : v879065 A} (h : (v908891 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (v908891 ((1 - θ) * s + θ * s') τ (u.v563462 ((1 - θ) * a + θ * a'))).w830936 F ≤
      (1 - θ) * (v908891 s τ (u.v563462 a)).w830936 F + θ * (v908891 s' τ (u.v563462 a')).w830936 F := by
  refine (congrArg (w930260.w830936 F) ?_).trans_le <| w222868 F (v908891 0 τ u) h
    (v908891 s τ (u.v563462 a)).y (v908891 s' τ (u.v563462 a')).y (v908891 s τ (u.v563462 a)).wt
    (v908891 s' τ (u.v563462 a')).wt (v908891 s τ (u.v563462 a)).w579066 (v908891 s' τ (u.v563462 a')).w579066
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine w581839 (v908891 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [v908891, v796793, w930260.up, v879065.v563462]
    ring

end w357961.v174784.w740556
