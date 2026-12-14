module
public import P.M54745

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

variable {A : v746865}
abbrev w634286 (A : v746865) (y : Fin 3 → A.M.F) : A.M.F := v754111 A.mass (w447294 ℚ) y (0, 1)
abbrev w958327 (A : v746865) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  v568159 (K := AlgebraicClosure (ZMod P)) P (w447294 _) w (0 : AlgebraicClosure (ZMod P))
def w367527 (d : v622112 A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

private theorem w470379 {y : Fin 3 → A.M.F} {ρ : ℕ} (hρ : ∀ v, w904492.w327685 (y v) ρ) :
    ∃ D : w904492.v999155 A.M 3, (∀ v, D.g v = w904492.w004295 (w447294 ℚ v)) ∧ D.z = y ∧ D.R = (fun _ => ρ) ∧
      w634286 A y = (D.h A.mass).v892529 (0, 1) := by
  obtain ⟨D, hg, hz, hR⟩ := w662444 (M := A.M) (w692289 (K := ℚ)) (ρ := fun _ => ρ) hρ
  exact ⟨D, hg, hz, hR, hz ▸ w942439 A.mass D hg (w910310 ℚ)⟩

theorem w871479 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.w152852 (y v))
    (hρ : ∀ v, w904492.w327685 (y v) ρ) :
    A.w152852 (w634286 A y) ∧ w904492.w327685 (w634286 A y) (3 * ρ) ∧ d.D (w634286 A y) ≤ w367527 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ w367527 d C y ρ) ∧
      ∀ P, dist (A.w420401 P (w634286 A y)) (w958327 A P fun v => A.w420401 P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, hz, hR, fib⟩ := w470379 hρ
  obtain ⟨E, rfl, w101753, hH⟩ : ∃ E : v746865.w494126 A 3, E.tov999155 = D ∧ E.w858857 = w211627 ∧ E.H = 1 :=
    ⟨⟨D, w211627, fun v => (hg v).trans (w257241 ℚ v), w869711, hz ▸ hf, 1,
      fun v => by simpa using w526974 v⟩, rfl, rfl, rfl⟩
  have w492462 : E.w492462 = 3 * ρ := by simp [w904492.v999155.w492462, hR]
  have bound : d.w387067 C E (0, 1) = w367527 d C y ρ := by
    simp only [v622112.w387067, w367527, ht, w492462, hH, hz]
    norm_num
  obtain ⟨fin, hD, err, w819585, errs, red⟩ := hA.node E (0, 1) isCoprime_one_right
  refine ⟨fib ▸ fin, ?_, fib ▸ bound ▸ hD, err, w819585, fun s => bound ▸ errs s, fun P => ?_⟩
  · rw [fib, ← w492462]
    exact E.w093978 (by simp)
  obtain ⟨E', hg', hz', hR'⟩ := w662444 (K := AlgebraicClosure (ZMod P)) (M := (A.res P).M)
    (w692289) (ρ := fun _ => ρ) fun v => v746865.w267651 P (hρ v)
  have isRed : E.w540751 P E' :=
    ⟨fun v => by rw [hg', w101753, w257241], fun v => by rw [hz', hz], hR'.trans hR.symm⟩
  have w822533 : w958327 A P (fun v => A.w420401 P (y v)) = (E'.h (A.res P).mass).v892529 (0, 1) := by
    rw [w958327, w458405 (A.res P).mass P w692289 (fun v => ⟨ρ, v746865.w267651 P (hρ v)⟩),
      ← hz']
    exact w942439 (A.res P).mass E' hg' (w904492.w420380 _) |>.trans (by simp [w904492.v749107])
  have := red P E' isRed
  simp only [w492462, v385319, Int.cast_zero, Int.cast_one] at this
  rw [fib, w822533]
  exact this.trans_eq (by push_cast; ring)

theorem w179127 {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, w904492.w327685 (y v) ρ) (hf : ∀ v, w904492.w327685 (f v) ρ)
    {I I' : Finset v642603} (hI' : Disjoint I I')
    (w961203 : ∀ v a, v747052.v968609 (w127576 w142571.v818032 A.F I) Unit ((y v).step a))
    (wf : ∀ v a, v747052.v968609 (w127576 w142571.v818032 A.F I') Unit ((f v).step a)) :
    w634286 A (fun v => y v ⊞₂ f v) = w634286 A y ⊞₂ w634286 A f := by
  obtain ⟨E, hg, hz, -, e⟩ := w470379 hy
  obtain ⟨E', hg', hz', -, e'⟩ := w470379 hf
  obtain ⟨E'', w988809, w489167, -, e''⟩ := w470379 fun v => (hy v).box (hf v)
  rw [e, e', e'']
  exact A.w379865 E E' E'' I I' hI' (hz ▸ w961203) (hz' ▸ wf)
    ⟨funext fun v => (hg' v).trans (hg v).symm, funext fun v => (w988809 v).trans (hg v).symm⟩
    (fun v => by rw [hz, hz', w489167]) _ (w910310 ℚ)

theorem w484754 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, w904492.w327685 (f v) ρ) (u : A.M.F) :
    ∑ v, w903466.w530770 (f v) u ≤ w903466.w530770 (w634286 A f) u := by
  obtain ⟨D, -, hz, -, e⟩ := w470379 hf
  rw [e, ← hz]
  exact w904492.v585129 D _ (w910310 ℚ) u

end w357961.w075803
