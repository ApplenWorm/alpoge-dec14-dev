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

theorem w871479 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.w152852 (y v))
    (hρ : ∀ v, w904492.w327685 (y v) ρ) :
    A.w152852 (w634286 A y) ∧ w904492.w327685 (w634286 A y) (3 * ρ) ∧ d.D (w634286 A y) ≤ w367527 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ w367527 d C y ρ) ∧
      ∀ P, dist (A.w420401 P (w634286 A y)) (w958327 A P fun v => A.w420401 P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := w662444 (M := A.M) w692289 (ρ := fun _ => ρ) hρ
  let E : v746865.w494126 A 3 := ⟨D, w211627, fun v => (hg v).trans (w257241 ℚ v), w869711, hf, 1, w526974⟩
  have w492462 : D.w492462 = 3 * ρ := by simp [w904492.v999155.w492462, hR]
  have e : w634286 A D.z = (D.h A.mass).v892529 (v385319 (0, 1)) := by
    rw [show v385319 (0, 1) = (0, 1) by simp [v385319]]
    exact w942439 _ D hg (w910310 ℚ)
  have eβ : d.w387067 C E (0, 1) = w367527 d C D.z ρ := by
    simp [v622112.w387067, w367527, E, w492462, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [w634286, w942439 _ D hg (w910310 ℚ), ← w492462]
    exact D.w093978 (w910310 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := w662444 (M := (A.res P).M) w692289 (ρ := fun _ => ρ)
      fun v => v746865.w267651 P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (w257241 _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (w958327 A P fun v => A.w420401 P (D.z v)) =
        (D'.h (A.res P).mass).v892529 (((0 : ℤ) : w637941 P), ((1 : ℤ) : w637941 P)) := by
      rw [Int.cast_zero, Int.cast_one, ← w942439 _ D' hg' (w910310 _), hz']
      exact w458405 (A.res P).mass P w692289 (fun v => ⟨ρ, v746865.w267651 P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.w492462 : ℝ) * _ = _
    rw [w492462]
    push_cast
    ring

theorem w179127 {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, w904492.w327685 (y v) ρ) (hf : ∀ v, w904492.w327685 (f v) ρ)
    {I I' : Finset v642603} (hI' : Disjoint I I')
    (w961203 : ∀ v a, v747052.v968609 (w127576 w142571.v818032 A.F I) Unit ((y v).step a))
    (wf : ∀ v a, v747052.v968609 (w127576 w142571.v818032 A.F I') Unit ((f v).step a)) :
    w634286 A (fun v => y v ⊞₂ f v) = w634286 A y ⊞₂ w634286 A f := by
  obtain ⟨D'', w988809, w489167, -⟩ := w662444 (M := A.M) w692289 fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := w662444 (M := A.M) w692289 (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := w662444 (M := A.M) w692289 (ρ := fun _ => ρ) hf
  rw [← w489167, w634286, w634286, w634286, w942439 _ D hg (w910310 ℚ), w942439 _ D' hg' (w910310 ℚ),
    w942439 _ D'' w988809 (w910310 ℚ)]
  exact A.w379865 D D' D'' I I' hI' w961203 wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (w988809 v).trans (hg v).symm⟩ (congrFun w489167) _ (w910310 ℚ)

theorem w484754 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, w904492.w327685 (f v) ρ) (u : A.M.F) :
    ∑ v, w903466.w530770 (f v) u ≤ w903466.w530770 (w634286 A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := w662444 (M := A.M) w692289 (ρ := fun _ => ρ) hf
  rw [w634286, w942439 _ D hg (w910310 ℚ)]
  exact w904492.v585129 D _ (w910310 ℚ) u

end w357961.w075803
