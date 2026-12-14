import P.M88378
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n : Type} {D : ℕ} {α β : Matrix m n ℚ}
theorem w039603 : w962158 D α ↔ 0 < D ∧ ∀ i j, ∃ z : ℤ, (z : ℚ) = D * α i j :=
  ⟨fun ⟨a, A, e⟩ => ⟨a, fun i j => ⟨A i j, congrFun (congrFun e i) j⟩⟩, fun ⟨a, h⟩ => by
    choose A e using h
    exact ⟨a, of A, Matrix.ext e⟩⟩
theorem w962158.v480196 (h : w962158 D α) : w962158 D (-α) := w039603.2 ⟨h.1, fun i j => ((w039603.1 h).2 i j).elim fun z e =>
  ⟨-z, by simp [e]⟩⟩
theorem w962158.v159054 (h : w962158 D α) : w962158 D αᵀ := w039603.2 ⟨h.1, fun i j => (w039603.1 h).2 j i⟩
theorem w962158.v121055 (h : w962158 D α) (h' : w962158 D β) : w962158 D (α - β) := w039603.2 ⟨h.1, fun i j => ((w039603.1 h).2 i j).elim fun z e =>
  ((w039603.1 h').2 i j).elim fun z' e' => ⟨z - z', by simp [e, e', mul_sub]⟩⟩
theorem w962158.v964276 (h : w962158 D α) {q : ℕ} (q0 : 0 < q) : w962158 (q * D) ((q : ℚ)⁻¹ • α) :=
  ⟨Nat.mul_pos q0 h.1, h.2.imp fun A e => by
    rw [e, smul_smul, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 q0.ne'), one_mul]⟩
theorem w962158.v375454 (h : w962158 D α) {D' : ℕ} (p : 0 < D') (d : D ∣ D') : w962158 D' α := by
  obtain ⟨c, rfl⟩ := d
  exact h.up (Nat.pos_of_mul_pos_left p)
theorem w822609 (h : 0 < D) : w962158 D (0 : Matrix m n ℚ) := w039603.2 ⟨h, fun _ _ => ⟨0, by simp⟩⟩
theorem w799544 [DecidableEq n] (h : 0 < D) : w962158 D (1 : Matrix n n ℚ) :=
  w039603.2 ⟨h, fun i j => ⟨if i = j then D else 0, by simp [one_apply]⟩⟩
end
theorem w525565 : w962158 1 (J (Fin g) ℚ) := map_J (Fin g) (Int.castRingHom ℚ) ▸ w962158.int _
theorem w407195 {D : ℕ} {γ : v460876 g ℚ} {b : w228282.w772616 g r ℚ} {c : w599178 r ℚ} (h1 : w962158 D γ) (h2 : w962158 D b) (h3 : w962158 D c) :
    w962158 (2 * D * D) (v453658 γ b c) := by
  have p : 0 < 2 * D * D := by have := h1.1; positivity
  have a1 := (w039603.1 (h1.v375454 p (dvd_mul_left _ _))).2
  have a2 := (w039603.1 (h2.v375454 p (dvd_mul_left _ _))).2
  have a3 := (w039603.1 (((h2.v159054.mul w525565).mul h1).v480196.v375454 p ⟨2, by ring⟩)).2
  have w560602 := (w039603.1 ((h3.v375454 p (dvd_mul_left _ _)).v121055 ((((h2.v159054.mul w525565).mul h2).v964276 two_pos).v375454 p ⟨1, by ring⟩))).2
  have w531508 := (w039603.1 (w799544 (n := Fin r) p)).2
  refine w039603.2 ⟨p, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective x
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective y
  rw [v453658, w001122]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [a1 x y, ⟨0, by simp⟩, a2 x y, a3 x y, w531508 x y, w560602 x y, ⟨0, by simp⟩, ⟨0, by simp⟩, w531508 x y]

section
variable (E : Ext) {γ : v460876 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : w228282.w772616 g r ℚ) {c : w599178 r ℚ} (hc : c.IsSymm)
include E hγ hc
theorem w679962 : v879467 (v453658 γ b c) := (((E.w222759.2.1 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, c, hc, rfl⟩
theorem w828416 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : w913766 (v453658 γ b c) T ∈ w982834 g r ∧
    v918804 (w913766 (v453658 γ b c) T) = w913766 γ (v918804 T) ∧ w340883 (w913766 (v453658 γ b c) T) = toR γ * w340883 T + w343542 b ∧
    w833695 (w913766 (v453658 γ b c) T) = w833695 T + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T)) := by
  obtain ⟨m1, -, w894543, -⟩ := E.w222759
  obtain ⟨e, s, -⟩ := (w894543 g r).1 T hT
  have x := ((w894543 g r).2.1 (v918804 T) hT.2 (w340883 T) _ s).2.2.2.2 γ hγ b c hc
  rw [e] at x
  obtain ⟨a1, a2, a3, w560602, -⟩ := (w894543 g r).2.1 _ (((E.fr.hL2 g).2.2.2 γ hγ).2 (v918804 T) hT.2).1 (toR γ * w340883 T + w343542 b) _
    (s.add (((hc.map (Rat.cast : ℚ → ℝ)).add (((m1 g r).1 ℝ 0 0 0 0 0 (w343542 b) (toR γ * w340883 T) 0 0).2.2.2.1.smul
      (2 : ℝ)⁻¹)).map ofReal))
  rw [x]
  exact ⟨a1, a2, a3, w560602⟩
theorem w580742 (t : ℚ) {a : v460876 g ℚ} (ha : w238469 a) (v : w228282.w772616 g r ℚ) (S : w599178 r ℚ) :
    v453658 γ b c * v602622 t a v S * (v453658 γ b c)⁻¹ = v602622 t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
      (S + w601501 b (γ * v) - (2 : ℚ)⁻¹ • w601501 b (γ * a * γ⁻¹ * b) + (2 * t) • c) := by
  rw [(((E.w222759.2.1 g r).1 ℚ).2.2 γ hγ b c).2.2 t a v S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (w679962 E hγ b hc).1)]
end
end w228282.w580425
