import P.M16494
import P.M22267

open w403962.w864268 w403962.v724242 w403962.v050459 w403962.v227629 w403962.w732699
    w403962.w814108
namespace w595962

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem w202749.w130022 (h : w202749 (8 * g) M C) (hM : M ≠ 0) (w376869 : 8 ∣ M)
    (hB : ∀ n ≤ w422190 (g + M + d), C n ≤ B) :
    w401219 g M d (w422190 (g + M + d)) (w422190 (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : w456366 →+* ℂ, e.comp (algebraMap K w456366) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w456366 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w456366 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨_, _, X, ρ, k⟩ :=
    w552837.w799215 (g := w752377 A) (w552837.w209709 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, w094868, w158059, w204797⟩ :=
    w552837.w715895 (n := Fin (8 * w752377 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    w552837.w376594 k z.sg z₂ z₃ w158059 w094868 w204797 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, w739387⟩ :=
    w459748 (n := w752377 A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) w376869 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) w739387⟩

theorem w202749.w653840 (h : w202749 g M C) (hM : M ≠ 0) (w376869 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ w422190 (g + M + d + m), C n ≤ B) :
    w491250 g M d m (w422190 (g + M + d + m)) (w422190 (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x w976298 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    w552837.w609087 (A := w552837.w209709 A) (g := w752377 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN hm ker exp
  obtain ⟨L, _, y, e, deg, w739387⟩ :=
    w459748 (n := w752377 A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) w376869 good (b.w554820 hm q) (by omega) hm (by
      omega) fun _ => b.w472529 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) w739387⟩

attribute [local irreducible] Computable w422190 w971160 w598664 in
theorem w761112 {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (w582285 e C) := by
  have hM := w388391 he
  have hP : Computable fun x : ℕ × ℕ => w422190 x.2 := w020505.comp .snd
  have hB : Computable₂ (w863905 e C) :=
    w470174.w760388 hP (w470174.w912365 hP
    (w470174.w233243 (w470174.w223731
    (w470174.w580405 (Computable.succ.comp hP)) (h := fun x n =>
      w971160 e C x.1 n)
      ((w458866 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact w470174.w760388 (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by
    fun_prop))

end w595962
