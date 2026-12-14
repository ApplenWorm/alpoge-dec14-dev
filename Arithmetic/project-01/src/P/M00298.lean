import P.M69118
import P.M33226

namespace w595962

open w814108 NumberField Module w217432 w357067 w357067.w664428 w892023

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem w202749.w130022 (h : w202749 (8 * g) M C) (hM : M ≠ 0) (w376869 : 8 ∣ M)
    (hB : ∀ n ≤ w422190 (g + M + d), C n ≤ B) :
    w401219 g M d (w422190 (g + M + d)) (w422190 (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, ρ, k⟩ := w043553 (g := w807688.dim A) (w321856 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, w094868, w158059, w204797⟩ := w188078 (n := Fin (8 * w807688.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := w206168 k z.sg z₂ z₃ w158059 w094868 w204797 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, w739387⟩ := w360514 (n := w807688.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) w376869 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) w739387⟩

theorem w202749.w653840 (h : w202749 g M C) (hM : M ≠ 0) (w376869 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ w422190 (g + M + d + m), C n ≤ B) :
    w491250 g M d m (w422190 (g + M + d + m)) (w422190 (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x w976298 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN hm ker exp
  obtain ⟨L, _, y, e, deg, w739387⟩ := w360514 (n := w807688.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) w376869 good (b.v482476 hm q) (by omega) hm (by omega) fun _ => b.w384715 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) w739387⟩

def w863905 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  w422190 n + w422190 n * ((List.range (w422190 n + 1)).map (w971160 e C g)).sum

def w582285 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  w863905 e C (8 * x.1) (x.1 + w598664 e (8 * x.1) + x.2.1) +
    w863905 e C x.1 (x.1 + w598664 e x.1 + x.2.1 + x.2.2)

theorem w879058 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w313156.w299671 e C) :
    w523715.v849713 (w582285 e C) :=
  have h := w079816 h
  w523715.w873863
    (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ => (h (8 * g)).2.2.w130022 (h _).1 (h _).2.1 fun _ => w312143 _⟩)
    fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk => (h g).2.2.w653840 (h g).1 (h g).2.1 hk fun _ => w312143 _⟩

attribute [local irreducible] Computable w422190 w971160 w598664 in
theorem w761112 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (w582285 e C) := by
  have hM := w388391 he
  have hP : Computable fun x : ℕ × ℕ => w422190 x.2 := w020505.comp .snd
  have hB : Computable₂ (w863905 e C) := w823596.w686899.add hP (w823596.w686899.mul hP (w823596.w686899.w980339 (w823596.w686899.map
    (w823596.w686899.v377363 (Computable.succ.comp hP)) (h := fun x n => w971160 e C x.1 n)
      ((w458866 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact w823596.w686899.add (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by fun_prop))

end w595962
