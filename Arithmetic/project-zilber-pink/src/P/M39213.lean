import P.M02216
import P.M50168

set_option autoImplicit false
noncomputable section
namespace w299695.U
open w810138 MvPolynomial

theorem w688322 (w456038 : F.v575289) (w475049 : F.v952115) (w595371 : F.w738794) (w457948 : v824674) {g M : ℕ} {V : Set (w300491 g)} (lv : v080436 g M) (hV : Sub M V) :
    ∃ J : Fin (w293545 M V + 1) → w529675 g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (w293545 M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (w814753 M τ ∘ J) Q = 0) → Q = 0 := by
  classical
  have w097175 := w457948 g M _ lv.1
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  have sub : V ⊆ w499241 g := by obtain ⟨T, -, e⟩ := hV.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (w097175.ne τ₀ (sub h₀))
  obtain ⟨pr, -, -⟩ := ((w475049 _ _ _ _ _ w097175).2 c₀).1 V hV ⟨τ₀, h₀, hc⟩
  have w377185 : w293545 M V = _ := (w595371 _ _ _ _ _ w097175).2 V c₀ hV ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, -⟩ := w456038 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 w377185.le
  have mem : ∀ P, (∀ τ ∈ V, w814753 M τ c₀ ≠ 0 → aeval (F.v343061 (w814753 M) c₀ τ) P = 0) → P ∈ F.w255389 (w814753 M) c₀ V :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  clear w377185 a1
  generalize w293545 M V = w at j hj
  refine ⟨Fin.cons c₀ j, fun k Q hQ h => by_contra fun h0 => ?_⟩
  have key : ∀ z : Fin w → ℂ, aeval z (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) =
      aeval (Fin.cons 1 z : Fin (w + 1) → ℂ) Q := fun z => by
    rw [comp_aeval_apply]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have w669257 := hj (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) (mem _ fun τ a b => by
    have e := X.w835049 hQ (w814753 M τ c₀)⁻¹ (w814753 M τ ∘ (Fin.cons c₀ j : Fin (w + 1) → w529675 g M))
    rw [show aeval (w814753 M τ ∘ _) Q = 0 from h τ a, mul_zero] at e
    rw [aeval_rename, key, ← e]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [b]
    · simpa [F.v343061] using div_eq_inv_mul _ _)
  obtain ⟨x, x0, hx⟩ := X.w992329 hQ h0 0
  have e := key (Fin.tail x)
  rw [w669257, map_zero, ← x0, Fin.cons_self_tail] at e
  exact hx e.symm

theorem v255836 (fx : w409063) {g M : ℕ} {V : Set (w300491 g)} (lv : v080436 g M) (hV : Sub M V) :
    ∃ J : Fin (w293545 M V + 1) → w529675 g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (w293545 M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (w814753 M τ ∘ J) Q = 0) → Q = 0 :=
  w688322 fx.w294458 fx.w227671 fx.w602140 fx.w505413 lv hV

end w299695.U
