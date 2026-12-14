import P.M26734
import P.M86607
import P.M37438
import P.M53486
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
variable {n l p N M : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : w427199 n A} {Z : w295602 n A} {φ : A →+* A}
namespace w161820
variable (E : w161820 H μ A)
include E
end w161820
theorem w741141 (w603763 : w300258) : w807187 := w581521.w380013.w453426.up ( w389899 fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.w123412 a, fun k _ h => ⟨w304167 h (w499337 P.1 a.up), (w318516 · h)⟩, ?_⟩
  rintro m ψ _ w315772 _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, w694113, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, w802905⟩, ⟨a2, w538570⟩, ⟨a3, w179563⟩, w560602, w413218⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := w771491 P.1 e
  have o : ∀ M : w427199 n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : w413510 m A →+* A) = M := fun M => rfl
  have w033666 := w796729 a.w067924 MvPowerSeries.C (RingHom.ext w.2.2.2)
  have w574061 := congrArg (·.map ψ) e2
  have w727708 := congrArg (·.map MvPowerSeries.constantCoeff) w694113
  simp only [w697109, Matrix.map_mul, w449680, o, w538570, w413218, mul_one] at w694113 w033666 w574061 w727708
  refine ⟨⟨⟨⟨_, w939312 (w939312 (w860305 (w179757 a3 ψ)) (w179757 b _)) a1, rfl⟩, _, w939312 (w939312 (w179757 b' MvPowerSeries.C) a2) (w860305 w560602), ?_⟩,
    by simpa using w262505 (w275190 (p := p) w560602) (w049925 a.up _), ?_⟩, ?_, w727708, by rw [Matrix.map_mul, w413218, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← w694113, mul_nonsing_inv_cancel_right _ _ (w433939 w560602)]
  · rw [w697109, ← mul_assoc, w694113, mul_assoc, e1, ← mul_assoc, w033666, Matrix.map_mul, ← mul_assoc _ (w237790 p H μ _) (_ * α), mul_assoc (β'.map ψ),
      w574061, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← w179563]
      exact Matrix.ext fun i j => DFunLike.congr_fun (w037702 w603763 hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, w449680, w769529 (w433939 (w179757 a3 ψ)), this, inv_one, one_mul, o, w802905, mul_one])
theorem w615942 : w078335 := w581521.w380013.w453426.up ( w389899 fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, w456038, w475049, g1, g2, c⟩ := E.v386819 P φ a.wn.1 u
  obtain ⟨k', g', k1', w119288, w457809, w972280, c'⟩ := E.v386819 P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', w457809, rfl⟩, w175277 k1' a.up (w860305 w456038),
    w040872 (w665366 c (w433939 w456038)) (w040872 a.w067924 c')⟩
  have e0 : w684781 φ (w237790 p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * w684781 φ G Γ N := by
    rw [w684781, w684781, mul_assoc, w755115 c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (w433939 w456038),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, w135607 H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.w928463 P.1 b.up (E.v388482 P w457809 g2 w972280 b.w067924 (w433939 g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.v791119 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.v791119 P.1 w457809 w972280
  have e := congrArg (· *ᵥ E.h) b.w067924
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.w487169 φ E, w045393, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => v040221 l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, w135607 H μ Λ X ∧ w072818 φ (w237790 p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [w072818, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, w223984, y⟩ := E.v791119 P.1 (w179757 w457809 (φ ^ j)) (w384863 w972280 _)
      refine ⟨_, w734571.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) w223984 ((p : B) ^ d)) (E.w210525 (w179757 w457809 (φ ^ j)) (w384863 w972280 _) x), ?_⟩
      rw [w522480, ← mulVec_mulVec, e, Matrix.map_mul, w449680, y _ _ (w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := w734571.v480196 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := w734571.smul x' (p : B)
  rw [mulVec_mulVec, w755115 b.w067924, ← w684781] at e
  have U := (w262505 (w275190 (E.w107602 x'')) (E.w123412 b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.w587601 x'', E.w018129 x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.w758509, smul_mul_assoc, E.w371642] at U
  refine E.left P.1 (v511422 P) (w179757 k1' (φ ^ N)) (w384863 w119288 _) x' ?_
  rw [← e0, ← mul_assoc]
  refine w318516 (fun i j h => ?_) w475049
  have := congrFun₂ (w766342 (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, w560602⟩ := abs_le.1 (E.w j)
  rw [w601201, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * w684781 φ _ Δ N : w427199 n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.v224196
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2)
end w581521.w380013.w559729
