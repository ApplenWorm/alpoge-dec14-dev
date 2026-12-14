import P.M16914
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w508236
open Matrix NumberField w753068
open L (w954675)
open w926680 (w871141)
theorem w003496 [w399838.T.Sc] (w164072 : w581521.w608183.T.w815190) (w770129 : w374916) : w581521.w608183.T.w676976 := by
  intro c c₁
  obtain ⟨K, w164072⟩ := w164072 (c * c₁)
  refine ⟨0, fun C C' _ => ⟨(c₁ + 3 * K) * c₁, fun D D' i q s τ q₁ κ N h => ?_⟩⟩
  have := v460242 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := w254877 κ.b s.w451517.1.fa.2.2.1
  have z := w337609 s w770129
  have g : ∀ d ∈ Q κ.D₁, w954675 κ.D₁.L (w871141 d.1) ∧ κ.b.J * κ.b.J' * w871141 d.1 = w871141 d.1 * (κ.b.J * κ.b.J') := fun d m =>
    (w421579.w306240.1 (w421579.w498036 (Rat.castHom ℂ) m.1)).imp id fun h => h _ p.d
  have u : ∀ d d' : w476069 κ.D₁.n, w871141 (d * d').1 = w871141 d.1 * w871141 d'.1 := fun d d' => w471523 (Rat.castHom ℂ) d.1 d'.1
  have o : ∀ d : w476069 κ.D₁.n, w871141 d.1 * w871141 d⁻¹.1 = 1 := fun d => by rw [← u, mul_inv_cancel]; exact w387720 (Rat.castHom ℂ)
  refine (w361913 (fun A (φ : Fin s.R'.m → Fin s.R'.m) => ∀ k, ∃ c : ℂ, A *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z (φ k))
    (fun A k => A *ᵥ s.R'.z k) (w164072 _ (N * N) ((IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul s.w022064.2.2 κ.num.2.2.1)) (mul_pos h h)) ?_ ?_ ?_).trans (Nat.cast_le.2 ?_)
  · rintro _ ⟨d, m, -, a, rfl⟩
    have : ∀ k, ∃ j, ∃ c : ℂ, (w871141 d⁻¹.1 * κ.b.J * i.e) *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z j := fun k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      obtain w | w := z.2 k <;> rw [w]
      exacts [w427780 s.R' p (g _ (inv_mem m)).1 (mul_eq_one_comm.1 (o d)) (g _ (inv_mem m)).2 a k w, ⟨k, 0, by simp⟩]
    exact Classical.skolem.1 this
  · rintro _ ⟨d, m, ⟨-, -, _, B, -, hB⟩, -, rfl⟩ _ ⟨d', m', ⟨-, -, A, _, hA, -⟩, -, rfl⟩ φ a a' k
    obtain ⟨x, a⟩ := a k
    obtain ⟨x', a'⟩ := a' k
    simp only [← mulVec_mulVec] at a a' ⊢
    by_cases w579066 : κ.b.J *ᵥ i.e *ᵥ s.R'.z k = 0
    · exact ⟨1, ⟨one_mem _, (isIntegral_natCast _).mul isIntegral_one, fun σ => by rw [map_one, norm_one]⟩, by
        rw [w579066, mulVec_zero, mulVec_zero, smul_zero]⟩
    have w := (z.2 k).resolve_right fun w => w579066 (by rw [w, mulVec_zero])
    rw [w] at a a' w579066 ⊢
    have n0 : ∀ (d : w476069 κ.D₁.n) (x : ℂ), w871141 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = x • κ.b.J *ᵥ s.R'.z (φ k) → x ≠ 0 := fun d x a x0 =>
      w579066 (by rw [← one_mulVec (κ.b.J *ᵥ _), ← o d, ← mulVec_mulVec, a, x0, zero_smul, mulVec_zero])
    have e : w871141 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = (x / x') • w871141 d'⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k := by
      rw [a, a', smul_smul, div_mul_cancel₀ _ (n0 _ _ a')]
    have r := s.w022064.2.1.pr k
    obtain ⟨l, hl⟩ := w217106 s.R' (s.R'.w571971 k) (w391106 ∘ s.R'.z k)
    rw [← show (s.R'.π k).map w391106 = _ from r.2.2.2.2.1, ← w828134, (s.R'.w314679 k).2.1] at hl
    refine ⟨_, w648953 (v512875 s) (H := A * B) ((w421579.v817012 (Int.castRingHom ℚ) A B).trans (show w692049.w277309 A * w692049.w277309 B = _ by
      rw [hA, hB, smul_mul_smul_comm, Units.val_mul, coe_units_inv, Nat.cast_mul])) (g _ (mul_mem m' (inv_mem m))).1 w579066
      (v308409 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 a b)) fun j =>
        (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F) (r.2.2.2.1 j)) (μ := l * -2)
      (mul_ne_zero (fun w702372 => (s.R'.w314679 k).1 (w421579.w296646 w391106 (by rw [← hl, w702372, zero_smul, w421579.v098781]))) (by norm_num))
      (div_ne_zero (n0 _ _ a) (n0 _ _ a')) ?_ ?_, e⟩
    · rw [w828134, w915113 w391106 κ.b.rat.1 fun z m => (s.fl.1.2 z m w391106).2, ← hl, ← w917220 p, ← w917220 p, mulVec_smul, mulVec_smul, w476996,
        smul_smul, mulVec_smul]
    · rw [u, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, o, one_mulVec]
  · rintro _ ⟨d, m, -, -, rfl⟩ _ ⟨d', m', -, -, rfl⟩ e
    have : ∀ d ∈ Q κ.D₁, ∀ a b, (w871141 d⁻¹.1 * κ.b.J) *ᵥ ad D.L ℂ a *ᵥ b =
        ad κ.D₁.L ℂ ((w871141 d⁻¹.1 * κ.b.J) *ᵥ a) *ᵥ (w871141 d⁻¹.1 * κ.b.J) *ᵥ b := fun d m a b => by
      simp only [← mulVec_mulVec, w917220 p, (g _ (inv_mem m)).1.w059037]
    exact w944792 s.R' s.w451517.2.2.1.1 z (this d m) (this d' m') (congrFun e)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact v952775 ((card s.R').trans (κ.b.w910061.2.2.1.2.1.ge.trans ((rank_le_height _).trans (Nat.le_of_add_right_le κ.num.2.1)))) h
end w581521.w608183.w508236
