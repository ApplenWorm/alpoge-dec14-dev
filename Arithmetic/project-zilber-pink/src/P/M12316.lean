import P.M22440

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w617357
open Matrix Polynomial v747052 w926680.A
open W (w039537 w093127 w997872 Pair)
theorem w698839 : w512857 := fun _ m => ⟨0, fun D ρ ψ a z y t e X q _ R w514042 => by
  obtain ⟨p, a0, w613781⟩ := R.pair
  have hy := R.cut.2.1
  let φ := (w040329.restrictScalars ℚ).comp (w735801 (m := m))
  obtain ⟨s, P, sc, ⟨l₁, h₁⟩, s1, hs⟩ := w891608 (α := w040329 (w093127 a)) p.cm.2.2.2.1 (minpoly.monic (Algebra.IsIntegral.isIntegral a))
    ((aeval_algHom_apply φ a _).trans (by rw [minpoly.aeval, map_zero]))
  have α0 : w040329 (w093127 a) ≠ 0 := fun h => a0 (w823840 (w784795 (h.trans (map_zero φ).symm)))
  have hs' : ∀ l ∈ s, w071842 (w040329 (w093127 a)) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0 := fun l h => ⟨(hs l h).1, (hs l h).2.1, fun i0 => α0 (by
    have c0 : l.re ≠ 0 := fun w575353 => α0 ((hs l h).2.2.1 (Complex.ext w575353 i0))
    have : P l = 0 := Matrix.ext fun i j => Complex.ext
      (congrFun (w730435 p w613781 c0 (v := fun i => (P l i j).re) (funext fun i => by
        simpa [w040329, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.re (congrFun₂ (hs l h).1.1 i j))) i)
      (congrFun (w730435 p w613781 c0 (v := fun i => (P l i j).im) (funext fun i => by
        simpa [w040329, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.im (congrFun₂ (hs l h).1.1 i j))) i)
    rw [← mul_one (w040329 _), ← s1, Finset.sum_eq_zero fun l' h' => ?_, mul_zero]
    obtain ⟨σ, rfl⟩ := (hs l h).2.2.2 l' h'
    rw [← ((hs l h).1.map σ (w322342 σ a)).eq (hs _ h').1, this, Matrix.map_zero _ (map_zero σ)])⟩
  by_cases d : ∀ l ∈ s, (w040329 (w269734 ρ z y) * (P l * w040329 (w093127 (e 0)))).trace = (w040329 (w269734 ρ z y) * (P l * w040329 (w093127 (e 1)))).trace
  · obtain ⟨u, hu, -⟩ := mk s1 hs' (ε := fun _ => Complex.I) fun _ _ => Complex.I_mul_I
    refine ⟨fun _ => u, fun _ => hu, fun h e' x H _ => .inl ⟨rfl, fun b k => ?_⟩⟩
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ a).le k
    have c : ∀ i, ((w093127 (aeval a Q) * w093127 (e' i) * w269734 ρ z x).trace : ℂ) =
        ∑ l ∈ s, (Q.map (algebraMap ℚ ℂ)).eval l * (w040329 (w269734 ρ z y) * (P l * w040329 (w093127 (e i)))).trace := fun i => by
      obtain ⟨-, rfl, A, l, w⟩ := H i
      have n : Commute A (w093127 (aeval a Q)) := by
        rw [w364151, ← aeval_algHom_apply]
        exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ _) l.2.1
      have : w093127 (aeval a Q) * w093127 (e' i) * w269734 ρ z (h i *ᵥ y) = A * (w093127 (aeval a Q) * w093127 (e i) * w269734 ρ z y) * A⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, n.eq, mul_assoc _ A, ← w, ← mul_assoc, mul_assoc _ A, w046691 p l, ← mul_assoc, mul_assoc _ A,
          (w890894 p l).2.1, mul_one]
      rw [this, trace_mul_cycle, (w890894 p l).1, one_mul, trace_mul_comm]
      rw [show ∀ M : w427199 m ℝ, (M.trace : ℂ) = (w040329 M).trace from AddMonoidHom.map_trace (algebraMap ℝ ℂ), map_mul, map_mul, show w040329 (w093127 (aeval a Q)) = _ from (aeval_algHom_apply φ a Q).symm, ← aeval_map_algebraMap ℂ,
        ← mul_one (aeval _ _), ← s1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, trace_sum]
      exact Finset.sum_congr rfl fun l k => by
        rw [show φ a = w040329 (w093127 a) from rfl, ev (hs l k).1.1, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    change (w735801 (aeval a Q * _) * _).trace = 0
    rw [map_mul, map_sub, mul_sub, sub_mul, trace_sub, sub_eq_zero]
    exact Complex.ofReal_injective ((c 0).trans ((Finset.sum_congr rfl fun l k => by rw [d l k]).trans (c 1).symm))
  push Not at d
  obtain ⟨l₀, h₀, d⟩ := d
  choose! ε e1 e2 using fun i l => v233583 p hy R.cut.2.2.2 w514042 s1 (fun l h => ⟨(hs l h).1, (hs l h).2.2.2⟩) (l := l) h₀
    (Fin.forall_fin_two.2 ⟨d, d.symm⟩) i
  choose u hu w573381 using fun i => mk s1 hs' (e1 i)
  refine ⟨fun i => u (i + 1), fun i => hu _, fun h e' x H k => .inr ?_⟩
  choose g hx A l w using H
  have W : ∀ i, ∀ l ∈ s, 0 < l.im → ∃ w, w ≠ 0 ∧ w040329 (w093127 a) *ᵥ w = l • w ∧ w040329 (w093127 (e' i)) *ᵥ w = w ∧ w040329 (w093127 (e' (i + 1))) *ᵥ w = 0 ∧
      w040329 (w269734 ρ z x - u i) *ᵥ w = 0 := fun i c cs ci => by
    have n := (w239370 (g (i + 1))).1.1
    obtain ⟨B, b, b'⟩ := w006465 p hy (w745806 (w167517 (g (i + 1))) (g i)) (by
      rw [← mulVec_mulVec, hx, ← hx (i + 1), mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec])
    obtain ⟨v, v0, v1, v2, v3, w490815⟩ := e2 i c cs _ b' (Commute.map b.2.1 w040329)
    have l' := v438869 (l (i + 1)) b
    rw [mul_nonsing_inv_cancel_left _ _ n] at l'
    have mv : ∀ X Y, X * (A (i + 1) * B) = A (i + 1) * B * Y → w040329 X *ᵥ w040329 (A (i + 1) * B) *ᵥ v = w040329 (A (i + 1) * B) *ᵥ w040329 Y *ᵥ v :=
      fun X Y h => by rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, h, map_mul]
    obtain ⟨w674330, w399631, -⟩ := w890894 p (l i)
    have w136914 : ∀ X Y, A i * X = Y * A i → A (i + 1) * B * X = Y * (A (i + 1) * B) →
        (A i)⁻¹ * (A (i + 1) * B) * X = X * ((A i)⁻¹ * (A (i + 1) * B)) := fun X Y f f' => (v482476 p (l i)).mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, w399631, one_mul, ← mul_assoc (A i), f, mul_assoc Y, ← mul_assoc (A i), w399631, one_mul, f'])
    have ce := w542506 (w986238 p i) (w433392 R.w051283 (w136914 _ _ (l i).2.1 l'.2.1) fun x => w136914 _ _ ((l i).2.2 x) (l'.2.2 x))
    have a1 : w040329 (w093127 a) *ᵥ w040329 (A (i + 1) * B) *ᵥ v = c • w040329 (A (i + 1) * B) *ᵥ v := by rw [mv _ _ l'.2.1.symm, v1, mulVec_smul]
    refine ⟨_, fun z => v0 (mulVec_injective_iff_isUnit.2 ((v482476 p l').map w040329) (z.trans (mulVec_zero _).symm)), a1, ?_, ?_, ?_⟩
    · rw [mv _ (w093127 (e i)), v2]
      rw [← one_mul (A (i + 1) * B), ← w399631, mul_assoc (A i), ← mul_assoc, w, mul_assoc, ce, mul_assoc (A i)]
    · rw [mulVec_mulVec, ← map_mul, ← mul_assoc, w, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, w490815, mulVec_zero]
    · rw [map_sub, sub_mulVec, w573381 i c cs ci _ a1, mv _ _ (hx i ▸ (w046691 p l' y).symm), v3, mulVec_smul, sub_self]
  have C := fun i => w361913 (s := s) fun c cs => (hs' c cs).2.2.lt_or_gt.elim (fun ci => by
    obtain ⟨w, w579066, w247127, w187560, w850106, w392929⟩ := W i _ (hs' c cs).2.1 (by simpa using ci)
    exact ⟨star w, star_ne_zero.2 w579066, by rw [w141811, w247127]; simp, by rw [w141811, w187560], by rw [w141811, w850106, star_zero],
      by rw [w141811, w392929, star_zero]⟩) (W i c cs)
  simp only [← map_mul, w364151, sc] at C
  simp only [← w364151, (w666387 _).1] at C
  have r1 : ∀ i, (e' i).rank = (e i).rank := fun i => by rw [← (w666387 _).2, v857391 (v482476 p (l i)) (w i), (w666387 _).2]
  have r2 : (e' 0 * e' 1).rank = (e' 1 * e' 0).rank := by
    rw [← (w666387 _).2, ← (w666387 (e' 1 * _)).2, ← rank_transpose, w364151, w364151, map_mul, map_mul]
    exact v857391 (w913380 p) (by rw [transpose_mul, mul_assoc, ← w364151, ← w364151, v179057 p (l 0) (w 0), ← mul_assoc, v179057 p (l 1) (w 1), mul_assoc])
  refine ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (sc ▸ Finset.card_pos.2 ⟨_, h₁⟩)) (C 0).1, fun i v v1 v2 => ?_⟩
  have k' : (e' 1).rank ≤ (e' 0 * e' 1).rank + (minpoly ℚ a).natDegree := by rwa [r1, ← p.cross.1, ← r1, r2]
  have := (C i).2 (by fin_cases i; exacts [k, k']) (fun i => v i) (by rw [w783929, v1]) (by rw [w783929, v2]; rfl)
  rw [w783929, sub_mulVec] at this
  show _ = u (i + 1 + 1) *ᵥ v
  rw [show i + 1 + 1 = i by fin_cases i <;> rfl]
  exact sub_eq_zero.1 (funext fun j => Complex.ofReal_injective (congrFun this j))⟩
end w581521.w569026.w617357
