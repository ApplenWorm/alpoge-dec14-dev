module
public import P.M00728
import P.M36945
import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 w439130.V.w618655 w439130.V.w564828 w439130.V.w214750 w439130.V.w214750.v131027 Matrix
open w439130.V.w564828.v131027 (v485645 w110534)

private theorem w968506 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : w854558 e y x) : w854558 e' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hz⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem w465591 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w594278 {X : w289150} {g e e' : ℕ} {J : ℝ} (h : e' ≤ e) (hX : X.w131981 g e J) :
    X.w131981 g e' J := by
  obtain ⟨hsize, w070983, ⟨w513829, hc⟩, hgen⟩ := hX
  have h' : (e' : ℝ) ≤ e := Nat.cast_le.2 h
  exact ⟨hsize, w070983, ⟨h'.trans w513829, fun k =>
    (mul_le_mul_of_nonneg_right h' (w465591 _)).trans (hc k)⟩,
    fun f hf => hgen f (w968506 h hf)⟩

private theorem w252979 (Λ : ℝ) (w : Option Nat.Primes) : 0 ≤ bound Λ w := by
  cases w <;> simp [bound, Real.exp_nonneg]

private theorem w697229 (w683356 : w110534) (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K)
    {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) ℚ) (Λ : ℝ) (w : Option Nat.Primes)
    (w968821 : ∀ f ∈ Φ, X.w806907 E w f → ∀ a, w440787 w ((e *ᵥ X.row v f) a) ≤ bound Λ w) :
    w440787 w e.det * X.w497895 E Φ v w ≤ w542240 (v485645 w) (r.factorial : ℝ) * bound Λ w ^ r * 1 := by
  classical
  have hw : ∀ x, w440787 w x = v485645 w x := fun x => (w683356.1 w x).symm
  have hR : 0 ≤ w542240 (v485645 w) (r.factorial : ℝ) * bound Λ w ^ r :=
    mul_nonneg (w439130.V.w564828.w772755.w243684.w587092 _ r) (pow_nonneg (w252979 Λ w) r)
  rw [mul_one, hw, w289150.w497895, v542752, Real.mul_iSup_of_nonneg ((v485645 w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases w264725 : ∀ b, X.w806907 E w (f b).1
  · rw [← map_mul, mul_comm, ← det_transpose e, ← det_mul]
    refine w439130.V.w564828.w772755.w243684.w083482 (v485645 w) _ fun b c => ?_
    rw [← hw]
    have w908846 := w968821 _ (f b).2 (w264725 b) c
    convert w908846 using 2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      w264725 b, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · obtain ⟨b, hb⟩ := not_forall.1 w264725
    have hz : (Matrix.of fun b a => (if X.w806907 E w (f b).1 then X.row v (f b).1 else 0) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem w204630 : w546854 := by
  intro w683356 sum G G' hlift w412403 X E Φ r g v Λ J w262821 w523915 w559697 w968821
  obtain ⟨e, he, w800729⟩ := w968821
  have w048693 : G g ≤ G' g := hlift.le (i := 1) le_rfl (by norm_num)
  obtain ⟨hloc, hsupp, -, -⟩ := w412403 X E Φ g (Fin r) v J (w594278 w048693 w262821) w523915 w559697
  have key := sum (X.w497895 E Φ v) (fun _ => 1) Λ (r.factorial : ℝ) r e.det he hsupp (by simp)
    fun w => ⟨(hloc w).1, one_pos, w697229 w683356 X E Φ v e Λ w (w800729 w)⟩
  have hfac : r.factorial ≤ G' r := hlift.le (hlift.1.v435866 (i := 0) le_rfl) (by norm_num)
  have w080488 : (r.factorial : ℝ) ≤ G' r := by exact_mod_cast hfac
  simp only [Real.log_one, finsum_zero, zero_add] at key
  exact key.trans (by linarith)

end w439130.V.w214750.w772755
