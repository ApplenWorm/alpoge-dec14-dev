import P.M92743
import P.M07161
import P.M68862

namespace w439130.w680124

open MvPolynomial NumberField Height Module V.w618655 v518328 w494928 w402975

variable {K G G₁ G' : ℕ → ℕ}

theorem w066239 (mono : w504285) (w913018 : v093109) (adj : v570895) (lift : Lift K G) (w312980 : w382627 K)
    (hL : Lift G G') (w342749 : w156824 G) : w175543 G' := by
  intro g M r m B e X f hd hX m₀ hm ne sec ind F _ _ y hy
  have hG := hL.1
  have hM := hd.1
  have hn := X.v815322
  obtain ⟨a, ha, s, q, s₀, q₀, w243037⟩ : ∃ a ≤ G g, X.w374723 B a 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.v584922 n₀ O hO.1) hO.2.1⟩
    have two : g + 2 ≤ K^[1] g := lift.1.w188650 g
    exact w154650 (Q := fun g X B => ∃ v ≤ K^[4] g, w329431 X B v) lift w913018 w312980
      (fun _ _ _ _ _ _ _ w648733 _ _ _ _ ⟨v, w573381, h⟩ => ⟨v, w573381.trans (lift.1.w324033 le_rfl w648733), h⟩) g g M r B e X le_rfl
      hd hX ne n₀ ⟨_, lift.1.up (lift.1.v049081 (lift.1.v904578 (show X.n ≤ K^[1] g by omega) (hm.trans (by omega)))
        (lift.1.up (show X.n ≤ K^[1] g by omega) (by norm_num))) (by norm_num), mono M r m B X f n₀ m₀ sec ind⟩
  obtain ⟨t, ht⟩ : ∃ t, t = X.n + 3 := ⟨_, rfl⟩
  obtain ⟨w, w₀, hw⟩ := adj M r (M + 1) (a * t) 0 B e X (fun i => X.x i ^ t) (fun j => (hd.2.1 j).1) ne
    ⟨s, q ^ t, s₀, pow_ne_zero _ q₀, fun i => by
      have := (w243037 i).pow t
      rwa [mul_pow, ← pow_mul, mul_comm s t, pow_mul, mul_right_comm, zero_mul, zero_mul, ← zero_mul s] at this⟩
  have two : g + 2 ≤ G^[1] g := hG.w188650 g
  have four : 2 * g + 4 ≤ G^[2] g := le_trans (by omega) (hG.v707039 two two)
  have wt : a * t ≤ G^[3] g := hG.v904578 (hG.up (i := 1) ha (by norm_num)) (by omega)
  have w641148 : a * t + (2 * g + 4) ≤ G^[4] g := hG.v707039 wt (hG.up four (by norm_num))
  have hb : G (G^[4] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.v073861 (hG.v707039
    (hG.w324033 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.w016201 4 _)))) (by norm_num)
  have ha' : G^[4] g ≤ G' g := hL.le le_rfl (by norm_num)
  have he : G (G^[4] g) ≤ G' g := hL.le (hG.v073861 le_rfl) (by norm_num)
  generalize G^[4] g = u at *
  refine (w342749 u M r (M + 1) (a * t + 1) (0 + (X.n + 1)) B e (fun i => MvPolynomial.X i ^ t) X w
    ⟨by omega, fun j => ⟨(hd.2.1 j).1, w586498 (by omega) (hd.2.1 j).2⟩,
      fun i => w586498 (by omega) (w266155 (w721313 i) t)⟩ (hX.mono (by omega)) (by omega) ne w₀
    (fun i => by simpa only [map_pow, aeval_X] using hw i) F y hy).imp (w211533 he) fun h => ?_
  rw [w867104] at h
  simp only [aeval_X] at h
  have hc : 0 ≤ v655071 B e y := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have one : (1 / ((u : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have r₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show a * t + 1 ≤ G' g by omega)) hc
  have r₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hb) (zero_le_one.trans (w859535 F))
  have r₃ := mul_le_mul_of_nonneg_right one (logHeight_nonneg y)
  have r₄ : (t : ℝ) = X.n + 3 := by exact_mod_cast ht
  rw [r₄, show ((0 + (X.n + 1) : ℕ) : ℝ) = X.n + 1 by simp] at h
  change _ * logHeight y ≤ _ at h
  linarith

def w900408 (G : ℕ → ℕ) : Prop := ∀ (g M : ℕ) (X : w379801 M), M ≤ g → X.v074912 g → (0 < X.n → w824234.w206673 X.K) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y → w536890 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem w592110 {m₀ : ℕ → ℕ} (levels : w057328 m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : w175543 G) : w900408 G' := by
  intro g M X hM hX gen F _ _ y hy
  have hG := hL.1
  have hn := X.v815322
  have two : g + 2 ≤ G^[1] g := hG.w188650 g
  have w352388 : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.w884518 (fun _ : Fin 1 => 1) m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.v584922 n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M X n₀ (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.v073861 (show X.n ≤ G^[1] g by omega)), fun i => (reg i).v262091, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.v073861 (hG.v707039
    (hG.w324033 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.w016201 2 _)))) (by norm_num)
  refine (level (G^[2] g) M 1 m (fun _ => 1) (fun _ => 0) X f
    ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, w002415⟩, (·.elim0)⟩ (hX.mono (by omega)) m₁ m₂ ⟨0, by simp⟩ sec
    ind F y hy).imp (w211533 (hL.le (hG.v073861 le_rfl) (by norm_num))) fun h => ?_
  rw [show v655071 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [v655071], mul_zero,
    zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (w859535 F)))

theorem w310231 (hG : w767388 G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (w727006 : v074912.v602443 G) (w691511 : v633830 G G₁)
    (field : w900408 G) : w659887 G' := by
  intro g M hM F _ _ y hy
  obtain ⟨s, X, a, b, hX, sp, free⟩ := w691511 (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : s ≤ G₁^[2] g := (hG.w016201 9 s).trans (b.trans (h₁.v073861 (h₁.w188650 g)))
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → w824234.w206673 X.K
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.v073861 (h₁.v707039 (top.trans
      (h₁.w324033 le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.w016201 2 _))))) (by norm_num)
    exact .inl (((field s M X (by omega) hX gen F y sp).resolve_left fun h => free (w211533 one h)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (w859535 F))))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := w727006.2.2.2.2.2.2.2.2.1 X.w328027 s _ X.x X.T ρ rfl hX (w586498 (by omega) hρ) h
  exact free ⟨H, H₀, w586498 one H₁, H₂ F y sp zero⟩

end w439130.w680124
