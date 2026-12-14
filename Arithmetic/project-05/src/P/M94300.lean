import P.M74285

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

theorem w515211 : w542658 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, w648140, w370917⟩ := w264918 (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : w131897 → ZMod (p ^ j) := fun ω => (P ω).1
  set E : w131897 → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : v908891 A E = P := rfl
  rw [← hP] at w648140 w370917
  refine w208704 hr.eqv hY.1 w648140 ?_
  obtain ⟨w871664, w087680, w420014⟩ := w250976.1 w648140
  have iA : Indep A (v908891 E Z) := w426155 w420014 w370917
  have w864189 : w704569 E (v908891 E Z) := w181844.w918754 _ _
  have w118882 : w704569 Z (v908891 E Z) := w181844.w240671 _ _
  set X : w131897 → ZMod Q := x ∘ Z with hX
  set w847231 : w131897 → ZMod Q := v156606 X (w136914 E) with w133151
  set F : W.M.F := l • w851296 W w847231 with hF
  have w483815 : w704569 w847231 (v908891 E Z) := fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    simp [w133151, hX, v156606, w136914, h.1, h.2]
  have fa : v050344 (v908891 E Z) a := hS.fix.mono w118882
  have w461042 : v050344 (v908891 E Z) F := w979112 ((w866599 ((w087680.1.v908891 hS.loc).w966344 w483815)).mono w483815) l
  have w338389 : v050344 (v908891 E Z) (a ⊞₂ F) := w005887 fa w461042
  have hYE : Y E = w831599 E (a ⊞₂ F) := by
    rw [hY.2 E w087680 (w181844.w838602 w370917 (w181844.w240671 A E)), w936722]
    refine w542026 (fun ω ω' h => by simp [w136914, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [w181844.w009770, w181844.w009770] at this
  have proj : ∀ S : w131897 → ZMod (p ^ j), w369767 S → Indep S (v908891 E Z) →
      w831599 (v908891 S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS w609057 => by
    rw [hYE]
    exact w680648 w609057 w864189 (hr.w252960 S uS) (hr.eqv.v062926 uS) w338389
  obtain ⟨-, -, -, ⟨w463900, ht, htJ⟩, w472331⟩ := hN
  have w513829 : 16 ≤ J := by nlinarith
  have w632629 : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) w513829
  have w114572 : 0 ≤ J⁻¹ := inv_nonneg.2 w632629.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one w114572 (by linarith) (by norm_num)
  have w414111 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one w114572 (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨w977908, w717427⟩ := w181844.shift w871664 iA w864189
  set Rx : w131897 → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with w593010
  obtain ⟨uD, w951392⟩ := w181844.shift (f := fun ω => -Rx ω) w871664 iA fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    simp [w593010, h.2]
  set D : w131897 → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨w527198, w497853⟩ := w181844.shift (f := fun ω => κ (w847231 ω)) uD w951392 fun ω ω' h => congrArg κ (w483815 ω ω' h)
  have wrap : v780494 (fun ω => A ω + E ω ≠ D ω + κ (w847231 ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, w136914 (v156606 X (w136914 E)) ω = w136914 X ω + w136914 E ω → A ω + E ω = D ω + κ (w847231 ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [w136914, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, w593010, w133151, hX]
      rw [show ((v156606 (x ∘ Z) (w136914 E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (w181844.w344807 (B := fun ω => w136914 (v156606 X (w136914 E)) ω ≠ w136914 X ω + w136914 E ω)
      fun ω w713276 hw => w713276 (sub ω hw)).trans ?_
    have iX : Indep X (w136914 E) := w181844.w667195 (w181844.w838602 w370917.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [v908891, w136914] at h ⊢; rw [h.2]
    refine (w401992 hS.w405995 iX (m := m) fun ω => (w181844.w564940 E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ w632629.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg w114572 5, pow_nonneg w114572 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (w847231 ω)) ≤ 1 := by
    refine (w963759 hr.eqv (v171196.1 hle) w977908 w527198 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := w463900.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have w702372 : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have w354734 := hr.w252960 D uD
  have c2 : r (fun ω => D ω + κ (w847231 ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (w847231 ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (w847231 ω)) ⊞₂ (F ⊞₂ a) := by rw [w661912 a F]
      _ = (r (fun ω => D ω + κ (w847231 ω)) ⊞₂ F) ⊞₂ a :=
          (w408906 w497853 (hr.w252960 _ w527198) (hr.eqv.v062926 w527198) w461042 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, w548543 hr.eqv hle uD (w181844.w667195 w951392 w483815)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (w408906 w951392 w354734 (hr.eqv.v062926 uD) w461042 fa).2, w661912 F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (w408906 w951392 w354734 (hr.eqv.v062926 uD) fa w461042).2
  have w915672 : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(w408906 iA (hr.w252960 A w871664) (hr.eqv.v062926 w871664) fa w461042).2]
    refine (w478103 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, w593010]
    have := hlo D uD (w181844.w667195 w951392 w118882)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ w977908 w717427, ← proj _ w871664 iA, w542026 (Z' := v908891 A E) (fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (w207485 _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (w847231 ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have w306810 := (w478103 _ _ (a ⊞₂ F)).trans c1
  rw [c2] at w306810 ⊢
  linarith

end w439130.E.w999802
