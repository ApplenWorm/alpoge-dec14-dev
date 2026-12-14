import P.M60635
import P.M86607
import P.M71022
import P.M98796
import P.M31920
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w806956
open Matrix w581521.w380013 w581521.w380013.w990750 w581521.w380013.w559729 w581521.w380013.K Filter
open w581521.w380013.A hiding w569586
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
include h
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p}
theorem w984202 (ty : w372996) (nat : w123242) (w656176 : w186554) (w109143 : w476069.w271660) : w111059 := by
  intro S fib _ w644784 _ fb red w042884 w165869 w190975 w429533 w703078 hgt w358394 w566004 D w996693 w051283 g ζ z
  obtain ⟨c1, -, h1⟩ := w138531 ty nat w656176 fb w109143 w644784 red D _ g w996693
  obtain ⟨w383179, -, h5⟩ := w042884 D _ g w996693
  obtain ⟨w550517, -, w911673⟩ := w165869 D _ g w996693
  obtain ⟨c2, h2⟩ := hgt D g w996693 (w190975 D w996693 w051283)
  obtain ⟨w915672, m, h3⟩ := w358394 g.tow681938
  have w733344 := g.w672876.2.2.2
  have := w733344.fin.2.1
  choose n w791763 c w910061 r w902116 h0 using fun a : w933418.w132440 (S.C D) g.s g.K₁ g.N₀ => w399838.w814828.w100606 (fib g.tow681938 a z)
  choose w905775 w548106 h4 using fun n => (w566004 n).ex
  obtain ⟨c₀, hc⟩ := w399838.w814828.w150894 (S := (w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 ((w399838.Y.w943200 g).v873474 (w399838.Y.w943200 ζ)))) w733344.fin.1 (fun a => ((c a + c2 + 2) * (w915672 + 1) + 1) * w905775 (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + w383179 + w550517).factorial + 0) + 1 + w915672 * c a) fun _ m => w399838.w814828.w829312 (g := g) m
  refine ⟨c₀, fun y k η U t B i ho ge de w320200 => ?_⟩
  obtain ⟨a, w845128, x, F, o⟩ := w733344.gen y i.1
  replace hc := hc ⟨a, w845128, rfl⟩
  obtain ⟨k', w747348, w583709, w462446, w810668⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, w079641⟩ := h2 a w845128 x y F k η U t B o i ho ge de w320200
  obtain ⟨q, w087246, w105579, Λ, -, q0, w358612⟩ := w429533 D g.tow681938 F y (w106151.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, w858857⟩ := g.hH.1.w226299
  have γ := (w858857 _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have w512593 := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, w823203⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have w748634 := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast w462446 : _ ≤ (c a : ℝ) * _).trans (w533501 t1 (d0 _) t2)
  obtain ⟨k₂, b, w306810, w895170, w688658, w004264, q', w862949, w343697, w330112⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q w087246 w583709 (w898034 t1 w748634 (by omega))
    (fun l i j => w630828.le (l1 l i j) (w898034 t1 le_rfl (by omega))) (fun σ u z v => (w079641 _).1 (w703078 D g w996693 a w845128 x y F U t σ o ge
      (w902116 a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (w810668 (some i)).1) z ((w079641 z).2 v))) w105579 fun z => by
      rw [← w079641, ← w358612]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.w667625 w087246).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (w915672 + (c a + 1)) := (by exact_mod_cast w688658 : _ ≤ (w915672 : ℝ) * _).trans (w533501 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ w630828 (T ^ ((c a + c2 + 2) * (w915672 + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨w306810 (w810668 i).1, w630828.le (w810668 i).2 (w898034 t1 (w533501 t1 (by linarith) w823203) (by nlinarith))⟩, fun i => ⟨(w004264 i).1, w630828.le (w004264 i).2
      (w898034 t1 (w012584 (by positivity) (v758983 t1 (w898034 t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ w915672.le_succ))⟩⟩
  obtain ⟨r₀, w086941, w575353, r1, r2, w080042⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) w895170 (w898034 t1 w748634 (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have w085608 := (c1 + w383179 + w550517).factorial_pos
  refine ⟨r₀ * _, _, w086941, mul_pos w575353 w085608, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (w747348.trans w306810)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans w688658).trans ((Nat.mul_le_mul_left _ w462446).trans
      (mul_assoc w915672 _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact w898034 t1 (v758983 t1 (w898034 t1 (r1.trans (w012584 (by positivity) (v758983 t1 (w898034 t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (w898034 t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (w533501 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl w951349 fx
  have l : c1 + w383179 + w550517 < p := not_le.1 fun u => w951349 ((v387606.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := w080042 p e.v fun u => w951349 (u.mul_right _)
  have w391106 := w911673 p e rfl (by omega) 1
  simp only [pow_one] at w391106
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have w841755 : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.w285451 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (w071626 (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((w391106 P).2 P' u).1 P Q' v).1 w307845, ((w391106 P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) w845128 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (w902116 a (A.comap x) fun i => w841755 (.inl (some i))) (w262274 (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => w841755 (.inr i))) w862949)
    w343697).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.w667625 (w193338 w862949)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((w079641 w).trans (w330112 w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.w667625 (w193338 w862949)).1).eq_iff
end w581521.w438664.w806956
