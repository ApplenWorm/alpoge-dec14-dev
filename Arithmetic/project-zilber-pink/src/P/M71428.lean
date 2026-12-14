import P.M19091
import P.M35247
import P.M64508
import P.M90223
import P.M06210

set_option autoImplicit false
noncomputable section
namespace w399838.v683949
open w581521 w693945 Matrix
variable {F : ℕ → ℕ} {S : w911996} {D : w063846} {R R' a b i j : ℕ}
theorem w283641 (g : w265480 F) (i x : ℕ) : A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← w400815]; exact (g.le _).trans (g.mono h)
theorem st' (g : w265480 F) (i k : ℕ) (h : a ≤ A j (F^[i] R)) (l : j + 9 * i ≤ 9 * k := by decide) : a ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show i ≤ k by omega)
  exact h.trans ((w743159 (by omega)).trans ((w283641 g m _).trans_eq (Function.iterate_add_apply F m i R).symm))
theorem w802943 {K : Type} [CommRing K] {z : K} (h : w123946 a z) (l : a ≤ b) : w123946 b z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (by exact_mod_cast l), h.2.2.2⟩
theorem w899648 (h : w224615 D a) (l : a ≤ b) : w224615 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => w802943 (h.2.2 j) l⟩
theorem w385090 (h : w224615 D R) : w693945.w117227 D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem w240836 (g : w265480 F) (nm : w451509 F S) {y} (sd : w224615 D R) (cm : w561525.w145145 D R y) : w561525.w119390 (A 5 (F R)) ((S.C D).θ 3 y) := by
  have w774495 : w524132 (F R) := sd.1.trans ((v381367 le_rfl).trans (g.le R))
  have lv : v080436 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  have w080042 := (nm.nm D 3 R sd lv).r
  have h := nm.w779923 D D 0 y 3 3 R sd sd lv lv (fun _ _ => ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using le_trans (by decide) sd.1,
    fun i => by
      have : (1 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) sd.1
      rw [Polynomial.coeff_X]; split_ifs <;> simp [this], by simp⟩) cm.2 ⟨fun x => by simp, ⟨by simp [w343542], cm.1.2⟩, fun x _ => by
        simpa [w343542] using cm.1.1⟩
  have c0 : v811181 ℂ Unit = 0 := Fintype.card_empty
  have c1 : v811181 ℂ ((Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card ((Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (w693945.ad (j := 0) w774495 w080042 w080042)
  have c2 : v811181 ℂ (Unit × (Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card (Empty ⊕ (Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (w693945.ad (j := 0) w774495 w080042 w080042)
  have d := (K.v783589.w455305 ℂ _ _ _ (w641148 (j := 1) w774495) c2 c1).2.2.2.2.2.2 w864701 _ _ (K.v783589.w455305 ℂ _ _ _ (w641148 (j := 1) w774495) (c0.trans_le (Nat.zero_le _)) c1).2.2.1
    (fun w a w' a' e => h w a w' a' fun P Q p q => e P Q ⟨v381367 p.1, fun m => w658188 (p.2 m) (v381367 le_rfl)⟩ ⟨v381367 q.1, fun m => w658188 (q.2 m) (v381367 le_rfl)⟩)
  obtain ⟨b, ⟨x, -, s, s', -, s0, e⟩, w022064⟩ := (K.v783589.w180934 _ _ _ (w641148 (j := 1) (w641148 (j := 1) w774495)) (c0.trans_le (Nat.zero_le _)) (v381367 c1) _ d () ()
    (_, _) ⟨D.y₀, mem_connectedComponentIn D.mem, 1, 1, one_ne_zero, one_ne_zero, rfl⟩).1
  have a := K.v783589.w761550.1 _ _ _ (w641148 (j := 2) (w641148 (j := 1) (w641148 (j := 1) w774495))) (c0.trans_le (Nat.zero_le _)) (v381367 (v381367 c1)) () b (fun j => j.elim) w022064
  subst e
  refine ⟨((S.C D).base 3 three_pos dvd_rfl).1.model.ne y cm.1.1, s', s0, fun i => ?_⟩
  have := a (.inr (i, ()))
  simp only [w343542, w400815, Matrix.map_zero _ Rat.cast_zero, zero_mulVec, zero_add] at this
  exact this
theorem w201685 (w774495 : w524132 b) {z : ℂ} (h : w123946 b z) : W.w134706 (A 2 b : ℕ) (b.factorial * z) := ⟨(K.v783589.w085240 b z h).2.2.2.2.1, fun σ => by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (K.v783589.w085240 b _ ((K.v783589.w085240 b z h).2.2.2.1 σ)).1 (Nat.cast_nonneg _)).trans
    (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  exact_mod_cast v665522 w774495 (w249014 (j := 0) w774495 le_rfl) (w693945.ad (j := 0) (b := 1) w774495 le_rfl (w220534 w774495 (by decide)))⟩
theorem w592880 (g : w265480 F) (nm : w451509 F S) (sp : w561525.w221024 F) {y} (sd : w224615 D R) (h : W.w467740 D R y) :
    W.v413262 (A 7 (F^[2] R) : ℕ) ((S.C D).θ 3 y) := by
  obtain ⟨γ, m, c⟩ := (sp D R y sd h).1
  have l := J.v124077 g R
  obtain ⟨-, s, s0, p⟩ := w240836 g nm (w899648 sd l) c
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨r, w575353, e⟩ := (b.sep y h.1.1 _ c.1.1).2 ⟨γ, m, rfl⟩
  refine ⟨b.model.ne y h.1.1, _ * (s * r), mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) (mul_ne_zero s0 w575353), fun i => ?_⟩
  have := w201685 (w641148 ((sd.1.trans l).trans (J.v124077 g _))) (p i)
  rwa [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc s, ← mul_assoc, w400815] at this
theorem w768780 (g : w265480 F) (nm : w451509 F S) (cm : w276988.w296332 F) : w764516.w566877 S (w733626 F) := fun D R b sd lb => by
  obtain ⟨y, m, c⟩ := cm D R _ sd le_rfl
  have l := J.v124077 g R
  have l' := J.v124077 g (F R)
  have w774495 : w524132 (A 5 (F (F R))) := w641148 ((sd.1.trans l).trans l')
  obtain ⟨-, s, s0, p⟩ := w240836 g nm (w899648 sd l) ⟨⟨m.1, c.2⟩, c.1⟩
  have a : ∀ z ∈ insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i), w123946 (A 5 (F (F R))) z :=
    Set.forall_mem_insert.2 ⟨w802943 (nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩).ζ (v381367 l'), Set.forall_mem_range.2 p⟩
  obtain ⟨-, -, ζ, -, i, e, -, f⟩ := K.v783589.w397363 _ _ w774495 a
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i))) :=
    e ▸ IntermediateField.adjoin.finiteDimensional i.tower_top
  have u := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem ((S.C D).ζ 3)
    (Set.mem_range_self (f := fun i => s * (S.C D).θ 3 y i) i))
  refine ⟨y, _, ⟨m.1, fd, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _), fun i j => mul_div_mul_left _ _ s0 ▸ div_mem (u i) (u j)⟩,
    ⟨b.cast_nonneg, _ * s, mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) s0, fun i => ?_⟩,
    (st' g 2 99 ((@f ⟨⟩).1.trans_eq w400815)).trans lb⟩
  rw [mul_assoc]
  exact ⟨mul_mem (natCast_mem _ _) (u i), (w201685 w774495 (p i)).1, fun σ => ((w201685 w774495 (p i)).2 σ).trans
    (Real.exp_le_exp.2 (Nat.cast_le.2 ((st' g 2 99 w400815.le).trans lb)))⟩
end w399838.v683949
