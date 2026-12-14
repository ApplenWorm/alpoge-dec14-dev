import P.M41000
import P.M73138
import P.M05444

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w304435
open w581521 w581521.Z w581521.H Matrix MvPolynomial
open w810138.w250134 (w418758 Indep)
open w228282.w642562 (w909225)
open Module (finrank)
open Height (logHeight logHeight₁)

theorem w986635 {ι F : Type} [Fintype ι] [CommRing F] (x u : ι → F) (j : ι) :
    ∑ l, u l * aeval x (pderiv l (X j : MvPolynomial ι ℤ)) = u j := by
  rw [Finset.sum_eq_single j (fun l _ n => by rw [pderiv_X_of_ne n.symm, map_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
theorem v113546 {τ ι F : Type} [Fintype τ] [Fintype ι] [CommRing F] (f : τ → ι) (x v : ι → F) (P : MvPolynomial τ ℤ) :
    ∑ l, v l * aeval x (pderiv l (rename f P)) = ∑ o, v (f o) * aeval (x ∘ f) (pderiv o P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [rename_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add P Q h k => simp only [map_add, mul_add, Finset.sum_add_distrib, h, k]
  | mul_X P o h =>
    simp only [map_mul, rename_X, pderiv_mul, map_add, mul_add, Finset.sum_add_distrib, aeval_X, ← mul_assoc, ← Finset.sum_mul, h,
      aeval_rename, w986635, Function.comp_apply]
theorem w876644 {σ τ : Type} {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : w418758 f D B) (e : σ → τ) : w418758 (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem w470592 (k x : ℕ) : w299695.w731930 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    show 2 ^ w299695.w731930 k x ≤ _
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, pow_add]
    have h1 : 2 ^ w299695.w731930 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem w682385 {k b : ℕ} (h : k ≤ b) : w299695.w731930 k b ≤ A 1 b :=
  (w470592 _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 b by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem v952775 {S φ T H D l a s m c b Z G E : ℝ} (g : S ≤ a * φ + (a * s + m) * D) (q : φ ≤ T / Z + D * (G * (l + D)))
    (t : T ≤ H + c * (b * (H + D))) (n1 : a * (1 + c * b) ≤ Z) (w570428 : 1 + a * G + a * s + m ≤ E) (w752523 : 0 < Z) (a0 : 0 ≤ a) (H0 : 0 ≤ H)
    (D1 : 1 ≤ D) (w702372 : 0 ≤ l) (s0 : 0 ≤ a * s + m) : S ≤ H + E * D * (l + D) := by
  have h1 : a * (T / Z) ≤ H + D := by
    rw [← mul_div_assoc, div_le_iff₀ w752523]
    have := mul_le_mul_of_nonneg_left t a0
    have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ H + D by linarith)
    have := mul_nonneg a0 (zero_le_one.trans D1)
    linarith
  generalize T / Z = u at h1 q
  have h2 := mul_le_mul_of_nonneg_left q a0
  have h3 : D ≤ D * (l + D) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 s0
  have h5 := mul_le_mul_of_nonneg_right w570428 ((zero_le_one.trans D1).trans h3)
  linarith
theorem w514249 {a c b : ℕ} (h : a ≤ b) (k : c ≤ b) : a * (1 + c * b) ≤ A 1 b :=
  w069397 ((Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_right _ k) 1)).trans (by nlinarith [Nat.zero_le (b ^ 2)]))
theorem w973460 {a g s m b : ℕ} (h : a ≤ b) (k : g ≤ b) (l : s ≤ b) (n : m ≤ b) : 1 + a * g + a * s + m ≤ A 1 b :=
  w069397 (by nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (b ^ 3), Nat.mul_le_mul h k, Nat.mul_le_mul h l])

theorem w700060 : w120858 := by
  intro w814766 ht k _ s R a m ν β _ _ κ _ w y d Q X e w641148 sz hQ ind w214124 loc
  classical
  let x : (Fin s ⊕ Fin 0) ⊕ ν → k := Sum.elim (Sum.elim w Fin.elim0) y
  let V : Fin s ⊕ Fin 0 → (Fin s ⊕ Fin 0) ⊕ ν → k := fun c => Sum.elim (fun t => if c = t then 1 else 0) (Sum.elim d Fin.elim0 c)
  let f : ν → Option (Fin s) → (Fin s ⊕ Fin 0) ⊕ ν := fun q o => o.elim (.inr q) fun c => .inl (.inl c)
  have w430807 : ∀ q, x ∘ f q = fun o : Option _ => o.elim (y q) w := fun q => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A', B, A1, w971503, g⟩ := w228282.w642562.K.w672876 x V (fun _ _ => rfl) d 1 (fun i j => by simp [V, Matrix.one_apply]) X e a m
    (w757149 := fun _ => False) (t := 0)
    (fun T hT => by rw [Finset.eq_empty_of_forall_notMem fun v w573381 => (hT v w573381).elim fun _ c => c.1]; simp) w214124 fun v t t0 w573381 =>
      (loc v t t0 w573381).imp fun I h => ⟨fun _ => false, h.1, fun _ c => (Bool.false_ne_true c).elim, h.2⟩
  have l1 := w214441 1 R
  have w079641 := w214441 2 R
  have w166225 := w214441 3 R
  have w774495 : 65536 ≤ R := w641148
  have w731638 : w299695.w731930 20 (A 2 R) ≤ A 3 R := (w682385 (by omega)).trans_eq (w160126 2 R).symm
  have i0 : Indep (x ∘ .inl) (w299695.w731930 20 (A 2 R)) := fun P p z => rename_injective (Sum.elim id Fin.elim0 : Fin s ⊕ Fin 0 → Fin s)
    (by rintro (c | c) (c' | c') h; exacts [congrArg _ h, c'.elim0, c.elim0, c.elim0])
    ((w821296 ind (w731638.trans (w599283 (by omega) R)) _ (w876644 p _) (by
      rwa [aeval_rename, show w ∘ Sum.elim id Fin.elim0 = x ∘ .inl from funext (Sum.rec (fun _ => rfl) fun c => c.elim0)])).trans
        (map_zero _).symm)
  have w482155 : w228282.w642562.K.w477691 (fun j => rename (f j) (Q j)) x V := by
    refine ⟨fun j => by rw [aeval_rename, w430807]; exact (hQ j).2.1, ?_, fun _ _ => rfl, ?_⟩
    · rw [show (of fun i j => aeval x (pderiv (.inr j) (rename (f i) (Q i)))) =
        diagonal fun j => aeval (fun o : Option _ => o.elim (y j) w) (pderiv none (Q j)) from Matrix.ext fun i j => by
          have := v113546 (f i) x (fun l => if l = .inr j then 1 else 0) (Q i)
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, w430807] at this
          rw [of_apply, this, Fintype.sum_option]
          simp [f, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => (hQ j).2.2.1
    · rintro (c | c) j
      · rw [v113546, w430807, Fintype.sum_option]
        simpa [V, f] using (hQ j).2.2.2 c
      · exact c.elim0
  have q := w814766 _ _ _ (A 2 R) (w367014 w641148 w079641) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (fun j => w876644 (w560933 (hQ j).1 w079641) _) k x V w482155 i0 A' B A1 w971503
  have hy := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => ht k s R w (y j) w641148 (by omega) ⟨Q j, (hQ j).1, (hQ j).2.1, (hQ j).2.2.1⟩
  rw [Finset.card_univ, nsmul_eq_mul] at hy
  have n1 : a * (1 + Fintype.card ν * A 1 R) ≤ A 2 R := (w514249 (by omega) (by omega)).trans_eq (w160126 1 R).symm
  have w570428 : 1 + a * w299695.w731930 20 (A 2 R) + a * s + m ≤ A 4 R := (w973460 (by omega) w731638 (by omega) (by omega)).trans_eq (w160126 3 R).symm
  refine v952775 (a := a) (s := s) (m := m) (c := Fintype.card ν) (b := A 1 R) (by simpa using g) q ?_ (by exact_mod_cast n1)
    (by exact_mod_cast w570428) (Nat.cast_pos.2 (by omega)) a.cast_nonneg (Finset.sum_nonneg fun c _ => by
      rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)) (by positivity)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero]
  exact add_le_add le_rfl hy

end w399838.Z.w304435
