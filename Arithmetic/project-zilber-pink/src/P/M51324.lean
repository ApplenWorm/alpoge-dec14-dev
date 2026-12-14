import P.M93665
import P.M31363
import P.M41795
import P.M39928
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.w643685
open Matrix
structure w134706 (B : ℝ) (d : ℂ) : Prop where
  int : IsIntegral ℤ d
  le : ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
  deg : d = 0 ∨ v593690 (Real.exp B - 1) d
def v413262 {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w134706 B (s * x i)
def w577144 : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, w134706 B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, w134706 (ρ * (B + ρ)) (v j)}
theorem ext : w745613 := w423441 fun L c => (w810138.F.w094303 L c).1
variable {B B' : ℝ} {x y : ℂ} {n : ℕ}
theorem w134706.w570199 (h : w134706 B x) : W.w134706 B x := ⟨h.1, h.2⟩
theorem w720762 (B : ℝ) : B ≤ Real.exp B - 1 := by linarith [Real.add_one_le_exp B]
theorem w780557 (b : 0 ≤ B) (b' : 0 ≤ B') : Real.exp B - 1 + (Real.exp B' - 1) ≤ Real.exp (B + B') - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_nonneg (b.trans (w720762 B)) (b'.trans (w720762 B'))]
theorem w100606 (b : 0 ≤ B) (b' : 0 ≤ B') (l : n ≤ Real.exp B') : n * (Real.exp B - 1) ≤ Real.exp (B' + B) - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right l (b.trans (w720762 B)), w720762 B']
theorem w134706.o153732 (h : w134706 B x) (x0 : x ≠ 0) : 0 ≤ B := (h.3.resolve_left x0).elim fun _ a => Real.one_le_exp_iff.1 (sub_nonneg.1 a.1.o153732)
theorem w134706.v201174 (h : w134706 B x) (b : 0 ≤ B) : v593690 (Real.exp B - 1) x :=
  h.3.elim (fun e => ⟨⊥, w236984.mono (b.trans (w720762 B)), e ▸ zero_mem _⟩) id
theorem w134706.v376620 {K} {t : ℝ} (h : W.w134706 B x) (k : w036667 t K) (m : x ∈ K) (l : t ≤ Real.exp B - 1) : w134706 B x := ⟨h.1, h.2, .inr ⟨K, k.mono l, m⟩⟩
theorem w157693 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, w134706 B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (l : s.card ≤ Real.exp B') :
    ∃ K, w036667 (Real.exp (B' + B) - 1) K ∧ ∀ i ∈ s, f i ∈ K :=
  (w359597 s fun i m => (h i m).v201174 b).imp fun _ a => ⟨a.1.mono (w100606 b b' l), a.2⟩
namespace P
theorem mono (h : w134706 B x) (hB : B ≤ B') : w134706 B' x :=
  ⟨h.1, (W.w249835.mono h.w570199 hB).2, h.3.imp_right (·.mono (sub_le_sub_right (Real.exp_le_exp.2 hB) 1))⟩
theorem v665726 : w134706 B 0 := ⟨isIntegral_zero, W.w249835.v665726.2, .inl rfl⟩
theorem v122109 : w134706 0 1 := .v376620 W.w249835.v122109 w236984 (one_mem _) (w720762 0)
theorem mul (h : w134706 B x) (h' : w134706 B' y) : w134706 (B + B') (x * y) := ⟨h.1.mul h'.1, (W.w249835.mul h.w570199 h'.w570199).2, or_iff_not_imp_left.2 fun z =>
  have a := h.o153732 (left_ne_zero_of_mul z)
  have b := h'.o153732 (right_ne_zero_of_mul z)
  ((h.v201174 a).v224196 (h'.v201174 b) fun _ => mul_mem).mono (w780557 a b)⟩
theorem pow (h : w134706 B x) (n : ℕ) : w134706 (n * B) (x ^ n) := by
  induction n with
  | zero => simpa using v122109
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact mul ih h
theorem int (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : w134706 B n := by
  obtain rfl | z := eq_or_ne n 0
  · simpa using v665726
  exact .v376620 ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩ w236984 (intCast_mem _ n)
    (sub_nonneg.2 (le_trans (by exact_mod_cast Int.one_le_abs z) h))
theorem w524161 (h : w134706 B x) (q : ℕ) : w134706 B ((-1) ^ q * x) := by
  simpa using mul (int (B := 0) ((-1) ^ q) (by simp)) h
theorem v227210 {ι : Type} (s : Finset ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, w134706 (b i) (f i)) :
    w134706 (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v122109
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem v957874 {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → ℂ) (h : ∀ i ∈ s, w134706 B (f i))
    (hc : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : w134706 (B' + B) (∑ i ∈ s, c i * f i) := by
  classical
  by_cases z : ∑ i ∈ s, c i * f i = 0
  · rw [z]; exact v665726
  obtain ⟨i, m, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have l : ((s.filter (c · ≠ 0)).card : ℝ) ≤ Real.exp B' := le_trans (by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with e
    exacts [by exact_mod_cast Int.one_le_abs e, by simp]) hc
  obtain ⟨K, w456038, w475049⟩ := w157693 _ (fun j m => h j (Finset.mem_filter.1 m).1) ((h i m).o153732 (right_ne_zero_of_mul a))
    (Real.one_le_exp_iff.1 (le_trans (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2
      ⟨m, Int.cast_ne_zero.1 (left_ne_zero_of_mul a)⟩⟩)) l)) l
  refine .v376620 (W.w249835.v957874 s c f (fun i m => (h i m).w570199) hc) w456038 (sum_mem fun j m => ?_) le_rfl
  by_cases e : c j = 0
  · rw [e, Int.cast_zero, zero_mul]; exact zero_mem _
  · exact mul_mem (intCast_mem _ _) (w475049 j (Finset.mem_filter.2 ⟨m, e⟩))
theorem det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, w134706 B (M i j)) : w134706 (r * (B + r)) M.det := by
  rw [det_apply']
  refine mono (v957874 (B' := r * r) Finset.univ (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ)) _
    (fun σ _ => v227210 Finset.univ _ (fun _ => B) fun i _ => h _ _) ?_) (by simp; linarith)
  have e : ∀ σ : Equiv.Perm (Fin r), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Real.exp_nat_mul]
  refine le_trans (by exact_mod_cast Nat.factorial_le_pow r) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]
theorem w579332 : w577144 := by
  intro ι κ _ a B ρ hB ha hρ x hx
  obtain ⟨r, I, hr, h⟩ := W.w249835.w627130 a
  refine Submodule.span_mono ?_ (h x hx)
  rintro v ⟨h1, h2⟩
  refine ⟨h1, fun j => ?_⟩
  rcases h2 j with e | ⟨J, q, e⟩ <;> rw [e]
  · exact v665726
  · have : (r : ℝ) ≤ ρ := by exact_mod_cast hr.trans hρ
    exact mono (w524161 (det _ fun p q => ha _ _) q) (by gcongr)
theorem star (h : w134706 B x) : w134706 B (star x) := ⟨h.1.map (starRingEnd ℂ).toIntAlgHom, fun σ => h.2 ((starRingAut (R := ℂ)).trans σ),
  h.3.imp (fun e => by simp [e]) (·.map starRingAut)⟩
theorem v587328 (hn : 0 < n) (hB : 0 ≤ B) (h : w134706 B (x ^ n)) : w134706 (B + n) x := ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact (le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))).trans
      (Real.exp_le_exp.2 (le_add_of_nonneg_right n.cast_nonneg)),
  .inr (((h.v201174 hB).v587328 hn (y := Real.exp n - 1) (by linarith [w720762 n, w720762 (Real.exp n - 1)])).mono (w780557 hB n.cast_nonneg))⟩
theorem w579535 (hn : 0 < n) (h : x ^ n = 1) : w134706 n x := by simpa using v587328 hn le_rfl (h ▸ v122109)
theorem v957260 {K : IntermediateField ℚ ℂ} [i : FiniteDimensional ℚ K] (h : W.w134706 B x) (m : x ∈ K) (l : Module.finrank ℚ K ≤ Real.exp B) :
    w134706 B x := .v376620 h ⟨i, l⟩ m (w720762 B)
theorem w059429 {ι : Type} [Fintype ι] {f : ι → ℂ} {t : ℝ} (h : W.w134706 (t + B + B') x) (a : ∀ i, w134706 B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (t0 : 0 ≤ t)
    (l : Fintype.card ι ≤ Real.exp t) (T : Finset ℂ) (c : T.card ≤ Real.exp B') (o : ∀ σ : ℂ ≃+* ℂ, (∀ i, σ (f i) = f i) → σ x ∈ T) :
    w134706 (t + B + B') x := by
  obtain ⟨K, w456038, w475049⟩ := w157693 Finset.univ (fun i _ => a i) b t0 l
  obtain ⟨L, l1, -, w079641⟩ := w456038.w059429 ext h.1.tower_top T c fun σ e => o σ fun i => e _ (w475049 i (Finset.mem_univ i))
  exact .v376620 h l1 w079641 (le_trans (add_le_add le_rfl (w720762 _)) (w780557 (add_nonneg t0 b) b'))
theorem v599770 (h : w134706 B x) (l : B ≤ n) : w399838.w123946 (w399838.A 1 n) x := by
  have e : ∀ k : ℕ, Real.exp k ≤ 2 ^ (2 * k) := fun k => by
    rw [← Real.exp_one_pow, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) k
  obtain ⟨P, p0, p1, p2, w042049⟩ := ((mono h l).v201174 n.cast_nonneg).v185148 ext h.1 (b := 2 * n) (n := 2 ^ (2 * 2 ^ (2 * n)))
    (fun σ => ((mono h l).2 σ).trans (e n)) (le_trans (Real.exp_le_exp.2 (show _ ≤ ((2 ^ (2 * n) : ℕ) : ℝ) by
      push_cast; linarith [e n])) (by exact_mod_cast e (2 ^ (2 * n))))
  have m := ack_mono_right 3
  have k := w399838.K.w536022.w075445 0
  have t : ∀ y, 2 ^ (2 * y) ≤ ack 3 (ack 3 y) := fun y => (k _).1.trans (m ((Nat.le_add_right _ 3).trans (k y).2))
  have a : 2 ^ (2 * 2 ^ (2 * n)) ≤ (ack 3)^[4] n := (t _).trans (m (m (t n)))
  have b : 2 * n ≤ 2 ^ (2 * 2 ^ (2 * n)) := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans Nat.lt_two_pow_self.le)
  have c : 2 ^ ((2 * n + 1) * 2 ^ (2 * 2 ^ (2 * n))) ≤ w399838.A 1 n := ((k _).1.trans (m (le_trans (by
    have := Nat.mul_le_mul (Nat.add_le_add_right (b.trans a) 1) a
    omega) (w399838.K.w536022.w249067 0 ((ack 3)^[4] n))))).trans ((w399838.K.w536022.v858917 3 7 n).trans ((ack_mono_right 4 (le_trans (le_trans
      (by omega) (k (n + 1 + 1)).2) ((ack_succ_right_le_ack_succ_left 3 (n + 1)).trans (ack_succ_right_le_ack_succ_left 4 n)))).trans
        ((ack_succ_succ 4 n).ge.trans (ack_succ_right_le_ack_succ_left 5 n))))
  exact ⟨P, p0, p1.trans (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans Nat.lt_two_pow_self.le).trans c),
    fun j => (p2 j).trans (by exact_mod_cast c), w042049⟩
end P

end w581521.w643685
