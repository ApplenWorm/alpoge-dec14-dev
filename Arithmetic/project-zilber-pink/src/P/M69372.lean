import P.M50110
import P.M31363
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w579530
open Matrix w581521.w380013 w581521.w380013.K w581521.w438664.Q Filter Topology IntermediateField
open w692049 (w793557 v558972)
open w933418 (w940399 v159054 v083616)
open W (w134706 v033979 w748115 v441415)
open w612598.Q (w954638 w854173 w035813)
open w399838 (w123946)
variable {D : w063846} {C : D.v410370} {k R c : ℕ}

theorem w580536 {z : ℂ} (h : w123946 R z) : FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ R := by
  obtain ⟨P, p0, d, -, e⟩ := h
  have n : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 p0
  have r : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := (Polynomial.aeval_map_algebraMap ℚ z P).trans e
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, n, r⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) n).trans (Polynomial.natDegree_map_le.trans d))⟩
variable (C k) in
def w219439 (ζ : ℂ) : Prop := IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.v463352 D α → D.v463352 D β → C.w180751 σ x x' u → C.w180751 σ (H.v481252 D α x) x'' u'' → w502244 u u'' α β →
    ∀ i j, σ (C.θ 3 (H.v481252 D α x) i / (D.w825404 (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (H.v481252 D β x') i / (D.w825404 (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
theorem w062505 (cn : w964983.w731612) (fn : w365847) (w : ∀ i, D.w387038 3 k fun y => C.θ 3 y i) {ζ : ℂ} (z : w219439 C k ζ) (τ : ℂ ≃+* ℂ) (d β) (t : τ ζ = ζ)
    (t' : τ (C.ζ 3) = C.ζ 3) (h : w940399 D D d β) : ∃ α, w940399 D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.v728589 k β (C.θ 3 · i) y / C.θ 3 y j) = Q.v728589 k α (C.θ 3 · i) x / C.θ 3 x j := by
  obtain ⟨B, b⟩ := (w991203.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ w964983.P.w350410
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, w940399 D D d α ∧ w692049.w277309 A = (d : ℚ) • α ∧ w217210 (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.v728589 k β (C.θ 3 · i) y / C.θ 3 y j) = Q.v728589 k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (v159054 β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, w560602⟩ := w265582 fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.v728589, div_div]; exact z.2 τ y x x' s r β α t (w285445 h) (w285445 a1) s1 r1 a2 i j⟩
    have e1 := w234091.w014140.1 (w560602 _ M0)
    have e2 := w234091.w014140.1 (i _ M0)
    simp only [Matrix.map_mul, w234091.w014140.1 s2, w234091.w014140.1 r2, w234091.w014140, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ w964983.P.w350410
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, w915672, x, w905775, w383179⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := w305471 c1 a1 c2 a2 (w234091.w917721 w915672 (w234091.w125699 a3))
  exact ⟨x, w905775, fun i j => by rw [w383179, w788502 cn (w i) g a1 w905775]⟩

theorem w921836 (aut : w810138.F.w781405) (cn : w964983.w731612) (sl : w234091.SL) (w774495 : w632733.w363655) (fn : w365847) (w962180 : w195365)
    (w456816 : ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
      w134706 ((_root_.Real.log N + 2) ^ c) d ∧ ∀ α, w748115 D D α N ((w825663 D.L ℤ).det.natAbs + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.w750543 j ∧
        v033979 D.X ((_root_.Real.log N + 2) ^ c) d w w' (fun y i => j y * C.θ 3 (W.w039537 α y) i ^ e) (C.θ 3))
    (w209388 : w123946 R (C.ζ 3)) (nm' : ∀ k, (∀ i, D.w387038 3 k fun y => C.θ 3 y i) → ∃ ζ, w123946 R ζ ∧ w219439 C k ζ)
    (p : ℕ) [Fact p.Prime] (v : w793557 p) (j : ℕ) (l : 2 < p) : w448691 C v j ((j * p + 2) ^ (2 * (R * R) + 2 + c)) := by
  obtain ⟨e₀, w, w', e0, w579066, w247127, -, t⟩ := w456816
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, w617143, w020316⟩ := nm' k (w162713 wt)
  obtain ⟨f1, n1⟩ := w580536 w617143
  obtain ⟨f2, w570428⟩ := w580536 w209388
  have hn : (Module.finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯) : ℝ) ≤ R * R := by
    exact_mod_cast (finrank_sup_le _ _).trans (Nat.mul_le_mul n1 w570428)
  refine ⟨k, w162713 wt, fun β h y m y' m' => ?_⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have w042049 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := w857491 (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) 0 (2 * (R * R) + 2) c
  rw [Nat.cast_zero, add_zero, zero_add, one_mul] at num
  have hB : (_root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ (j * p + 2 : ℝ) ^ c :=
    pow_le_pow_left₀ (add_nonneg (_root_.Real.log_natCast_nonneg _) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have w971503 : 1 ≤ (j * p + 2 : ℝ) ^ c := one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)
  replace d2 := W.w249835.mono d2 hB
  generalize (j * p + 2 : ℝ) ^ c = B at num d2 w971503
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯, σ x = x) ∧ _root_.Real.exp (-(R * R * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := w035813 aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    linarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans w971503)]
  obtain ⟨v', w573381⟩ := v224228 v σ
  obtain ⟨α, a, w504903⟩ := w062505 cn fn (w162713 wt) w020316 σ.symm _ β
    (σ.symm_apply_eq.2 (s1 _ (le_sup_left (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm)
    (σ.symm_apply_eq.2 (s1 _ (le_sup_right (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm) h
  obtain ⟨x, q, e⟩ := w504903 y m
  obtain ⟨x', q', e'⟩ := w504903 y' m'
  obtain ⟨J, w513829, t1, t2⟩ := t α (w910061 a).1 (w910061 a).2
  obtain ⟨A, hA⟩ := w236842 (v := v') cn sl w962180 wt a
  have w592866 : ∀ (s : ℂ), ∀ y ∈ D.X, ⨆ i, v'.ν (s * C.θ 3 y i ^ e₀) = v'.ν s * v558972 C v' y ^ e₀ := fun s y m => by
    obtain ⟨-, i, r⟩ := w285094 (C := C) v' m
    have : Nonempty (Fin (C.r 3)) := ⟨i⟩
    simp only [map_mul, map_pow]
    exact le_antisymm (ciSup_le fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v'.ν.nonneg _) (w255983 v' y i) _) (v'.ν.nonneg _))
      (r ▸ le_ciSup (f := fun i => v'.ν s * v'.ν (C.θ 3 y i) ^ e₀) (Set.finite_range _).bddAbove i)
  have o : v'.ν d ^ 2 * w608293 C k α x v' ^ (e₀ * w) ≤ w608293 C k α x' v' ^ (e₀ * w) := w221518 (C := C) (v := v') w774495
    (f := fun y => J y ^ w * D.w825404 (v083616 α) y ^ (k * (e₀ * w))) ((w632733.K.v549765 D).mul_mem
      ((w632733.K.v549765 D).pow_mem w513829 _) ((w632733.K.v549765 D).pow_mem (w964983.P.w006277 cn _).1 _)) (R := fun y => w608293 C k α y v' ^ (e₀ * w)) (A := A ^ (e₀ * w))
    (e := e₀ * w) (e' := w') (v'.ν.pos d1) (fun y m => by
      have r := w141697 (C := C) (k := k) (v := v') cn a m
      have w674330 := w872084 v' t1 w579066 w247127 m
      have w399631 := w872084 v' t2 w247127 w579066 m
      rw [w592866 _ (W.w039537 α y) (a.2.1.2 y m)] at w674330 w399631
      have w809400 := v'.ν.pos (w337968 cn a m).1
      have w888237 := (w285094 (C := C) v' m).1
      have e1 : v'.ν (J y ^ w * D.w825404 (v083616 α) y ^ (k * (e₀ * w))) * w608293 C k α y v' ^ (e₀ * w) * v558972 C v' y ^ (e₀ * w) =
          (v'.ν (J y) * v558972 C v' (v159054 α y) ^ e₀) ^ w := by
        rw [w608293, div_pow]
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        field_simp
      rw [e1]
      exact ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, w674330, w399631⟩) q q'
  have r1 := w022064 (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [w573381, ← e, σ.apply_symm_apply]
  have r2 := w022064 (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [w573381, ← e', σ.apply_symm_apply]
  have w080042 := w141697 (C := C) (k := k) (v := v') cn a q'
  have w641148 : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * (R * R) + 2 + c) * v'.ν d ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans w042049) _)
      (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (w573381 d).symm) 2) (by positivity) (by positivity))
    rw [← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    linarith
  have w047994 := one_le_pow₀ (n := (j * p + 2) ^ (2 * (R * R) + 2 + c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at w641148 w047994 ⊢
  have fin : w608293 C k α x v' ≤ P * w608293 C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos e0 w579066).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (w141697 cn a q) _).le w641148).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ w047994 (mul_pos e0 w579066).ne') o (mul_pos (pow_pos (v'.ν.pos d1) _) (pow_pos (w141697 cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans w047994))
  rwa [w608293, w608293, ← mul_div_assoc, div_le_div_iff₀ (v138230 cn h m) (v138230 cn h m'), mul_assoc P] at this

end w581521.w438664.w579530
