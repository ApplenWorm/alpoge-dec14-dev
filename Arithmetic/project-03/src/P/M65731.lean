module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem w470107 {a b d : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (w439130.v447140.wt a b) Φ d) :
    (w454857 p Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) d := by
  intro m hm
  apply hΦ
  intro h0
  apply hm
  rw [w454857, coeff_map, h0, map_zero]

theorem w452749 (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (w439130.v447140.wt a b) (w652651 a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (w439130.v447140.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (w439130.v447140.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (w439130.v447140.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [w439130.v447140.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (w439130.v447140.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (w439130.v447140.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (w439130.v447140.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [w439130.v447140.wt]
  rw [w652651, ← mem_weightedHomogeneousSubmodule] at *
  exact Submodule.sub_mem _ h1 h2

theorem w493172 {a b E w : ℕ} {g : w669257 p} {f : w101355 p}
    (hg : g.IsWeightedHomogeneous (w439130.v447140.wt a b) w) (hf : w239030 p a b E f) :
    w239030 p a b (E + w) (Polynomial.C g * f) := by
  intro j
  rw [Polynomial.coeff_C_mul]
  obtain ⟨h1, h2⟩ := hf j
  by_cases hj : E < p * (a + b) * j
  · rw [h2 hj, mul_zero]
    exact ⟨fun d hd => (hd (by simp)).elim, fun _ => rfl⟩
  · refine ⟨?_, fun h => by omega⟩
    have := hg.mul h1
    convert this using 1
    omega

theorem w802563 {a b E : ℕ} (ha : 0 < a) {f : w101355 p} (hf : w239030 p a b E f) (hE : E < a) :
    w908460 p b f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc : ∀ j, j ≠ 0 → f.coeff j = 0 := by
    intro j hj
    apply (hf j).2
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h2 : a + b ≤ p * (a + b) := Nat.le_mul_of_pos_left _ hp
    have h3 : p * (a + b) ≤ p * (a + b) * j := Nat.le_mul_of_pos_right _ h1
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := by
    ext j : 1
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hc j h
  have hq := (hf 0).1
  have hd : pderiv 0 (f.coeff 0) = 0 := by
    rw [(f.coeff 0).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pderiv_monomial]
    have hw := hq (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [w439130.v447140.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
      mul_zero, Nat.sub_zero] at hw
    have h0 : m 0 = 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · exact h
      · exfalso
        have : a ≤ m 0 * a := Nat.le_mul_of_pos_left a h
        omega
    simp [h0]
  have key : ∀ q : w669257 p, pderiv 0 q = 0 → w908460 p b (Polynomial.C q) = 0 := by
    intro q w190203
    rw [w908460, Polynomial.sum_C_index (by simp), w190203, Polynomial.derivative_C, mul_zero, sub_zero,
      Polynomial.monomial_zero_right]
  rw [hfC]
  exact key _ hd

private theorem w517074 (hN : w732475) {a b E : ℕ} {f : w101355 p} (hf : w239030 p a b E f) (k : ℕ) :
    w239030 p a b (E - k * a) ((w908460 p b)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : E - (k + 1) * a = E - k * a - a := by rw [add_mul, one_mul, Nat.sub_sub]
    rw [e]
    exact (hN p a b (E - k * a) _ 0).1 ih

theorem w122335 (hN : w732475) (b : ℕ) (f : w101355 p) (k : ℕ) :
    ((w908460 p b)^[k] f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ((hN p 0 b 0 _ 0).2.1) ih

theorem w749205 (hI : w952228) {a b r : ℕ} {h : w669257 p} {om Q : w101355 p} (hom : w299659 p a b h om)
    (hQ : w166059 p a b h om r Q) (k : ℕ) : w166059 p a b h om (r - k) ((w908460 p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact hI p a b (r - k) h om _ hom ih

theorem w851926 (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    eval (fun j => (x j : w646443 p)) (w454857 p Φ) = ((eval x Φ : ℤ) : w646443 p) := by
  rw [w454857, eval_map]
  have := eval₂_comp_left (Int.castRingHom (w646443 p)) (RingHom.id ℤ) x Φ
  simpa [Function.comp_def] using this.symm

end

theorem w058636 (w908270 : w366460) (w578988 : v448086) (w526430 : w876595) (w273177 : w533093)
    (w160533 : w783950) (w899762 : w952228) (w184077 : w298411) (w665018 : w831683) (w431653 : w732475)
    (w831037 : w833813) (w864311 : w406868) (w909798 : w137002) (w255992 : w362078) (w675157 : w474073) : w329879 := by
  intro p _ a b δ ν l m Φ x hΦ w926297 hν w729210 hrel hdir hx
  have ha : 0 < a := hΦ.pos
  have hb : 0 < b := lt_of_lt_of_le hΦ.pos hΦ.le
  have hdvd : a * b ∣ δ := w908270 a b δ Φ hΦ
  have w697374 : δ < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have w539633 : b < p := by have := hΦ.w641148; omega
  have w815029 : a * b < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hΦ.w641148; omega) hdvd) w697374
  have w721737 : ¬ (p : ℤ) ∣ x 0 * x 1 := fun h => hx (h.mul_right _)
  have w120671 : w454857 p Φ ≠ 0 := w926297.1.ne_zero
  obtain ⟨T, E, w668389, w725415, w656391⟩ := w578988 a b δ ν p ha hΦ.le hΦ.w073250 hΦ.w641148 hdvd hν w729210
  obtain ⟨Q₁, hQ₁, w791546, w429525, w596523⟩ :=
    w526430 p a b δ E T ν l m Φ ha hb hΦ.w073250 hdvd w697374 hΦ.iso w120671 hrel hdir w725415
  have w097203 := w831037 p a b δ Φ l m hΦ.iso hrel hdir
  have w945379 := w864311 p a b x ha hb hΦ.w073250 w815029 w721737
  have w877264 := w909798 p a b δ Φ x hΦ w926297 w697374 hx
  obtain ⟨i, w518708, w256073, w565560⟩ : ∃ i, i ≤ p - 1 ∧
      w166059 p a b (w454857 p (w652651 a b x)) (w603970 p b (w652651 a b x)) i Q₁ ∧
      ∀ k, i < k → k ≤ p - 1 → ¬ w166059 p a b (w454857 p (w652651 a b x)) (w603970 p b (w652651 a b x)) k Q₁ := by
    classical
    let P : ℕ → Prop := fun k => w166059 p a b (w454857 p (w652651 a b x)) (w603970 p b (w652651 a b x)) k Q₁
    exact ⟨Nat.findGreatest P (p - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) (w160533 p a b _ _ Q₁ w945379),
      fun k hk w999132 => Nat.findGreatest_is_greatest (P := P) hk w999132⟩
  have w438916 : T ≤ (δ + ν + 2) ^ 3 := by
    have : T ≤ 2 * δ * T := Nat.le_mul_of_pos_left T (by have := hΦ.w641148; omega)
    omega
  have w337249 : Q₁.natDegree < p := by
    have : (δ + ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have w215061 := w273177 p a b E Q₁.natDegree 2 ![w454857 p Φ, w454857 p (w652651 a b x)]
    ![w988498 p a b l m Φ, w603970 p b (w652651 a b x)] ![δ, a * b] ![p * ν, i] Q₁ ha hb w539633 hQ₁ rfl w337249 w791546
    (Fin.forall_fin_two.mpr ⟨⟨w470107 hΦ.iso, w097203, w596523⟩,
      ⟨w470107 (w452749 a b x), w945379, w256073⟩⟩)
    (by
      intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact w877264.symm
      · exact w877264
      · exact absurd rfl hst)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at w215061
  obtain ⟨hi1, w148147⟩ := w656391 Q₁.natDegree i w429525 w215061
  have hnot : ¬ w166059 p a b (w454857 p (w652651 a b x)) (w603970 p b (w652651 a b x)) (i + 1) Q₁ :=
    w565560 (i + 1) (Nat.lt_succ_self i) (by omega)
  have hz := w665018 p a b E i x Q₁ ha hb hΦ.w073250 w815029 w721737 w791546 hi1 w256073 hnot
  have w579418 : ∀ f : w101355 p, f = 0 → w271110 p a b x f = 0 := by
    intro f hf
    have := w255992 p a b x 0
    rw [map_zero, map_zero] at this
    rw [hf, this]
  have w133865 : i * a ≤ E := by
    by_contra hlt
    push_neg at hlt
    have hk : E / a < i := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have w245098 : E - E / a * a < a := by
      have h1 := Nat.div_add_mod E a
      have h2 := Nat.mod_lt E ha
      rw [mul_comm] at h1
      omega
    have h0 : (w908460 p b)^[E / a + 1] Q₁ = 0 := by
      rw [Function.iterate_succ_apply']
      exact w802563 ha (w517074 w431653 w791546 (E / a)) w245098
    have w260045 : w908460 p b 0 = 0 := by
      have h := (w431653 p a b 0 0 0).2.2.2
      simpa using h
    have : (w908460 p b)^[i] Q₁ = 0 := by
      have e : i = (i - (E / a + 1)) + (E / a + 1) := by omega
      rw [e, Function.iterate_add_apply, h0]
      exact Function.iterate_fixed w260045 _
    exact hz (w579418 _ this)
  refine ⟨Polynomial.C (w454857 p Φ ^ i) * (w908460 p b)^[i] Q₁, E - i * a + i * δ, T, ?_, w668389, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (w122335 w431653 b Q₁ i) w429525)
  · have hw := (w470107 (p := p) hΦ.iso).pow i
    rw [smul_eq_mul] at hw
    exact w493172 hw (w517074 w431653 w791546 i)
  · have e1 : i * (δ - a) + i * a = i * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by have := hΦ.w641148; omega)]
    have e : E - i * a + i * δ = E + i * (δ - a) := by omega
    rw [e]
    exact w148147
  · have hip : i ≤ p * ν := le_trans (by omega) (Nat.le_mul_of_pos_right p hν)
    have h1 := w749205 w899762 w097203 w596523 i
    have h2 := w184077 p a b (p * ν - i) i (w454857 p Φ) 1 _ _ h1
    rwa [mul_one, Nat.sub_add_cancel hip] at h2
  · have hC : w271110 p a b x (Polynomial.C (w454857 p Φ ^ i)) ≠ 0 := by
      rw [w255992, map_pow, w851926]
      refine pow_ne_zero _ ?_
      rw [Ne, CharP.intCast_eq_zero_iff (w646443 p) p]
      exact fun h => hx (Dvd.dvd.mul_left h _)
    have hmul : w271110 p a b x (Polynomial.C (w454857 p Φ ^ i) * (w908460 p b)^[i] Q₁) =
        w271110 p a b x (Polynomial.C (w454857 p Φ ^ i)) * w271110 p a b x ((w908460 p b)^[i] Q₁) := by
      simp only [w271110, map_mul]
    rw [hmul]
    exact mul_ne_zero hC hz

end w439130.v447140.w851393
