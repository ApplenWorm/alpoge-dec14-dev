import P.M71746
import P.M06951
import P.M79974
set_option autoImplicit false
noncomputable section
namespace w399838.w723684
def w236842 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
end w399838.w723684
namespace w581521.w926680
open Matrix
theorem _root_.w399838.w723684.w799535 (m : ℕ) : w399838.w723684.w236842 (fun h : w190434 => h m) (2 * m + 3) := by
  intro ψ e g B hψ hd w240374 w460208 heB w441559 heψ hr
  obtain ⟨w087246, w094685, w367437, w610954⟩ := w240374
  obtain ⟨w105579, w423175, w968002, w977204⟩ := w460208
  obtain ⟨w745872, w221290, w934394, w523411⟩ := heB
  have h1 : ∀ i j, w095548 w087246 (ψ i j) := fun i j => w224665 (w610954 i j)
  have h2 : ∀ i j, w095548 w105579 (ψ⁻¹ i j) := fun i j => w224665 (w977204 i j)
  have he : ∀ i j, w095548 w745872 (e i j) := fun i j => w224665 (w523411 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, w315725, hxy, hex, w681325, hsum⟩ :=
    w455943 ψ w087246 w105579 w094685 w423175 hψ hd h1 h2 m e w745872 w221290 hrm w441559 heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have w206190 : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, w882867, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [w315725]
    · rw [w770178 hψ, neg_neg, hxy]; simp [eq_comm]
  have w209487 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, w092989, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have w572075 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have w513829 : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [w513829]
    ext a b
    rw [w730064]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using w315725 l l'
    · rw [w770178 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [w206190, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [w206190, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← w209487]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have w080042 : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [w209487]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have w480655 : 0 < w745872 * (w087246 * w105579) ^ m * w105579 * w087246 := by positivity
  have w713750 : w745872 * (w087246 * w105579) ^ m * w105579 * w087246 ≤ (B + 2) ^ (2 * m + 3) := by
    calc w745872 * (w087246 * w105579) ^ m * w105579 * w087246 ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', w206190, w209487, w572075, ⟨_, w480655, w713750, fun a j => ?_⟩, ⟨_, w480655, w713750, fun i a => ?_⟩⟩
  · apply w320853 w480655
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact w378196 ⟨w745872 * (w087246 * w105579) ^ m * w105579, by ring⟩ (w807607 (x l) ψ (hxi l) h1 j)
    · exact w572052 (w807607 (y l) ψ (hyi l) h1 j)
  · apply w320853 w480655
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact w378196 ⟨w087246, rfl⟩ (hyi l i)
    · exact w378196 (one_dvd _) (hxi l i)
end w581521.w926680
namespace w399838.w723684
open w581521 w581521.w569026 w581521.w569026.w023594 Matrix Finset Polynomial
def w719490 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
section
variable {f g : ℕ → ℕ} {a b : ℕ}
theorem w719490.const (n : ℕ) : w719490 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem w719490.v011996 : w719490 1 fun Y => Y := fun _ _ => (pow_one _).ge
theorem w719490.mul (ha : w719490 a f) (hb : w719490 b g) : w719490 (a + b) fun Y => f Y * g Y := fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)
theorem w719490.add (ha : w719490 a f) (hb : w719490 b g) : w719490 (a + b + 1) fun Y => f Y + g Y := fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega
theorem w719490.pow (n : ℕ) (ha : w719490 a f) : w719490 (a * n) fun Y => f Y ^ n := fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n
end
def w219224 (m d : ℕ) : ℕ := ((m.factorial + 4 * m + (1 + 1)) * d * 7 * (2 * d + 2) + 2 + 1) * (2 * d + 3 + 1) * (6 * d + 8) +
  (m.factorial + 4 * m + (1 + 1)) * d + 1 + ((((m.factorial + 4 * m + (1 + 1)) * 2 + 2) * m + 2 + 1) * (2 * m + 3 + (d + 2)) * (6 * d + 8) +
    (m.factorial + 4 * m + (1 + 1)) + 1) + 1

end w399838.w723684
namespace w581521.w569026.w023594
open w399838.w723684 Matrix Finset Polynomial
theorem _root_.w399838.w723684.w226459 (m d : ℕ) : ∀ c ≥ w219224 m d * 5 * 4, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    v201174 a = d → ψᵀ = -ψ → ψ.det ≠ 0 → w325014 ψ a (-a) → Irreducible (minpoly ℚ a) → w806956 X ψ → w806956 X ψ⁻¹ → w806956 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, w544874 Q ∧ w325014 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ w544874 (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), w544874 Q → j * R a = R a * j → w325014 (R ψ) j (-j) → (∀ i, v413950 ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + v201174 a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        v426013 ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  have s1 : w375444 d (2 * d + 3) := w799535 d
  have s2 : w375444 m (2 * m + 3) := w799535 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : w719490 (m.factorial + 4 * m + (1 + 1)) t := ht ▸ (w719490.const _).mul (w719490.v011996.mul w719490.v011996)
  have hk : w719490 (w219224 m d) _ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (2 * d + 3 + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (2 * m + 3 + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => w883369 (hk Y h)
  generalize w219224 m d = k, 2 * d + 3 = c₁, 2 * m + 3 = c₂ at *
  rintro c hc ψ a X u rfl hψ u0 w537118 ir w655906 w060044 w015032 ta hu ⟨Q₀, q0, w087246⟩
  have d0 : 0 < v201174 a := ir.natDegree_pos
  have : NeZero (v201174 a) := ⟨d0.ne'⟩
  have w293545 : v201174 a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have w085608 := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have w309973 := Nat.factorial_le w293545
  obtain ⟨C, w849597, w484959⟩ := comp ir w015032
  obtain ⟨Y₀, w253539, -⟩ := w263977 ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have w595371 : R a * R (w463370 a 1) = R (w463370 a 1) * R C := by simpa using congrArg R (w484959 1)
  have w093081 : w142759 (R C) := fun l => by
    have e : ∀ l : Fin (v201174 a), R (w463370 a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← w791815]; simp [R, w463370, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← w588463 w253539, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (w463370 a 1) = R (w463370 a 1) * R C ^ l.1 by
        simpa using w144029 w595371 (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      w588463 w253539, Matrix.one_mul]
  have hG := q0.pull (w588463 w253539)
  have b := w087246.v024928 w595371
  have o : v522024 ((R (w463370 a 1))ᵀ * Q₀ * R (w463370 a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← w595371, ← mulVec_mulVec]
    exact (q0.v840495 w087246).2.mono q0 (by rw [neg_mul, trace_neg, ← v808235, w036623]; exact_mod_cast ta) _
  have w525304 : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.w058865 (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ w293545).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have w450018 : ∀ i, u i * R (w463370 a 1) = R (w463370 a 1) * aeval (R C) (P i) := fun i => hP i ▸ w144029 w595371 _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨w144029 rfl _, v745273 (w588463 w253539) (by
    rw [← Matrix.mul_assoc, ← w450018, Matrix.mul_assoc, ← w450018, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (v201174 a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, w823203⟩ := tb _ le_rfl
  have w450000 := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 w066881 w894543 using v452872 s1 (g2.trans (two_mul g).symm) w849597 w093081 hG b (w525304 _ w823203) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => w381933 ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (w847820 w849597 w093081 hG b (w525304 _ w823203) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (w066881 _ (hp i))
      (w894543 _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨w748634, w874698, w673434⟩ := tb (X + B + 2) (by omega)
  have w456038 := (hk (X + B + 2) (by omega)).2.2.2
  have w475049 := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have w105799 : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) w874698
  obtain ⟨φ, φ', a1, a2, a3, w560602, w531508⟩ := v537254 (W := (X + B + 2) ^ k) (T := t (X + B + 2)) w093081 hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans w475049))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans w475049)) (by simp; omega) (le_trans (by nlinarith) w874698) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := v532100 s2 ir w015032 hψ u0 w537118 (g2.trans (two_mul g).symm) w484959 w093081 (w525304 _ (w673434.trans w105799)) (w655906.mono (t8.trans w105799))
        (w060044.mono (t8.trans w105799)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [v745273 (w588463 w253539) ((w450018 0).symm.trans (z.1 ▸ w450018 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, w560602, w531508.trans (Nat.cast_le.2 l)⟩

end w581521.w569026.w023594
namespace w399838.w723684
open w581521 w581521.w569026 w581521.w569026.w023594 Matrix
theorem w458241 (m : ℕ) : w236842 (fun h : w769723 => h m) (w219224 m m * 5 * 4) := fun ψ a X u h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 ⟨Q₀, q0, w087246⟩ => by
  have l : v201174 a ≤ m := (Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq
    ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))
  obtain ⟨g, w656176, U, Z, z, k⟩ := w226459 m (v201174 a) (w219224 m m * 5 * 4) (by unfold w219224; gcongr) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 w911673 h7 w376869 w004267 ⟨Q₀, w401246.1 q0, w087246.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ w810138.w499241 g, w810138.w040329 τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := w038768 (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (w401246.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, w656176, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 w042049 w182631 w682313 w734003 w868376 => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, w560602, w531508⟩ := k Q j e B (w401246.1 p1) p2 ((eq_neg_of_add_eq_zero_left w042049).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := w182631 i; ⟨a, b, c, d, f, g, h⟩) w682313 w734003 w868376
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact w560602, by exact_mod_cast w531508⟩

section
open w060607
variable {j S a b : ℕ}
def v080436 (j S a : ℕ) : Prop := a ≤ w857491^[j] S
theorem v080436.at (h : a ≤ S) : v080436 j S a := h.trans (w180749 j S)
theorem v080436.mul (h : v080436 j S a) (k : v080436 j S b) : v080436 (j + 1) S (a * b) := (v904578 h k).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem v080436.add (h : v080436 j S a) (k : v080436 j S b) : v080436 (j + 1) S (a + b) :=
  (le_trans (by unfold v080436 at h k; nlinarith) (w060607.v032406 _)).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem v080436.v236714 (h : a ≤ S) : v080436 (j + 1) S a.factorial := ((w414567 a).trans (w369498 h)).trans (w180749 j _)
theorem w003176 {m : ℕ} (b : w524132 S) (l : m ≤ S) : w219224 m m * 5 * 4 ≤ A 1 S := by
  refine le_trans (?_ : v080436 30 S _) (w461592 b)
  unfold w219224
  unfold w524132 at b
  repeat' first | exact v080436.at (by omega) | exact v080436.v236714 l | apply v080436.mul | apply v080436.add
theorem w730204 (m S : ℕ) (b : w524132 S) (l : m ≤ S) : ∃ c ≤ A 1 S, w236842 (fun h : w769723 => h m) c := ⟨_, w003176 b l, w458241 m⟩
end
end w399838.w723684
