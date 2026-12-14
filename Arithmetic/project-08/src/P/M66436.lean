module
public import P.M00728
public import P.M27726
public import P.M76217
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w214750.v131027
open w439130.V.w564828.w772755 (v333374 v440608)
open w439130.V.w564828.w772755.w137641

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, w586498 hb hg, he⟩

private theorem w730633 (q : ℚ) : 0 ≤ ht q := by
  rw [w480405]; exact Real.log_natCast_nonneg _

private theorem w594278 {X : w289150} {g g' e e' : ℕ} {J : ℝ} (h : X.w131981 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.w131981 g' e' J := by
  unfold w289150.w131981 w289150.v074912 w289150.w639170 w289150.v665907 at h ⊢
  obtain ⟨hs, hT, w721173, hgen⟩ := h
  have w513829 : (0 : ℝ) ≤ J := (Nat.cast_nonneg e).trans w721173.1
  have w939040 : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heR : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨⟨hs.indep, hs.base, hs.top, hs.card_le.trans hg, fun j => w968506 (hs.size.1 j) hg,
    fun l => w968506 (hs.size.2.1 l) hg, fun i => w968506 (hs.size.2.2 i) hg⟩,
    ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right w939040 w513829),
      fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right w939040 w513829)⟩,
    ⟨heR.trans w721173.1, fun k => (mul_le_mul_of_nonneg_right heR (w730633 _)).trans (w721173.2 k)⟩,
    fun f hf => hgen f (w968506 hf he)⟩

private theorem w921950 {K : Type} [Field K] (z : v294081 K ℚ) {N : ℕ} (u : Fin N → K)
    (hu : ∀ l, u l ∈ z.A) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval u P ∈ z.A ∧
      z.val (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun l => z.val (u l)) P := by
  induction P using MvPolynomial.induction_on
  next c =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A c, w439130.v262029.w374723.w374404.v245946 z c⟩
  next p q hp hq =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by
      rw [w439130.v262029.w374723.w374404.v854966 z hp.1 hq.1, hp.2, hq.2]⟩
  next p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu n), by
      rw [w439130.v262029.w374723.w374404.v939105 z hp.1 (hu n), hp.2]⟩

private theorem w218533 {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (q : Fin N → ℚ) (d : ℕ) (B : ℝ)
    (hd : P.totalDegree ≤ d) (hq : ∀ n, ht (q n) ≤ B) :
    w349075 ((∏ n, ((q n).den : ℚ) ^ d) * MvPolynomial.aeval q P)
      ((∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * Real.exp B ^ (N * d)) := by
  classical
  have hsum : MvPolynomial.aeval q P = ∑ α ∈ P.support, (P.coeff α : ℚ) * ∏ n, q n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine w349075.v078602 P.support
    (fun α => (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n))
    (fun α => ((P.coeff α).natAbs : ℝ) * Real.exp B ^ (N * d)) fun α hα => ?_
  have w970509 : ∀ n, α n ≤ d := fun n => (MvPolynomial.monomial_le_degreeOf n hα).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ n).trans hd)
  have hsplit : (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n) =
      (P.coeff α : ℚ) * ∏ n, (((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n) := by
    have h : ∀ n, ((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n =
        ((q n).den : ℚ) ^ d * q n ^ α n := by
      intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (w970509 n)]
    simp_rw [h, Finset.prod_mul_distrib]
    ring
  have w354342 : Real.exp B ^ (N * d) = ∏ n : Fin N, (Real.exp B ^ (d - α n) * Real.exp B ^ α n) := by
    rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (w970509 n), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
  rw [hsplit, w354342]
  refine w349075.mul ⟨P.coeff α, rfl, by rw [Nat.cast_natAbs, Int.cast_abs]⟩
    (w349075.v227210 _ _ _ fun n _ => ?_)
  exact (((w349075.natCast _).mono ((w840367 _).trans (Real.exp_le_exp.2 (hq n)))).pow _).mul
    (((w754645 _).mono (Real.exp_le_exp.2 (hq n))).pow _)

private theorem v005872 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G' g ∧
    g + 1 + G (g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g +
      g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g)) ≤ G' g ∧
    G (G g) ≤ G' g := by
  have h := hL.1
  have e1 : g + 1 ≤ G^[1] g := h.v269580 g
  have w791086 : G g ≤ G^[1] g := le_rfl
  have g1 : g ≤ G^[1] g := h.w016201 1 g
  have c1 : G (G g) ≤ G^[2] g := le_rfl
  have e2 : G g * g ≤ G^[2] g := h.v904578 w791086 g1
  have w915672 : g + 1 + G g * g ≤ G^[3] g := h.v707039 (h.up (j := 2) e1 (by norm_num)) e2
  have w258653 : G g * (g + 1 + G g * g) ≤ G^[4] g := h.v904578 (h.up (j := 3) w791086 (by norm_num)) w915672
  have w743280 : G g * (g + 1 + G g * g) * G (G g) ≤ G^[5] g :=
    h.v904578 w258653 (h.up (j := 4) c1 (by norm_num))
  have w057528 : 2 ≤ G^[5] g := by have := h.w877084 5 g; omega
  have w399601 : G g * (g + 1 + G g * g) * G (G g) + 2 ≤ G^[6] g := h.v707039 w743280 w057528
  have p2 : (g + 1) ^ g ≤ G^[2] g := h.v049081 e1 g1
  have w839076 : (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[7] g :=
    h.v904578 w399601 (h.up (j := 6) p2 (by norm_num))
  have w205812 : g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g) ≤ G^[8] g :=
    h.v904578 (h.up (j := 7) g1 (by norm_num)) w839076
  have s2 : g + (g + 1) ≤ G^[2] g := h.v707039 g1 e1
  have w228407 : g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[8] g :=
    h.v707039 (h.up (j := 7) s2 (by norm_num)) w839076
  have w092168 := h.v707039 w228407 w205812
  have w976532 := h.v073861 w092168
  have w302917 := h.v707039 (h.up (j := 10) e1 (by norm_num)) w976532
  exact ⟨hL.le w839076 (by norm_num), hL.le w302917 (by norm_num), hL.le c1 (by norm_num)⟩

theorem w246301 : w324656 := by
  intro G G' hL values w406510 degree g
  classical
  obtain ⟨w009056, hbG, w344235⟩ := v005872 hL g
  have hmono : Monotone G := hL.1.1
  set c1 : ℕ := G (G g) with hc1
  set w915672 : ℕ := g + 1 + G g * g with hc3
  set w936480 : ℕ := G g * w915672 * c1 with w426712
  set k : ℕ := (w936480 + 2) * (g + 1) ^ g with hk
  set w929335 : ℕ := G (g + (g + 1) + k + g * k) with w075897
  have w532320 : 0 < k := by positivity
  refine ⟨k, w009056, w532320, fun X r v i J w262821 w559697 hcomm => ?_⟩
  have hr : X.v074912 g ∧ X.w639170 g J ∧ X.v665907 (G' g) J ∧ w845992 (G' g) X.y X.z := w262821
  have w240261 : v686540 g X.tov386368 X.y X.c X.w := hr.1
  have w513829 : ((G' g : ℕ) : ℝ) ≤ J := hr.2.2.1.1
  have w632629 : 0 ≤ J := (Nat.cast_nonneg _).trans w513829
  have w840286 : r ≤ g := by
    have h1 := (w406510 X g (Fin r) v hr.1 w559697).1
    have h2 := w240261.card_le
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨N, u, hN, hu, hP⟩ := degree X r g v hr.1 w559697
  have w257488 : X.w131981 (G g) (G (G g)) J := w594278 w262821 (hL.1.v269580 g).le w344235
  have w093507 : w845992 (G (G g)) X.y X.z := w257488.2.2.2
  have w107972 : ∀ l, u l ∈ X.z.A ∧ ht (X.z.val (u l)) ≤ (c1 : ℝ) * J := fun l =>
    ⟨w093507 (u l) (w968506 (hu l) (hL.1.v269580 _).le),
      ((values X (G g) J).2 w257488 (u l) (hu l)).2.1⟩
  let x : (Fin r → Fin (g * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, v655071 p.2 j = e j then
      v333374 (v ∘ h.choose.2) (v440608 (X.T ∘ i) b) else 0
  have hx : ∀ m < g * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b,
      v333374 (v ∘ a) (v440608 (X.T ∘ i) b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (g * k) := fun j => ⟨v655071 a j, (v708517 a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, v655071 p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = v333374 (v ∘ h.choose.2) (v440608 (X.T ∘ i) b) := by
      simp only [x, dite_eq_left h]
    rw [hxe, w383907 v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hPx : ∀ e b, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ w915672 * k ∧
      ∑ α ∈ P.support, (P.coeff α).natAbs ≤ 2 ^ w929335 ∧ MvPolynomial.aeval u P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, v655071 p.2 j = e j
    · obtain ⟨P, w513159, hPb, hPe⟩ := hP (r + 1) k h.choose.1 i h.choose.2 b
      have hm : (h.choose.1 : ℕ) < g * k := h.choose.1.2
      refine ⟨P, w513159.trans ?_, hPb.2.trans (Nat.pow_le_pow_right two_pos (hmono ?_)), ?_⟩
      · calc (r + 1) * k + G g * (h.choose.1 : ℕ) ≤ (g + 1) * k + G g * (g * k) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hm.le)
          _ = w915672 * k := by rw [hc3]; ring_nf
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (by omega) g) k) hm.le
      · rw [hPe]; simp only [x, dite_eq_left h]
    · exact ⟨0, by simp, by simp, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P w513159 hPc hPe using hPx
  set Δ : ℚ := ∏ l, ((X.z.val (u l)).den : ℚ) ^ (w915672 * k) with hΔ
  have w647932 : Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Rat.den_nz _))
  have hvx : ∀ e b, X.z.val (x e b) = MvPolynomial.aeval (fun l => X.z.val (u l)) (P e b) :=
    fun e b => by rw [← hPe e b]; exact (w921950 X.z u (fun l => (w107972 l).1) (P e b)).2
  set B : ℝ := w929335 + w936480 * k * J with hB
  have hB0 : 0 ≤ B := by positivity
  have hentry : ∀ e b, w349075 (Δ * X.z.val (x e b)) (Real.exp B) := by
    intro e b
    rw [hvx]
    refine (w218533 (P e b) _ (w915672 * k) (c1 * J) (w513159 e b) fun l => (w107972 l).2).mono ?_
    have hc : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ Real.exp w929335 := by
      have h1 : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ (2 : ℝ) ^ w929335 := by
        exact_mod_cast hPc e b
      refine h1.trans ?_
      calc (2 : ℝ) ^ w929335 ≤ Real.exp 1 ^ w929335 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
        _ = Real.exp w929335 := by rw [← Real.exp_nat_mul, mul_one]
    have he : Real.exp (c1 * J) ^ (N * (w915672 * k)) ≤ Real.exp (w936480 * k * J) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have w751008 : (N : ℝ) ≤ G g := by exact_mod_cast hN
      have h0 : 0 ≤ (w915672 : ℝ) * k * (c1 * J) := by positivity
      rw [w426712]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right w751008 h0]
    calc _ ≤ Real.exp w929335 * Real.exp (w936480 * k * J) :=
          mul_le_mul hc he (by positivity) (by positivity)
      _ = Real.exp B := by rw [← Real.exp_add]
  let M : Matrix (Fin r → Fin (g * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hentry e b).choose
  have w775561 : ∀ e b, (M e b : ℚ) = Δ * X.z.val (x e b) := fun e b => (hentry e b).choose_spec.1
  have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B := fun e b => (hentry e b).choose_spec.2
  have w083233 : (w936480 + 2) * (g * k) ^ r ≤ k ^ (r + 1) := by
    have hg : g ^ r ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (Nat.le_succ g) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos g) w840286)
    calc (w936480 + 2) * (g * k) ^ r = (w936480 + 2) * g ^ r * k ^ r := by ring_nf
      _ ≤ (w936480 + 2) * (g + 1) ^ g * k ^ r := Nat.mul_le_mul_right _     (Nat.mul_le_mul_left _ hg)
      _ = k ^ (r + 1) := by rw [hk]; ring_nf
  have w165528 : Fintype.card (Fin r → Fin (g * k)) = (g * k) ^ r := by simp
  have w104130 : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  have hlt : (g * k) ^ r < k ^ (r + 1) := by
    have : 0 < k ^ (r + 1) := pow_pos w532320 _
    rcases Nat.eq_zero_or_pos ((g * k) ^ r) with h0 | h0
    · omega
    · nlinarith [Nat.zero_le (w936480 * (g * k) ^ r)]
  have hsize : (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B) ≤
      (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) := by
    have w911481 : ((w936480 : ℝ) + 2) * (((g * k) ^ r : ℕ) : ℝ) ≤ ((k ^ (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast w083233
    have w221876 : (0 : ℝ) ≤ (((g * k) ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast w532320
    have w463900 : Real.log ((k ^ (r + 1) : ℕ) : ℝ) ≤ (g + 1) * k := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.succ_le_succ w840286
      have h3 : 0 ≤ Real.log k := Real.log_nonneg w578897
      have h4 : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul h2 h1 h3 (by positivity)]
    have w783468 : (g : ℝ) + 1 + w929335 ≤ J := by
      have : ((g + 1 + w929335 : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hbG
      push_cast at this
      linarith
    have w492424 : 0 ≤ (k : ℝ) * J := by positivity
    have w144602 : (0 : ℝ) ≤ w929335 := Nat.cast_nonneg _
    have w623877 : ((g : ℝ) + 1) * k + w929335 ≤ k * J := by
      nlinarith [mul_le_mul_of_nonneg_left w783468 (by positivity : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_right w578897 w144602]
    have hL' : Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B ≤ ((w936480 : ℝ) + 1) * (k * J) := by
      rw [hB]; nlinarith
    calc (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B)
        ≤ (((g * k) ^ r : ℕ) : ℝ) * (((w936480 : ℝ) + 1) * (k * J)) := mul_le_mul_of_nonneg_left hL' w221876
      _ = ((w936480 : ℝ) + 1) * (((g * k) ^ r : ℕ) : ℝ) * (k * J) := by ring_nf
      _ ≤ (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) :=
          mul_le_mul_of_nonneg_right (by linarith) w492424
  obtain ⟨t, w846707, w245137, w802162⟩ := w650659 M B (k * J) hB0 hMb
    (by rw [w165528, w104130]; exact hlt) (by rw [w165528, w104130]; exact hsize)
  refine ⟨fun b => (t b : ℚ), fun h => w846707 (funext fun b => by have := congrFun h b; simpa using this), ?_, ?_⟩
  · intro w b
    cases w with
    | none => simpa [w440787, bound] using w802162 b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (t b)
      simp only [w440787, bound, Option.elim]
      exact_mod_cast this
  · intro m hm a
    obtain ⟨e, he⟩ := hx m hm a
    have h := congrFun w245137 e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Δ * ∑ b, (t b : ℚ) * X.z.val (x e b) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * t b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [w775561]
      ring_nf
    rw [show (∑ b, (t b : ℚ) * X.z.val (v333374 (v ∘ a) (v440608 (X.T ∘ i) b))) =
        ∑ b, (t b : ℚ) * X.z.val (x e b) from Finset.sum_congr rfl fun b _ => by rw [he b]]
    exact (mul_eq_zero.1 h').resolve_left w647932

end w439130.V.w214750.w772755
