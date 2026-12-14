module
public import P.M66931
import P.M35996
import P.M83746
import P.M17209

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.V.w052580 w439130.v875870 w439130.w056610 Real

section Value
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

private theorem v767216 : z.val 0 = 0 := by
  rw [w637777.w557432 z z.A.zero_mem]
  exact map_zero z.φ

private theorem v511997 : z.val 1 = 1 := by
  rw [w637777.w557432 z z.A.one_mem]
  exact map_one z.φ

private theorem v854966 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [w637777.w557432 z ha, w637777.w557432 z hc, w637777.w557432 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem v286949 {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [w637777.w557432 z ha, w637777.w557432 z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem w427006 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, w637777.w557432 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (w637777.w557432 z (hf i)).symm

private theorem w713715 {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← w637777.v939105 z ha hai, mul_inv_cancel₀ h0, v511997]

end Value

section Norms
variable (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
include hL

private theorem v760769 : w.norm 1 = 1 := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h := ((hL F).1 w 1 1).1
  rw [one_mul] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem v750086 (x y : F) : w.norm (x * y) = w.norm x * w.norm y := ((hL F).1 w x y).1

private theorem v034326 (x : F) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← v750086 hL, neg_mul_neg, one_mul, v760769 hL]
  have h0 : 0 ≤ w.norm (-1) := ((hL F).1 w (-1) 0).2.2.1
  have hm : w.norm (-1) = 1 := by nlinarith
  rw [neg_eq_neg_one_mul, v750086 hL, hm, one_mul]

private theorem v544192 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  let φ : F →* ℝ := { toFun := w.norm, map_one' := v760769 hL w, map_mul' := v750086 hL w }
  exact map_prod φ f Finset.univ

private theorem w616715 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

private theorem w312872 (N : ℕ+) (k : ℕ) : w.bound (N ^ k) = w.bound N ^ k := by
  induction k with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    have h1 : 1 ≤ w.bound 1 := ((hL F).2.1 w 1 1).1
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, ((hL F).2.1 w _ N).2.1, ih, pow_succ]

private theorem w965201 (h2 : w.bound 2 = 1) {y : F} (hy : w.norm y < 1) : w.norm (1 + y) = 1 := by
  have hu : ∀ a c : F, w.norm (a + c) ≤ max (w.norm a) (w.norm c) := fun a c => by
    have h := ((hL F).1 w a c).2.2.2.2
    rwa [h2, one_mul] at h
  refine le_antisymm ((hu 1 y).trans (by rw [v760769 hL]; exact max_le le_rfl hy.le)) ?_
  have h := hu (1 + y) (-y)
  rw [add_neg_cancel_right, v760769 hL, v034326 hL] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

end Norms

private theorem w589636 (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem w920379 {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem w132645 {F ι : Type} [Field F] [NumberField F] (hL : w110534) (w : w877358 F) (u : ι → F) :
    0 ≤ w625083 w u ∧ w625083 w u ≤ w.w370835 := by
  have h0 : 0 ≤ w.w370835 := ((hL F).2.1 w 1 1).2.2.1
  unfold w625083
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def w772364 {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private def w720771 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    w198150 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem w642346 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) (l : Fin P.n) (c : Fin 3) :
    w854558 (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ w854558 (G^[2] g) (P.x ∘ T) (w552718.w869073 (P.x (T l)) c) ∧
      w854558 (G^[3] g) (P.x ∘ T) (w552718.w869073 (P.x (T l)) c)⁻¹ := by
  let E := w720771 P T hP.2.1
  have hτ : w854558 g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hS.1 E g _ _ hτ hτ
  have hinv : w854558 (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : w854558 (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have w839725 : g ≤ G g := (hG.v269580 g).le
  have w688451 : G^[2] g = G (G g) := rfl
  have w626430 : G^[3] g = G (G (G g)) := rfl
  have hu : w854558 (G^[2] g) E.y (w552718.w869073 (P.x (T l)) c) := by
    rw [w688451]
    have ha := (hS.1 E (G g) _ _ h1 (w637777.w968506 w839725 hτ)).1
    have hb := (hS.1 E (G g) _ _ h1 hinv).1
    have hc := w637777.w968506 (w839725.trans (hG.v269580 (G g)).le) hτ
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  rw [w626430]
  exact (hS.1 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem w104345 (hL : w110534) {K F : Type} [Field K] [Field F] [NumberField F]
    (z : v294081 K F) (w : w877358 F) (h2 : w.bound 2 = 1) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, w.norm (z.val (w552718.w869073 x c)) = 1 ∧ w772364 x c ∈ z.A ∧
      0 < w.norm (z.val (w772364 x c)) ∧ -log (w.norm (z.val (w772364 x c))) ≤ 2 * log⁺ (w.norm (z.val x)) := by
  have w313712 : w.norm (z.val 1) = 1 := by rw [v511997, v760769 hL]
  have w618899 : 0 ≤ log⁺ (w.norm (z.val x)) := posLog_nonneg
  have hn : w.norm (z.val x) * w.norm (z.val x⁻¹) = 1 := by
    rw [← v750086 hL, w713715 z hx hxi hx0, v760769 hL]
  rcases lt_trichotomy (w.norm (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show w772364 x 1 = 1 from rfl, w313712]; norm_num, ?_⟩
    · change w.norm (z.val (1 + x)) = 1
      rw [v854966 z z.A.one_mem hx, v511997]
      exact w965201 hL w h2 h
    · rw [show w772364 x 1 = 1 from rfl, w313712, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show w772364 x 0 = 1 from rfl, w313712]; norm_num, ?_⟩
    rw [show w772364 x 0 = 1 from rfl, w313712, log_one]; linarith
  · have hpos : 0 < w.norm (z.val x) := zero_lt_one.trans h
    have hi : w.norm (z.val x⁻¹) = (w.norm (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have w425870 : w.norm (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : w772364 x 2 = -(x⁻¹ * x⁻¹) := by simp [w772364, sq]
    have w044520 : w.norm (z.val (w772364 x 2)) = (w.norm (z.val x))⁻¹ * (w.norm (z.val x))⁻¹ := by
      rw [hf, v286949 z (z.A.mul_mem hxi hxi), v034326 hL, w637777.v939105 z hxi hxi, v750086 hL, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [w044520]; positivity, ?_⟩
    · change w.norm (z.val (1 + x⁻¹)) = 1
      rw [v854966 z z.A.one_mem hxi, v511997]
      exact w965201 hL w h2 w425870
    · rw [w044520, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := w920379 (x := w.norm (z.val x))
      linarith

private theorem w110463 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : w798481.w360299 P T)
    (c : Fin P.n → Fin 3) : P.w965591 (fun l => w552718.w869073 (P.x (T l)) (c l)) =
      ∏ l, w772364 (P.x (T l)) (c l) * (w552718.w869073 (P.x (T l)) (c l))⁻¹ := by
  rw [Pair.w965591, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  rw [w552718.w871413, hD i j]
  split_ifs with h
  · subst h; simp [w772364, div_eq_mul_inv]
  · simp

private theorem w675255 (hL : w110534) {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) (hD : w798481.w360299 P T) {F : Type} [Field F]
    [NumberField F] (z : v294081 P.K F) (hz : w845992 (G^[3] g) (P.x ∘ T) z) (w : w877358 F) (h2 : w.bound 2 = 1) :
    ∃ u : Fin P.n → P.K, w012146 (G^[2] g) P T u ∧ (∀ l, w.norm (z.val (u l)) = 1) ∧
      0 < w.norm (z.val (P.w965591 u)) ∧
        -log (w.norm (z.val (P.w965591 u))) ≤ 2 * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := by
  have w436030 : g ≤ G^[3] g := hG.w016201 3 g
  have w735694 : G g ≤ G^[3] g := hG.w324033 (i := 1) (by norm_num) le_rfl
  have w707153 : G^[2] g ≤ G^[3] g := hG.w324033 (by norm_num) le_rfl
  have w336141 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (w637777.w968506 w436030 (hP.2.2.1 (T l)))
  have w211824 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (w637777.w968506 w735694 (w642346 hG hS hP l 0).1)
  choose c hc using fun l => w104345 hL z w h2 (w336141 l) (w211824 l) (P.x_ne (T l))
  have w240261 := fun l => w642346 hG hS hP l (c l)
  have w598513 : ∀ l, w552718.w869073 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (w637777.w968506 w707153 (w240261 l).2.1)
  have w167023 : ∀ l, (w552718.w869073 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (w240261 l).2.2
  have w510773 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
  have hu0 : ∀ l, w552718.w869073 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, v767216, w510773] at h
    exact zero_ne_one h
  have hfA : ∀ l, w772364 (P.x (T l)) (c l) * (w552718.w869073 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (w167023 l)
  have hnorm : w.norm (z.val (P.w965591 fun l => w552718.w869073 (P.x (T l)) (c l))) =
      ∏ l, w.norm (z.val (w772364 (P.x (T l)) (c l))) := by
    rw [w110463 hD c, w427006 z _ hfA, v544192 hL]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [w637777.v939105 z (hc l).2.1 (w167023 l), v750086 hL]
    have hinv : w.norm (z.val (w552718.w869073 (P.x (T l)) (c l))) *
        w.norm (z.val (w552718.w869073 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← v750086 hL, w713715 z (w598513 l) (w167023 l) (hu0 l), v760769 hL]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < w.norm (z.val (P.w965591 fun l => w552718.w869073 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => w552718.w869073 (P.x (T l)) (c l), ⟨fun l => (w240261 l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, v767216, w510773] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem w533569 {β j B₀ B c Q : ℝ} (e : ℕ) (hB₀ : 0 < B₀) (h : 1 ≤ B₀ * (β * j ^ e))
    (hc : e * c + log B₀ ≤ log B + Q) : -log β ≤ e * (log j - c) + log B + Q := by
  have hpos : 0 < B₀ * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB₀.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [mul_sub]
  linarith

private theorem w306189 {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [sub_zero]
  linarith

private theorem w114513 {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (w095346 : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (w619423 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) w095346) h
  rw [log_mul (exp_pos _).ne' w095346.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact w920379
  rw [sub_zero]
  nlinarith

theorem w383350 : w129071 := by
  intro hL G G' hG hS w239323 hR g P T e s t b hreg F _ _ z w hz ht
  obtain ⟨hP, hD, hs, he, htS, w418262, w055743, w157548⟩ := hreg
  have w926297 := hG.1
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have w618864 : g ≤ G^[2] g := w926297.w016201 2 g
  have w780672 : g + 1 ≤ G^[2] g := by have := w926297.w877084 2 g; omega
  have w624352 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hGG' : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
  have h3 : G^[3] g ≤ G' g := hG.le le_rfl (by norm_num)
  have hmul : (e + 1) * G (G^[2] g) ≤ G' g := by
    have h1 : e + 1 ≤ G^[3] g := by have := w926297.w877084 3 g; omega
    exact hG.le (w926297.v904578 h1 w624352.le) (by norm_num)
  have hB1 : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have w837082 : ∀ {N N' : ℕ+}, (N : ℕ) ∣ N' → log (w.bound N) ≤ log (w.bound N') := fun h =>
    log_le_log (zero_lt_one.trans_le (hB1 _)) (w616715 hL w h)
  have w338890 : log (w.bound (v038148 (G g))) ≤ log (w.bound (v038148 (G' g))) :=
    w837082 (Nat.factorial_dvd_factorial hGG')
  have w580327 : log (w.bound (v038148 (G g))) ≤ log (w.bound (v038148 (G (G^[2] g)))) :=
    w837082 (Nat.factorial_dvd_factorial (w926297.1 w618864))
  have hNB : (e + 1) * log (w.bound (v038148 (G (G^[2] g)))) ≤ log (w.bound (v038148 (G' g))) := by
    have h := w837082 (N := v038148 (G (G^[2] g)) ^ (e + 1)) (N' := v038148 (G' g))
      (by rw [PNat.pow_coe]
          exact (w589636 (G (G^[2] g)) (e + 1)).trans (Nat.factorial_dvd_factorial hmul))
    rw [w312872 hL, log_pow] at h
    push_cast at h
    exact h
  have w663595 : 0 ≤ log (w.bound (v038148 (G' g))) := log_nonneg (hB1 _)
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) (by positivity)
  obtain ⟨w871664, i₀, hsA, w817069, hA⟩ := w239323 g P T s 1 e t (fun _ => b) hP hD hs hg he htS (fun _ => w418262) ⟨0, w055743⟩
    (fun O hO hc => by obtain ⟨u, -, hu⟩ := w157548 O hO hc; exact ⟨u, 0, hu⟩) F z w
    (fun f hf => hz f (w637777.w968506 hGG' hf)) (fun j => (ht j).trans (hB1 _))
  have hfin : (e : ℝ) * w625083 w (z.val ∘ w871664) + log (w.bound (v038148 (G g))) ≤
      log (w.bound (v038148 (G' g))) +
        (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) →
      ∃ u, w012146 (G' g) P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u)) + log (w.bound (v038148 (G' g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    fun hc => ⟨w871664, ⟨fun l => w637777.w968506 hGG' (hsA l), w817069⟩,
      w533569 e (zero_lt_one.trans_le (hB1 _)) hA hc⟩
  have hΛ := w132645 hL w (z.val ∘ w871664)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  cases w with
  | inl v =>
    apply hfin
    have h0 : w625083 (Sum.inl v : w877358 F) (z.val ∘ w871664) = 0 := by simp [w625083, w877358.w370835]
    rw [h0]
    linarith
  | inr v =>
    by_cases hN : w877358.bound (.inr v) (v038148 (G (G^[2] g))) = 1
    ·
      have h2 : w877358.bound (.inr v) 2 = 1 := by
        refine le_antisymm ((w616715 hL _ ?_).trans hN.le) (hB1 2)
        show 2 ∣ (G (G^[2] g)).factorial
        exact Nat.dvd_factorial two_pos (by have := w926297.v269580 (G^[2] g); omega)
      obtain ⟨u₀, hF₀, hU₀, hJ₀, w713156⟩ := w675255 hL w926297 hS hP hD z
        (fun f hf => hz f (w637777.w968506 h3 hf)) (.inr v) h2
      have w870564 : w464824 (G^[2] g) P T e t b := ⟨w637777.w864752 w618864 hP, hD, hs.trans w618864,
        he.trans w618864, fun j => w637777.w968506 w618864 (htS j), w637777.w968506 w618864 w418262, w055743, w157548⟩
      obtain ⟨u', hF', hU', w574403⟩ := hR (G^[2] g) (g + 1) P T e s t b u₀ trivial w780672 w870564 hF₀ F z v
        (fun f hf => hz f (w637777.w968506 (w624352.le.trans h3) hf)) hN (fun j => ht j) hU₀
      have hc' : w625083 (Sum.inr v : w877358 F) (z.val ∘ u') = 0 := by
        unfold w625083
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      have w779866 : w012146 (G' g) P T u' :=
        ⟨fun l => w637777.w968506 (w624352.le.trans h3) (hF'.1 l), hF'.2⟩
      rcases w574403 with h1 | h1
      · exact ⟨u', w779866, by rw [hc']; exact w306189 e w663595 hQ h1⟩
      · by_cases w619423 : log⁺ (w877358.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (w877358.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((g + 1 : ℕ) : ℝ) * w877358.w370835 (.inr v)
        · exact ⟨u', w779866, by rw [hc']; exact w114513 e (g + 1) w663595 hQ hJ₀ w713156 h1 w619423⟩
        ·
          apply hfin
          have hg0 : (0 : ℝ) < g + 1 := by positivity
          have w298783 : (e : ℝ) * w877358.w370835 (.inr v) ≤
              (log⁺ (w877358.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (w877358.norm (.inr v) (z.val (P.x (T l))))) / (g + 1) := by
            rw [le_div_iff₀ hg0]
            push_cast at w619423
            nlinarith
          have w682459 := mul_le_mul_of_nonneg_left hΛ.2 he0
          linarith
    ·
      apply hfin
      have w463900 := ((hL F).2.1 (.inr v) (v038148 (G (G^[2] g))) 1).2.2.2 hN
      have w682459 := mul_le_mul_of_nonneg_left (hΛ.2.trans w463900) he0
      push_cast at hNB
      nlinarith

end w439130.w534333
