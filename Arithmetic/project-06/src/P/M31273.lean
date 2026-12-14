module
public import P.M89751
import P.M17209

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750
open w439130.V.w052580 w439130.v875870 w439130.w056610 w439130.w534333 Real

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

private theorem w398164 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F} (hy : v y < 1) :
    v (1 + y) = 1 := by
  refine le_antisymm ((FinitePlace.add_le v 1 y).trans (by rw [map_one]; exact max_le le_rfl hy.le)) ?_
  have h := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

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

private theorem w642346 {a : ℕ} {G : ℕ → ℕ} (hT : w733139 a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : w790775 a P T) (hP : w260337 g P T) (l : Fin P.n) (c : Fin 3) :
    w854558 (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ w854558 (G^[2] g) (P.x ∘ T) (w552718.w869073 (P.x (T l)) c) ∧
      w854558 (G^[3] g) (P.x ∘ T) (w552718.w869073 (P.x (T l)) c)⁻¹ := by
  let E : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hF.1.1⟩
  have hτ : w854558 g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hT.w496484 E g _ _ hτ hτ
  have hinv : w854558 (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : w854558 (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have w839725 : g ≤ G g := hT.w016201 1 g
  have hu : w854558 (G^[2] g) E.y (w552718.w869073 (P.x (T l)) c) := by
    have ha := (hT.w496484 E (G g) _ _ h1 (w637777.w968506 w839725 hτ)).1
    have hb := (hT.w496484 E (G g) _ _ h1 hinv).1
    have hc := w637777.w968506 (hT.w016201 2 g) hτ
    change w854558 (G (G g)) E.y _
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  change w854558 (G (G (G g))) E.y _
  exact (hT.w496484 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem w104345 {K F : Type} [Field K] [Field F] [NumberField F] (z : v294081 K F)
    (v : FinitePlace F) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, v (z.val (w552718.w869073 x c)) = 1 ∧ w772364 x c ∈ z.A ∧
      0 < v (z.val (w772364 x c)) ∧ -log (v (z.val (w772364 x c))) ≤ 2 * log⁺ (v (z.val x)) := by
  have w313712 : v (z.val 1) = 1 := by rw [v511997, map_one]
  have w618899 : 0 ≤ log⁺ (v (z.val x)) := posLog_nonneg
  have hn : v (z.val x) * v (z.val x⁻¹) = 1 := by
    rw [← map_mul, w713715 z hx hxi hx0, map_one]
  rcases lt_trichotomy (v (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show w772364 x 1 = 1 from rfl, w313712]; norm_num, ?_⟩
    · change v (z.val (1 + x)) = 1
      rw [v854966 z z.A.one_mem hx, v511997]
      exact w398164 v h
    · rw [show w772364 x 1 = 1 from rfl, w313712, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show w772364 x 0 = 1 from rfl, w313712]; norm_num, ?_⟩
    rw [show w772364 x 0 = 1 from rfl, w313712, log_one]; linarith
  · have hpos : 0 < v (z.val x) := zero_lt_one.trans h
    have hi : v (z.val x⁻¹) = (v (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have w425870 : v (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : w772364 x 2 = -(x⁻¹ * x⁻¹) := by simp [w772364, sq]
    have w044520 : v (z.val (w772364 x 2)) = (v (z.val x))⁻¹ * (v (z.val x))⁻¹ := by
      rw [hf, v286949 z (z.A.mul_mem hxi hxi), map_neg_eq_map, w637777.v939105 z hxi hxi, map_mul, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [w044520]; positivity, ?_⟩
    · change v (z.val (1 + x⁻¹)) = 1
      rw [v854966 z z.A.one_mem hxi, v511997]
      exact w398164 v w425870
    · rw [w044520, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := w920379 (x := v (z.val x))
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

private theorem w675255 {a : ℕ} {G : ℕ → ℕ} (hT : w733139 a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : w790775 a P T) (hP : w260337 g P T) (hD : w798481.w360299 P T)
    {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) (hz : w845992 (G^[3] g) (P.x ∘ T) z)
    (v : FinitePlace F) :
    ∃ u : Fin P.n → P.K, w012146 (G^[2] g) P T u ∧ (∀ l, v (z.val (u l)) = 1) ∧
      0 < v (z.val (P.w965591 u)) ∧
        -log (v (z.val (P.w965591 u))) ≤ 2 * ∑ l, log⁺ (v (z.val (P.x (T l)))) := by
  have w436030 : g ≤ G^[3] g := hT.w016201 3 g
  have w735694 : G g ≤ G^[3] g := hT.w496146 (i := 1) (by norm_num) le_rfl
  have w707153 : G^[2] g ≤ G^[3] g := hT.w496146 (by norm_num) le_rfl
  have w336141 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (w637777.w968506 w436030 (hP.2.2.1 (T l)))
  have w211824 : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (w637777.w968506 w735694 (w642346 hT hF hP l 0).1)
  choose c hc using fun l => w104345 z v (w336141 l) (w211824 l) (P.x_ne (T l))
  have w240261 := fun l => w642346 hT hF hP l (c l)
  have w598513 : ∀ l, w552718.w869073 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (w637777.w968506 w707153 (w240261 l).2.1)
  have w167023 : ∀ l, (w552718.w869073 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (w240261 l).2.2
  have hu0 : ∀ l, w552718.w869073 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, v767216, map_zero] at h
    exact zero_ne_one h
  have hfA : ∀ l, w772364 (P.x (T l)) (c l) * (w552718.w869073 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (w167023 l)
  have hnorm : v (z.val (P.w965591 fun l => w552718.w869073 (P.x (T l)) (c l))) =
      ∏ l, v (z.val (w772364 (P.x (T l)) (c l))) := by
    rw [w110463 hD c, w427006 z _ hfA, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [w637777.v939105 z (hc l).2.1 (w167023 l), map_mul]
    have hinv : v (z.val (w552718.w869073 (P.x (T l)) (c l))) *
        v (z.val (w552718.w869073 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← map_mul, w713715 z (w598513 l) (w167023 l) (hu0 l), map_one]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < v (z.val (P.w965591 fun l => w552718.w869073 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => w552718.w869073 (P.x (T l)) (c l), ⟨fun l => (w240261 l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, v767216, map_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem w936381 {β j B c Q : ℝ} (e : ℕ) (hB : 0 < B) (h : 1 ≤ B * (β * j ^ e))
    (hc : e * c ≤ e * log B + Q) : -log β ≤ e * (log j - c) + (e + 1) * log B + Q := by
  have hpos : 0 < B * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  linarith

private theorem w306189 {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  have h1 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  linarith

private theorem w114513 {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (w095346 : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (w619423 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) w095346) h
  rw [log_mul (exp_pos _).ne' w095346.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact w920379
  have h4 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  rw [sub_zero]
  nlinarith

theorem w383350 : w129071 := by
  intro hL a G G' hG hLog hR g j s N E P T e r t b hF hreg hs' F _ _ z w hz ht
  obtain ⟨hP, hD, hr, he, htS, w418262, w055743, w157548⟩ := hreg
  have hT := hG.1
  have w378092 : G^[j + 3] g ≤ s := (hG.w324033 (i := j + 3) (L := j + 1) (by omega) g).trans hs'
  have w244476 : G^[j + 1] (G^[2] g) ≤ s := by rw [← Function.iterate_add_apply]; exact w378092
  have h3 : G^[3] g ≤ s := (hT.w496146 (by omega) le_rfl).trans w378092
  have h1 : G g ≤ s := (hT.w496146 (i := 1) (j := j + 3) (by omega) le_rfl).trans w378092
  have hB1 : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1
  have w663595 : 0 ≤ log (w.bound N) := log_nonneg hB1
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hj0 : (0 : ℝ) < j + 1 := by positivity
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) hj0.le
  obtain ⟨w871664, i₀, w786050, -, -, hA⟩ := hLog g s N E P T e r 1 t (fun _ => b) hF
    ⟨hP, hD, he, htS, fun _ => w418262, ⟨0, w055743⟩, fun O hO hc => by
      obtain ⟨u, -, hu⟩ := w157548 O hO hc
      exact ⟨u, 0, hu⟩⟩ h1 F z w hz ht
  have hfin : (e : ℝ) * w625083 w (z.val ∘ w871664) ≤ e * log (w.bound N) +
      (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) →
      ∃ u, w012146 s P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u)) + (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    fun hc => ⟨w871664, w786050, w936381 e (zero_lt_one.trans_le hB1) hA hc⟩
  have hΛ := w132645 hL w (z.val ∘ w871664)
  cases w with
  | inl v =>
    apply hfin
    have h0 : w625083 (Sum.inl v : w877358 F) (z.val ∘ w871664) = 0 := by simp [w625083, w877358.w370835]
    rw [h0, mul_zero]
    exact add_nonneg (mul_nonneg he0 w663595) hQ
  | inr v =>
    by_cases hN : w877358.bound (.inr v) N = 1
    ·
      obtain ⟨u₀, hF₀, hU₀, hJ₀, w713156⟩ := w675255 hT hF hP hD z
        (fun f hf => hz.w630204 f (w637777.w968506 h3 hf)) v
      have hg₁ : g ≤ G^[2] g := hT.w016201 2 g
      have w870564 : w464824 (G^[2] g) P T e t b := ⟨w637777.w864752 hg₁ hP, hD, hr.trans hg₁,
        he.trans hg₁, fun i => w637777.w968506 hg₁ (htS i), w637777.w968506 hg₁ w418262, w055743, w157548⟩
      obtain ⟨u', hF', hU', w574403⟩ := hR (G^[2] g) (j + 1) s N E P T e r t b u₀ hF w870564 hF₀ w244476 F z v hz hN
        (fun i => ht i) hU₀
      have hc' : w625083 (Sum.inr v : w877358 F) (z.val ∘ u') = 0 := by
        unfold w625083
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      rcases w574403 with h1 | h1
      · exact ⟨u', hF', by rw [hc']; exact w306189 e w663595 hQ h1⟩
      · by_cases w619423 : log⁺ (w877358.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (w877358.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((j + 1 : ℕ) : ℝ) * w877358.w370835 (.inr v)
        · exact ⟨u', hF', by rw [hc']; exact w114513 e (j + 1) w663595 hQ hJ₀ w713156 h1 w619423⟩
        ·
          apply hfin
          have w298783 : (e : ℝ) * w877358.w370835 (.inr v) ≤
              (log⁺ (w877358.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (w877358.norm (.inr v) (z.val (P.x (T l))))) / (j + 1) := by
            rw [le_div_iff₀ hj0]
            push_cast at w619423
            nlinarith
          have w682459 := mul_le_mul_of_nonneg_left hΛ.2 he0
          rw [hN, log_one, mul_zero]
          linarith
    ·
      apply hfin
      have w463900 := ((hL F).2.1 (.inr v) N 1).2.2.2 hN
      have w682459 := mul_le_mul_of_nonneg_left (hΛ.2.trans w463900) he0
      linarith

end w439130.w777336
