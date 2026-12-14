module

public import P.M60266
public import P.M23067
import P.M58546
import P.M84754
import P.M07097
import P.M69642
import P.M07785
import P.M88122
import P.M99878
import P.M44585
import P.M10674
import P.M31256
import P.M38292

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w185480

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.Filter

private theorem w139746 {A : v746865} {k : ℕ} (D : w904492.v999155 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    w225675 (D.v565840.v892529 p) ≤ ∑ v, w225675 (D.z v) := by
  let D' : w904492.v999155 A.M k :=
    { g := D.g, det := D.det, w560302 := D.w560302, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => w080701.w936444.w253190 }
  have w181890 : D'.w492462 = 0 := by simp [w904492.v999155.w492462, D']
  have hm : v296260 (A.M.Sub Unit) = 1 := w080701.w280452 A
  have w829029 : w225675 (D'.v565840.v892529 p).w219048 ≤ 0 := by
    have h := w668174.w257955 (D'.w093978 hp)
    rwa [w181890, Nat.cast_zero] at h
  have w850081 : (D'.v565840.v892529 p).v463997 = 0 := by
    rw [D'.w818702 hp]
    simp [D', w560912.w745794]
  have hsq := w560912.w643623 hm (D'.v565840.v892529 p)
  have h0 : w225675 (D'.v565840.v892529 p) = 0 := by
    have hc0 : w225675 (D'.v565840.v892529 p).w219048 = 0 := le_antisymm w829029 (w603083 _)
    rw [hc0, w850081] at hsq
    have h2 : w225675 (D'.v565840.v892529 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := w904492.w477901 D D' rfl p hp
  calc w225675 (D.v565840.v892529 p) ≤ dist (D.v565840.v892529 p) (D'.v565840.v892529 p) + w225675 (D'.v565840.v892529 p) := w080701.w565168.w881970 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, w225675 (D.z v) := rfl

private theorem w133277 {w : w883580.w178017} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : w032032 u (R / t)) : (t • u).v311397 (R : ℝ≥0) = t • u := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324, w560912.w927538 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ w846707, neg_mul, div_mul_cancel₀ _ w846707.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) w846707

private theorem w632172 {w : w883580.w178017} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u x ≤ o) :
    dist (w904492.w381057 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have w316332 : dist ((t • x).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • x)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • x).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).v311397 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [w133277 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem w964285 {w : w883580.w178017} {u : w.A.M.F} {R R' : ℝ} (hu : w032032 u R) (h : R ≤ R') :
    w032032 u R' := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt h ha)⟩
  rw [← h1]
  exact u.anti (by linarith)

private theorem w235651 (v : v617641) : (3 : ℝ) ≤ w364621 v ∧ (w364621 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [w364621]

private theorem w077116 : w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

private theorem w568453 {C₀ ϖ w782478 w736679 M L w007812 w396564 w830506 w007073 : ℝ} (hϖ : 1 ≤ ϖ) (hL : 0 ≤ L)
    (w800707 : 0 ≤ w007073) (w333706 : w007812 * Real.log (6 * w007812) = L * ϖ) (w881833 : w830506 ≤ ϖ * w782478 + 3 * ϖ * w736679)
    (w401818 : w007073 ≤ 75 * ϖ ^ 2 * M ^ 2)
    (hDF : w396564 ≤ w830506 + C₀ * 3 * Real.log (2 * 2) * w007073 + C₀ * 3 * w007812 * Real.log (2 * 3 * w007812)) :
    w396564 / (3 * ϖ) ≤ w782478 / 3 + w736679 + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L := by
  have w845218 : 0 < ϖ := by linarith
  have w819175 : 0 ≤ |C₀| := abs_nonneg C₀
  have w455866 : Real.log (2 * 2) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have w152817 : 0 ≤ Real.log (2 * 2) := Real.log_nonneg (by norm_num)
  have w857782 : C₀ * 3 * Real.log (2 * 2) * w007073 ≤ |C₀| * 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
    have h1 : C₀ * (3 * Real.log (2 * 2) * w007073) ≤ |C₀| * (3 * Real.log (2 * 2) * w007073) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
    have h2 : 3 * Real.log (2 * 2) * w007073 ≤ 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
      have h3 : Real.log (2 * 2) * w007073 ≤ 3 * (75 * ϖ ^ 2 * M ^ 2) :=
        mul_le_mul w455866 w401818 w800707 (by norm_num)
      linarith
    have h4 : |C₀| * (3 * Real.log (2 * 2) * w007073) ≤ |C₀| * (3 * 3 * (75 * ϖ ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 w819175
    linarith
  have w118062 : Real.log (2 * 3 * w007812) = Real.log (6 * w007812) := by norm_num
  have w944431 : C₀ * 3 * w007812 * Real.log (2 * 3 * w007812) ≤ |C₀| * 3 * (L * ϖ) := by
    rw [w118062, mul_assoc, w333706]
    have : 0 ≤ 3 * (L * ϖ) := by positivity
    calc C₀ * 3 * (L * ϖ) = C₀ * (3 * (L * ϖ)) := by ring
      _ ≤ |C₀| * (3 * (L * ϖ)) := mul_le_mul_of_nonneg_right (le_abs_self C₀) this
      _ = |C₀| * 3 * (L * ϖ) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem w710968 {C₀ ϖ w994087 w438876 δ w782478 w736679 M L Dc : ℝ} (hϖ : 1 ≤ ϖ) (w774830 : 0 ≤ w438876) (hδ : 0 ≤ δ)
    (hsC : 0 ≤ w782478) (w214926 : 0 ≤ w736679) (hL : 0 ≤ L) (hM : 0 ≤ ϖ * M ^ 2)
    (w058356 : Dc ≤ w782478 / 3 + w736679 + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L) :
    3 * (w994087 + (4 * w438876 + δ) + 5 / ϖ) + δ ≤ 3 * w994087 + (700 * |C₀| + 100) * (w438876 + δ + 1 / ϖ) ∧
    3 * Dc + w736679 ≤ w782478 + (700 * |C₀| + 100) * (ϖ * M ^ 2 + L + w736679) ∧
    3 * ((4 * w438876 + δ) + 10 / ϖ) + δ ≤ (700 * |C₀| + 100) * (w438876 + δ + 1 / ϖ) ∧
    Dc ≤ (700 * |C₀| + 100) * (w782478 + ϖ * M ^ 2 + L + w736679) := by
  have w819175 : 0 ≤ |C₀| := abs_nonneg C₀
  have hu : 0 ≤ 1 / ϖ := by positivity
  have h5 : 5 / ϖ = 5 * (1 / ϖ) := by ring
  have w754179 : 10 / ϖ = 10 * (1 / ϖ) := by ring
  have hp1 : 0 ≤ |C₀| * (w438876 + δ + 1 / ϖ) := by positivity
  have hp2 : 0 ≤ |C₀| * (ϖ * M ^ 2) := mul_nonneg w819175 hM
  have hp3 : 0 ≤ |C₀| * L := mul_nonneg w819175 hL
  have w431311 : 0 ≤ |C₀| * w736679 := mul_nonneg w819175 w214926
  have w729210 : 0 ≤ |C₀| * w782478 := mul_nonneg w819175 hsC
  rw [h5, w754179]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem w231264 : ∃ C₀ : ℝ, ∀ (w : w883580.w178017) (w882505 : Fin 3 → w.A.M.F) (w007812 : ℕ)
    (hz : ∀ v, w904492.w327685 (w882505 v) w007812), (∀ v, w.A.w152852 (w882505 v)) → 1 ≤ w007812 →
    w.d.D ((v477383.w480057 w999859 w882505 w007812 hz).v565840.v892529 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) ≤
      ∑ v, w.d.D (w882505 v) + C₀ * 3 * Real.log (2 * 2) * ∑ v, w225675 (w882505 v) ^ 2 +
        C₀ * 3 * w007812 * Real.log (2 * 3 * w007812) := by
  obtain ⟨C₀, hC₀⟩ := w920300.w403676.w978382.w613337
  refine ⟨C₀, fun w w882505 w007812 hz hfin w569335 => ?_⟩
  have w101753 : ∀ v : Fin 3, (v477383.w480057 w999859 w882505 w007812 hz).g v =
      w837720 ℚ (w920300.w403676.w320320 ((![0, 1, 2] : Fin 3 → ℤ) v)) := fun v => rfl
  have w313712 : ∀ v : Fin 3, (w920300.w403676.w320320 ((![0, 1, 2] : Fin 3 → ℤ) v)).det = 1 := fun v => by
    simp [w920300.w403676.w320320, Matrix.det_fin_two]
  have w700477 : ∀ v : Fin 3, v232916 (w920300.w403676.w320320 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold v232916
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases v <;> fin_cases i <;> fin_cases l <;> simp [w920300.w403676.w320320]
  let E : v746865.w494126 w.A 3 := v746865.w494126.mk (v477383.w480057 w999859 w882505 w007812 hz)
    (fun v => w920300.w403676.w320320 ((![0, 1, 2] : Fin 3 → ℤ) v)) w101753 w313712 hfin 2 w700477
  have hsone := hC₀ w.A w.d 3 E ![0, 1, 2] 2 w007812 (by norm_num) w999859 (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) w569335
  have hoff : (v477383.w480057 w999859 w882505 w007812 hz).w932892 ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [w904492.v999155.v957874, w101753]
    fin_cases v <;> simp [w920300.w403676.w320320]
  have w620752 : (v477383.w480057 w999859 w882505 w007812 hz).v565840.v892529 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = E.v892529 (1, 0) := by
    rw [show (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = ((1 : ℚ), (0 : ℚ)) by simp]
    exact w904492.v999155.w775319 _ hoff
  rw [w620752]
  push_cast at hsone
  exact hsone

private theorem w302038 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (ϖ : ℝ≥0) (hϖ : 1 ≤ ϖ) (w007812 : ℕ)
    (y : Fin 3 → w889322 w Γ) (X₀ : w131897 → Γ) (w640087 : w369767 X₀) {R o b : ℝ} (D : Fin 3 → ℝ)
    (hy : ∀ v, v542217 (y v) R (D v) o) (hR : R ≤ w007812 / ϖ) (hb : ∀ v, w225675 ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ b) :
    w225675 ((w889322.smul 3 (v477383.w482450 w999859 (1, 0) ϖ w007812 y)).Y X₀) ≤ 3 * (2 * (ϖ * o) + 1 + b) / ϖ := by
  have w783453 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w041374 : (0 : ℝ≥0) < ϖ := by exact_mod_cast w845218
  show w225675 ((3 : ℝ≥0) • v477383.w358466 w999859 (1, 0) ϖ w007812 y X₀) ≤ _
  unfold v477383.w358466
  rw [w889675, w889675]
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hp : (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) ≠ 0 := by simp
  have w829029 := w560912.w643623 hm ((v477383.w143472 w999859 ϖ w007812 y X₀).v565840.v892529 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)))
  have w735956 : w225675 ((v477383.w143472 w999859 ϖ w007812 y X₀).v565840.v892529 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).w219048 ≤
      w225675 ((v477383.w143472 w999859 ϖ w007812 y X₀).v565840.v892529 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) := by
    refine (pow_le_pow_iff_left₀ (w603083 _) (w603083 _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ((v477383.w143472 w999859 ϖ w007812 y X₀).v565840.v892529 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).v463997]
  have hG := w139746 (v477383.w143472 w999859 ϖ w007812 y X₀) hp
  have w833458 : ∀ v, w225675 ((v477383.w143472 w999859 ϖ w007812 y X₀).z v) ≤ 2 * (ϖ * o) + 1 + b := by
    intro v
    show w225675 (w904492.w381057 w007812 ((ϖ : ℝ≥0) • (y v).Y X₀)) ≤ _
    obtain ⟨u, hu, hud⟩ := hy v X₀ w640087
    have hd := w632172 w041374 (w964285 hu.range hR) hud
    have h1 := w080701.w565168.w881970 (w904492.w381057 w007812 ((ϖ : ℝ≥0) • (y v).Y X₀)) ((ϖ : ℝ≥0) • (y v).Y X₀)
    linarith [hb v]
  rw [Fin.sum_univ_three] at hG
  have hsum := add_le_add (add_le_add (w833458 0) (w833458 1)) (w833458 2)
  have key : w225675 ((v477383.w143472 w999859 ϖ w007812 y X₀).v565840.v892529 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).w219048 ≤
      3 * (2 * (ϖ * o) + 1 + b) := by linarith
  simp only [Int.cast_one, Int.cast_zero] at key
  push_cast
  rw [le_div_iff₀ w845218]
  have e : (3 : ℝ) * ((3 * (ϖ : ℝ))⁻¹ *
      w225675 ((v477383.w143472 w999859 ϖ w007812 y X₀).v565840.v892529 ((1 : ℚ), (0 : ℚ))).w219048) * ϖ =
      w225675 ((v477383.w143472 w999859 ϖ w007812 y X₀).v565840.v892529 ((1 : ℚ), (0 : ℚ))).w219048 := by
    field_simp
  rw [e]
  exact key

private theorem w760636 {C₀ ϖ ν w438876 δ : ℝ} (hϖ : 1 ≤ ϖ) (hν : 0 ≤ ν) (w774830 : 0 ≤ w438876)
    (hδ1 : δ ≤ 1) : 3 * (2 * (ϖ * (4 * w438876 + δ)) + 1 + 4 * ϖ * ν) / ϖ ≤ (700 * |C₀| + 100) * (ν + w438876 + 1) := by
  have w845218 : 0 < ϖ := by linarith
  have w819175 : 0 ≤ |C₀| := abs_nonneg C₀
  rw [div_le_iff₀ w845218]
  have h1 : 0 ≤ |C₀| * (ν + w438876 + 1) * ϖ := by positivity
  have h2 : ϖ * δ ≤ ϖ := by nlinarith
  nlinarith [mul_nonneg w845218.le hν, mul_nonneg w845218.le w774830]

theorem w820102 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : w883580.w178017) {Γ : Type} [Fintype Γ] {S S₁ δ : ℝ}, w142918 S S₁ δ →
    ∀ (ϖ : ℝ≥0), 1 ≤ ϖ → ∀ (w007812 : ℕ) (z : v617641 → w889322 w Γ) (w094225 : v617641 → ℝ) {w254209 w438876 ν : ℝ},
    0 ≤ w254209 → 0 ≤ w438876 → 0 ≤ ν → (∀ i, 0 ≤ w094225 (w071925 i)) →
    (∀ i, v542217 (z (w071925 i)) w254209 (w094225 (w071925 i)) w438876) → (∀ i, w117493 (z (w071925 i)) ≤ ν) →
    (ϖ : ℝ) * (4 * w254209 + 4 * w438876 + 2) + 4 ≤ w007812 → (w007812 : ℝ) / ϖ + 4 * w254209 + 4 * w438876 + 10 ≤ S₁ →
    C * (∑ i, (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) + ϖ * (ν + w438876 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ +
      S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 →
    v542217 (w966174 ϖ w007812 z) (3 * (w007812 / ϖ) + C * (w438876 + δ + 1 / ϖ))
            (∑ i, (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) +
              C * (ϖ * (ν + w438876 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ + S₁ ^ 6 * Real.log S))
            (C * (w438876 + δ + 1 / ϖ)) ∧
      w117493 (w966174 ϖ w007812 z) ≤ C * (ν + w438876 + 1) := by
  obtain ⟨C₀, hC₀⟩ := w231264
  refine ⟨700 * |C₀| + 100, by linarith [abs_nonneg C₀], ?_⟩
  intro w Γ _ S S₁ δ hr ϖ hϖ w007812 z w094225 w254209 w438876 ν w184270 w774830 hν hDz hzr w815141 w797648 hS₁ hS
  have w819175 : 0 ≤ |C₀| := abs_nonneg C₀
  have w783453 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have w845218 : (0 : ℝ) < ϖ := by linarith
  have w264695 : (10 : ℝ) ^ 9 ≤ S₁ := hr.w890057
  have w088852 : (100 : ℝ) ≤ S := hr.w414919
  have hδ1 : δ ≤ 1 := hr.w922889
  have w522544 : 0 ≤ δ := le_trans (by positivity) hr.w458423
  have w256798 : (4 : ℝ) ≤ w007812 := by nlinarith
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w214926 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) w702144
  have w594416 : 0 ≤ Real.log (6 * w007812) := Real.log_nonneg (by linarith)
  have w726387 : 0 ≤ (w007812 : ℝ) * Real.log (6 * w007812) / ϖ := by positivity
  have w646646 : 0 ≤ (ϖ : ℝ) * (ν + w438876 + 1) ^ 2 := by positivity
  have w351557 := fun i : Fin 3 => w235651 (w071925 i)
  have w022392 : 0 ≤ ∑ i, (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(w351557 i).1]) (hDz i)
  have w447799 : 0 ≤ ∑ i, (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) + ϖ * (ν + w438876 + 1) ^ 2 +
      w007812 * Real.log (6 * w007812) / ϖ + S₁ ^ 6 * Real.log S := by linarith
  have w619423 : ∑ i, (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) + ϖ * (ν + w438876 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ +
      S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 :=
    le_trans (le_mul_of_one_le_left w447799 (by linarith)) hS
  have w425494 : w254209 ≤ S₁ := by
    have : 0 ≤ (w007812 : ℝ) / ϖ := by positivity
    linarith
  have w802688 : ∀ i, w094225 (w071925 i) ≤ S / 10 ^ 9 := by
    intro i
    have h1 : w094225 (w071925 i) ≤ (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) :=
      le_mul_of_one_le_left (hDz i) (by linarith [(w351557 i).1])
    have h2 : (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) ≤ ∑ j, (w364621 (w071925 j) : ℝ) * w094225 (w071925 j) :=
      Finset.single_le_sum (f := fun j => (w364621 (w071925 j) : ℝ) * w094225 (w071925 j))
        (fun j _ => mul_nonneg (by linarith [(w351557 j).1]) (hDz j)) (Finset.mem_univ i)
    linarith
  let y : Fin 3 → w889322 w Γ := fun i => w889322.smul (w364621 (w071925 i)) (z (w071925 i))
  have hyR : ∀ i, v542217 (y i) (4 * w254209 + δ) ((w364621 (w071925 i) : ℝ) * w094225 (w071925 i) + S₁ ^ 6 * Real.log S)
      (4 * w438876 + δ) := by
    intro i
    have h := v477383.w949402 hr (w364621 (w071925 i)) (by linarith [(w351557 i).2]) w425494 (w802688 i) (hzr i)
    have hR' : (w364621 (w071925 i) : ℝ) * w254209 ≤ 4 * w254209 := mul_le_mul_of_nonneg_right (w351557 i).2 w184270
    have ho' : (w364621 (w071925 i) : ℝ) * w438876 ≤ 4 * w438876 := mul_le_mul_of_nonneg_right (w351557 i).2 w774830
    exact v477383.w975957 h (by linarith) le_rfl (by linarith)
  have w859886 : (ϖ : ℝ) * δ ≤ ϖ * 1 := mul_le_mul_of_nonneg_left hδ1 w845218.le
  have w601939 : (ϖ : ℝ) * ((4 * w254209 + δ) + (4 * w438876 + δ)) + 4 ≤ w007812 := by linarith
  have w840424 : 4 * w254209 + δ ≤ w007812 / ϖ := by
    rw [le_div_iff₀ w845218]
    have : (4 * w254209 + δ) * ϖ ≤ (4 * w254209 + 4 * w438876 + 2) * ϖ :=
      mul_le_mul_of_nonneg_right (by linarith) w845218.le
    linarith
  rcases em (∃ X₀ : w131897 → Γ, w369767 X₀) with ⟨X₀, w640087⟩ | hno
  swap
  · refine ⟨fun X hX => absurd ⟨X, hX⟩ hno, ?_⟩
    have h0 : w117493 (w966174 ϖ w007812 z) = 0 := by simp [v477383.w117493, hno]
    rw [h0]
    positivity
  obtain ⟨w882505, hz, hfin, w323658, hdist, w459568⟩ := w975259.w068315 (k := 3) (by norm_num) w999859 hϖ
    (R₀ := w007812) (z := y) (fun i => (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) + S₁ ^ 6 * Real.log S) hyR w601939 X₀ w640087
  have hc := w459568 (1, 0) w077116
  simp only [Nat.cast_ofNat] at hc
  have w387345 : ∀ v, w225675 ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ 4 * ϖ * ν := by
    intro v
    have h2 : w225675 ((ϖ : ℝ≥0) • (y v).Y X₀) = ϖ * (w364621 (w071925 v) * w225675 ((z (w071925 v)).Y X₀)) := by
      show w225675 (ϖ • (w364621 (w071925 v) • (z (w071925 v)).Y X₀)) = _
      rw [w889675, w889675]
    have h3 : w225675 ((z (w071925 v)).Y X₀) ≤ ν := by rw [← v477383.w865476 _ X₀ w640087]; exact w815141 v
    have h5 : (w364621 (w071925 v) : ℝ) * w225675 ((z (w071925 v)).Y X₀) ≤ 4 * ν :=
      calc (w364621 (w071925 v) : ℝ) * w225675 ((z (w071925 v)).Y X₀) ≤ 4 * w225675 ((z (w071925 v)).Y X₀) :=
            mul_le_mul_of_nonneg_right (w351557 v).2 (w603083 _)
        _ ≤ 4 * ν := by linarith
    rw [h2]
    calc (ϖ : ℝ) * (w364621 (w071925 v) * w225675 ((z (w071925 v)).Y X₀)) ≤ ϖ * (4 * ν) :=
          mul_le_mul_of_nonneg_left h5 w845218.le
      _ = 4 * ϖ * ν := by ring
  have w488360 : 0 ≤ (ϖ : ℝ) * ν := mul_nonneg w845218.le hν
  have w365454 : 0 ≤ (ϖ : ℝ) * w438876 := mul_nonneg w845218.le w774830
  have w013269 : ∀ v, w225675 (w882505 v) ≤ 5 * ϖ * (ν + w438876 + 1) := by
    intro v
    have h1 := w080701.w565168.w881970 (w882505 v) ((ϖ : ℝ≥0) • (y v).Y X₀)
    have h4 := hdist v
    have w911673 := w387345 v
    linarith
  have w569335 : 1 ≤ w007812 := by exact_mod_cast (show (1 : ℝ) ≤ w007812 by linarith)
  have hF := hC₀ w w882505 w007812 hz hfin w569335
  have w881833 : ∑ v, w.d.D (w882505 v) ≤ ϖ * ∑ i, (w364621 (w071925 i) : ℝ) * w094225 (w071925 i) +
      3 * ϖ * (S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (w882505 v) ≤ ∑ v, (ϖ : ℝ) * ((w364621 (w071925 v) : ℝ) * w094225 (w071925 v) + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => w323658 v
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
          ring
  have w401818 : ∑ v, w225675 (w882505 v) ^ 2 ≤ 75 * ϖ ^ 2 * (ν + w438876 + 1) ^ 2 := by
    calc ∑ v, w225675 (w882505 v) ^ 2 ≤ ∑ _v : Fin 3, (5 * ϖ * (ν + w438876 + 1)) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (w603083 _) (w013269 v) 2
      _ = _ := by simp; ring
  have w246303 : 0 ≤ ∑ v, w225675 (w882505 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have w333706 : (w007812 : ℝ) * Real.log (6 * w007812) = (w007812 * Real.log (6 * w007812) / ϖ) * ϖ := by
    field_simp
  have w870607 := w568453 w783453 w726387 w246303 w333706 w881833 w401818 hF
  obtain ⟨hA1, hA2, w427030, w848249⟩ := w710968 (w994087 := w007812 / ϖ) w783453 w774830 w522544 w022392 w214926 w726387 w646646 w870607
  have h5 : 5 / (ϖ : ℝ) ≤ 5 := by
    rw [div_le_iff₀ w845218]
    linarith
  have hcR : (w007812 : ℝ) / ϖ + (4 * w438876 + δ) + 5 / ϖ ≤ S₁ := by linarith
  have h3 := v477383.w949402 hr 3 (by norm_num; linarith) hcR (by linarith) hc
  refine ⟨v477383.w975957 h3 hA1 hA2 w427030, ?_⟩
  rw [v477383.w865476 _ X₀ w640087]
  exact le_trans (w302038 ϖ hϖ w007812 y X₀ w640087 _ hyR w840424 w387345) (w760636 w783453 hν w774830 hδ1)

end w920300.v599355.w185480
