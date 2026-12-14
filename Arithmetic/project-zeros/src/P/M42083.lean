module

public import P.M21409
public import P.M32311
public import P.M50105
public import P.M30637
public import P.M92799
public import P.M02345

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676.w605819

namespace w831772

set_option maxHeartbeats 800000 in
theorem w616870 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (F : w831772 A k) (a H : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.v892529 (v385319 (F.v749107 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.w931005 + 1 / 2 * ∑ v, F.w156585 v * w225675 (F.w846178 v) ^ 2 -
          A.v918804 F.v139598 F.S + C * k * (2 * F.w669257 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.w669257 : ℕ) * Real.log (2 * a * H * k * (2 * F.w669257 : ℕ)) := by
  obtain ⟨w661683, hG⟩ := w254714
  refine ⟨max w661683 0 + 5, fun A d k F a H ha hH w925635 hu => ?_⟩
  have w053627 : 2 ≤ k := F.two_le
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have w364312 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have w395743 : 1 ≤ F.w669257 := F.w992836
  obtain ⟨w579066⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hp0 := w481885 F ha hu w579066
  have w595742 : v385319 (F.v749107 a w579066) ≠ 0 := hp0.1
  have w427098 := F.E.tov999155.w775319 hp0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (k * (2 * F.w669257 : ℕ) ^ 2 * Real.log 4 +
      w661683 * (k * (2 * F.w669257) : ℕ) * Real.log (2 * (k * (2 * F.w669257) : ℕ))) + ∑ v, d.D (F.E.z v) -
      A.v918804 F.v139598 F.S + Real.log a * (∑ v, ∑ j : Fin (2 * F.w669257),
        ((2 * F.w669257 - j : ℕ) : ℝ) * w322504.w553964 ((F.E.z v).step ((F.w669257 : ℝ) - j))) := ⟨_, rfl⟩
  have hper : ∀ c : Fin k, ∑ n : Fin (k * (2 * F.w669257)),
      -d.deg ((F.E.v892529 (v385319 (F.v749107 a (F.v111767 c n)))).step ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ))) ≤
      K0 - ∑ n : Fin (k * (2 * F.w669257)), w578438 F a n (F.v111767 c n) := by
    intro c
    have hg := hG A d k F a ha hu c
    have w428092 : ∑ n : Fin (k * (2 * F.w669257)), d.deg ((F.w116281 a c n).map (F.w320826 a c n) : A.M.Sub Unit) =
        ∑ n : Fin (k * (2 * F.w669257)), d.deg ((F.E.v892529 (v385319 (F.v749107 a (F.v111767 c n)))).step
          ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun n _ => by rw [(F.w915182 ha hu c n).1]
    rw [w428092, F.w674917 d ha hu c, w488724 F d] at hg
    have hT : ∑ n : Fin (k * (2 * F.w669257)), w578438 F a n (F.v111767 c n) ≤ ∑ n : Fin (k * (2 * F.w669257)),
        (F.E.w687699 ((k * (2 * F.w669257)) - n) * Real.log (F.w937871 a c n) +
          A.v918804 (w781849 (F.v749107 a (F.v111767 c n)) ((k * (2 * F.w669257)) - n)) (F.E.w915440 ((k * (2 * F.w669257)) - n))) :=
      Finset.sum_le_sum fun n _ => w811535 F d ha hu c n
    rw [Finset.sum_neg_distrib, hK0]
    linarith
  have hsum : ∑ w, d.D (F.E.v892529 (v385319 (F.v749107 a w))) ≤
      k * K0 - ∑ w, ∑ n : Fin (k * (2 * F.w669257)), w578438 F a n w := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      w943164 F (k * (2 * F.w669257)) (fun n w => w578438 F a n w)] at h
    have hW : ∑ c : Fin k, ∑ n : Fin (k * (2 * F.w669257)), -d.deg ((F.E.v892529 (v385319 (F.v749107 a (F.v111767 c n)))).step
        ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ))) = ∑ w, d.D (F.E.v892529 (v385319 (F.v749107 a w))) :=
      (w943164 F (k * (2 * F.w669257)) (fun n w => -d.deg ((F.E.v892529 (v385319 (F.v749107 a w))).step
        ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ))))).trans
        (Finset.sum_congr rfl fun w _ => (w375305 F d ha hu w).symm)
    linarith
  rw [w385698 F a] at hsum
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = w225675 ((F.E.v892529 (v385319 (F.v749107 a w579066))).v933416 F.E.w492462) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact dist_nonneg
  have w646646 := F.w666329 hp0
  have hM1 := F.w475914 hp0
  have hM2 := F.w491340 hp0
  rw [← hy] at w646646 hM1 hM2
  have w816854 := F.w654148 w595742
  rw [w427098, ← hy] at w816854
  have hip : ∀ v, w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) ≤ w225675 (F.w846178 v) * y ∧
      w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) ≤
        (2 * F.w669257 : ℕ) * ((k * (2 * F.w669257)) : ℕ) := fun v => by
    have h := F.w102367 v w595742
    rw [w427098, ← hy] at h
    exact h
  have w934359 : Real.log (Real.exp 1 * k) = 1 + Real.log k := by
    rw [Real.log_mul (Real.exp_pos 1).ne' w532320.ne', Real.log_exp]
  have w831488 : 1 ≤ Real.log (Real.exp 1 * k) := by rw [w934359]; linarith [Real.log_nonneg w578897]
  have w379275 : ∀ v, 0 ≤ ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n := fun v =>
    Finset.sum_nonneg fun n _ => F.w263417 v n
  have hKM : ∀ v, ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n -
      ∑ n : Fin (k * (2 * F.w669257)), (((n : ℕ) : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n) ≤
      (k : ℝ) / 2 * w225675 (F.w846178 v) ^ 2 + 2 * k * (2 * F.w669257 : ℕ) := fun v => by
    have h1 := F.w088193 v
    have h2 := (hip v).1
    have q : w225675 (F.w846178 v) * y - y ^ 2 / (2 * k) ≤ (k : ℝ) / 2 * w225675 (F.w846178 v) ^ 2 := by
      have h0 : 0 ≤ ((k : ℝ) * w225675 (F.w846178 v) - y) ^ 2 / (2 * k) := by positivity
      have e : (k : ℝ) / 2 * w225675 (F.w846178 v) ^ 2 - (w225675 (F.w846178 v) * y - y ^ 2 / (2 * k)) =
          ((k : ℝ) * w225675 (F.w846178 v) - y) ^ 2 / (2 * k) := by
        field_simp
        ring
      linarith
    linarith [hM2]
  have w405861 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|)) = ((k : ℝ) - 1) * Real.log a + F.w156585 v +
      ∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)| := fun v => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w193262]
    have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have e2 : ∑ w ∈ Finset.univ.erase v, Real.log |((F.node w - F.node v : ℤ) : ℝ)| =
        ∑ w ∈ Finset.univ.erase v, Real.log |((F.node v - F.node w : ℤ) : ℝ)| :=
      Finset.sum_congr rfl fun w _ => by
        rw [show ((F.node w - F.node v : ℤ) : ℝ) = -((F.node v - F.node w : ℤ) : ℝ) by push_cast; ring, abs_neg]
    rw [e1, e2]
  have w573381 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n -
      F.w156585 v * ∑ n : Fin (k * (2 * F.w669257)), (((n : ℕ) : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n) ≤
      ((k : ℝ) - 1) * Real.log a * w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) +
        F.w156585 v * ((k : ℝ) / 2 * w225675 (F.w846178 v) ^ 2 + 2 * k * (2 * F.w669257 : ℕ)) +
        2 * Real.log (Real.exp 1 * k) * ((2 * F.w669257 : ℕ) * ((k * (2 * F.w669257)) : ℕ)) := fun v => by
    rw [w405861 v]
    have a1 : ((k : ℝ) - 1) * Real.log a * ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n ≤
        ((k : ℝ) - 1) * Real.log a * w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) :=
      mul_le_mul_of_nonneg_left (F.w088193 v) (mul_nonneg (by linarith) w364312)
    have a2 : (∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n ≤
        2 * Real.log (Real.exp 1 * k) * ((2 * F.w669257 : ℕ) * ((k * (2 * F.w669257)) : ℕ)) :=
      mul_le_mul (F.w873962 v) ((F.w088193 v).trans (hip v).2) (w379275 v) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (hKM v) (w121969 F v)
    linarith
  have hVs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => w573381 v
  have s1 : ∑ v, ((∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n -
      F.w156585 v * ∑ n : Fin (k * (2 * F.w669257)), (((n : ℕ) : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n)) =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n -
      (∑ v, F.w156585 v) * ∑ n : Fin (k * (2 * F.w669257)), (((n : ℕ) : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have t1 : ∑ v, ((k : ℝ) - 1) * Real.log a * w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) =
      ((k : ℝ) - 1) * Real.log a * ∑ v, w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) :=
    (Finset.mul_sum _ _ _).symm
  have t2 : ∑ v, F.w156585 v * ((k : ℝ) / 2 * w225675 (F.w846178 v) ^ 2 + 2 * k * (2 * F.w669257 : ℕ)) =
      (k : ℝ) / 2 * ∑ v, F.w156585 v * w225675 (F.w846178 v) ^ 2 + 2 * k * (2 * F.w669257 : ℕ) * ∑ v, F.w156585 v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w823203 : ∑ _v : Fin k, 2 * Real.log (Real.exp 1 * k) * ((2 * F.w669257 : ℕ) * ((k * (2 * F.w669257)) : ℕ) : ℝ) =
      k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.w669257 : ℕ) * ((k * (2 * F.w669257)) : ℕ))) := by
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, t1, t2, w823203, s1] at hVs
  have hX : ∑ v, ∑ j : Fin (2 * F.w669257), ((2 * F.w669257 - j : ℕ) : ℝ) * w322504.w553964 ((F.E.z v).step ((F.w669257 : ℝ) - j)) ≤
      1 / 2 * ∑ v, w225675 (F.w846178 v) ^ 2 + k * F.w669257 := by
    calc _ ≤ ∑ v, (1 / 2 * w225675 (F.w846178 v) ^ 2 + (F.w669257 : ℝ)) :=
          Finset.sum_le_sum fun v _ => w962599 (F.w282092 v ▸ F.E.int v) (F.E.fin v)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have w123109 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX w364312) w532320.le
  have hSE : ∑ n : Fin (k * (2 * F.w669257)), ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) =
      ∑ n : Fin (k * (2 * F.w669257)), (2 * ((n : ℕ) : ℝ) + 1) * F.E.w687699 (k * (2 * F.w669257) - n) -
      ∑ n : Fin (k * (2 * F.w669257)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_sub ((Nat.div_le_self _ _).trans (by omega))]
    push_cast
    ring
  have w583745 : Real.log a * (k * y ^ 2 - y ^ 2 / 2) ≤ k * (Real.log a * ∑ n : Fin (k * (2 * F.w669257)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n)) := by
    have h : y ^ 2 - y ^ 2 / (2 * k) ≤ ∑ n : Fin (k * (2 * F.w669257)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) := by
      rw [hSE]; linarith
    have e : (k : ℝ) * (y ^ 2 - y ^ 2 / (2 * k)) = k * y ^ 2 - y ^ 2 / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h w532320.le
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 w364312
    linarith
  have w511141 : (k : ℝ) * (Real.log a * F.w931005) = Real.log a * (((k : ℝ) - 1) *
      ∑ v, w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462)) -
      Real.log a * (k * y ^ 2 - y ^ 2 / 2) + Real.log a * ((k : ℝ) / 2 * ∑ v, w225675 (F.w846178 v) ^ 2) := by
    rw [w816854]
    field_simp
  have w862524 : ∑ v, F.w156585 v ≤ k * (k * Real.log (2 * H)) := by
    calc ∑ v, F.w156585 v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
          Finset.sum_le_sum fun v _ => w084376 F hH w925635 v
      _ = _ := by simp
  have w348608 := mul_le_mul_of_nonneg_left (w595755 w661683 (by omega : 1 ≤ k) w395743 ha hH w862524) w532320.le
  rw [one_div, inv_mul_le_iff₀ w532320]
  have w084595 : ∑ w, d.D (F.E.v892529 (v385319 (F.v749107 a w))) ≤ k * K0 - k * (Real.log a * ∑ n : Fin (k * (2 * F.w669257)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n)) +
      (((k : ℝ) - 1) * Real.log a * ∑ v, w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) +
        ((k : ℝ) / 2 * ∑ v, F.w156585 v * w225675 (F.w846178 v) ^ 2 + 2 * k * (2 * F.w669257 : ℕ) * ∑ v, F.w156585 v) +
        k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.w669257 : ℕ) * ((k * (2 * F.w669257)) : ℕ)))) := by
    linarith only [hsum, hVs]
  have w783067 : (k : ℝ) * K0 ≤ k * (k * (2 * F.w669257 : ℕ) ^ 2 * Real.log 4 +
      w661683 * (k * (2 * F.w669257) : ℕ) * Real.log (2 * (k * (2 * F.w669257) : ℕ))) + k * ∑ v, d.D (F.E.z v) -
      k * A.v918804 F.v139598 F.S + k * (Real.log a * (1 / 2 * ∑ v, w225675 (F.w846178 v) ^ 2 + k * F.w669257)) := by
    rw [hK0]; linarith only [w123109]
  linarith only [w084595, w783067, w583745, w511141, w348608]

end w831772

end w920300.w403676
