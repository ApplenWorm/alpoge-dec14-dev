import P.M00430

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace w244196

theorem v683352 {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) {k : ℕ} (hk : k ≠ 0)
    (h : ((2 ^ k * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P) :
    ((2 * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P := by
  have hd : 2 ^ k * (16 * 2 ^ k - 1) ∣ (2 * (16 * 2 ^ k - 1)) ^ k := by
    rw [mul_pow]
    exact mul_dvd_mul_left _ (dvd_pow_self _ hk)
  obtain ⟨c, hc⟩ := hd
  apply hP.mem_of_pow_mem k
  rw [← Nat.cast_pow, hc, Nat.cast_mul]
  exact P.mul_mem_right _ h

theorem w194989 {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}
    (O : ValuationSubring F) (c x : Fin g → F)
    (h : ∀ i, ∃ a ∈ O, ∃ u : Fˣ, c i • KaehlerDifferential.D K F (x i) =
      a • (u : F)⁻¹ • KaehlerDifferential.D K F u) :
    w052957 O 1
      ((∏ i, c i) • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D K F (x i)) := by
  choose a ha u hu using h
  refine ⟨1, fun _ => ∏ i, a i, fun _ => u, fun _ => prod_mem fun i _ => ha i, ?_⟩
  rw [one_smul, Fin.sum_univ_one, ← AlternatingMap.map_smul_univ,
    ← AlternatingMap.map_smul_univ]
  congr 1
  funext i
  exact hu i

end w244196

theorem w616754 : w028003 := by
  intro C w838739 w326255 w093715 w512655 w819823 hLog w589554 w526700 hPow K hK g a C' hg ha
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = max a 0 := ⟨_, rfl⟩
  have w824370 : a ≤ a' := ha' ▸ le_max_left _ _
  have ha0 : 0 ≤ a' := ha' ▸ le_max_right _ _
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨δ, w930953⟩ : ∃ δ : ℝ, δ = g / 2 - a' := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have : a' < g / 2 := ha' ▸ max_lt ha (by positivity)
    linarith
  obtain ⟨ε, w262948⟩ : ∃ ε : ℝ, ε = δ / g := ⟨_, rfl⟩
  have hε : 0 < ε := w262948 ▸ div_pos hδ hg'
  have w475632 : (g : ℝ) * ε = δ := by rw [w262948]; field_simp
  obtain ⟨w757551, w775492, w493247⟩ := w512655 ε hε
  obtain ⟨d, w257869⟩ : ∃ d : ℝ, d = finrank ℚ K := ⟨_, rfl⟩
  have hd : 0 < d := by rw [w257869]; exact_mod_cast Module.finrank_pos
  obtain ⟨D, w134855⟩ : ∃ D : ℝ, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [w134855, ← Int.cast_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨B, w332491⟩ :
      ∃ B : ℝ, B = a' * (Real.log 32 + D / d) + C' + g / 2 * Real.log (2 * w757551) :=
    ⟨_, rfl⟩
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B / (δ / 2 * Real.log 2)) 1)
  have w578897 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have w532320 : k ≠ 0 := by rintro rfl; norm_num at w578897
  obtain ⟨T, w954161⟩ : ∃ T : ℝ, T = k * Real.log 2 := ⟨_, rfl⟩
  have w892758 : B < δ / 2 * T := by
    have h2 : 0 < δ / 2 * Real.log 2 := by positivity
    have := (div_lt_iff₀ h2).1 (lt_of_le_of_lt (le_max_left _ _) hk)
    rw [w954161]; linarith
  set t : ℕ := 2 ^ k with w709570
  have ht : 0 < t := by positivity
  obtain ⟨A, x, y, hdim, hgen, w926297⟩ := hPow K t g ht
  obtain ⟨S, hS, w956764⟩ := w526700 K (2 * (16 * t - 1)) (by omega)
  have w613251 : ∀ w ∉ S, A.w428201 w := fun w hw =>
    w926297 w fun hm => hS w hw (w244196.v683352 w.asIdeal w.isPrime w532320 hm)
  obtain ⟨-, m0, -, -⟩ := w326255 K A
  obtain ⟨m, w978027, w171211, w762376⟩ := w819823 K A.v777681 A.dim t x y
    (fun j => (m0.coord j : A.v777681)) hgen m0.isTranscendenceBasis.1
  obtain ⟨V, w885043⟩ : ∃ V : ℝ, V = (2 * (w757551 * (t : ℝ) ^ (ε - 1))) ^ A.dim := ⟨_, rfl⟩
  have w733085 : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : 0 < 2 * (w757551 * (t : ℝ) ^ (ε - 1)) :=
    mul_pos two_pos (mul_pos w775492 (Real.rpow_pos_of_pos w733085 _))
  have hV : 0 < V := w885043 ▸ pow_pos hbase _
  have w833412 : (2 * ENNReal.ofReal (w757551 * (t : ℝ) ^ (ε - 1))) ^ A.dim = ENNReal.ofReal V := by
    rw [w885043, ENNReal.ofReal_pow hbase.le, ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_ofNat]
  have w075085 : ∀ s, m.w484065 s ≤ ENNReal.ofReal V := by
    intro s
    rw [← w833412]
    refine (w762376 s).2.trans ?_
    gcongr
    exact w493247 t ht
  have hreg : m.v703907 := fun s =>
    ⟨(w762376 s).1, lt_of_le_of_lt (w075085 s) ENNReal.ofReal_lt_top⟩
  have w463900 : ∀ O : ValuationSubring A.v777681,
      w052957 O 1 (m.w876779 K A.v777681) := by
    intro O
    simp only [w219925.w876779, Algebra.algebraMap_self_apply, w978027, w171211]
    exact w244196.w194989 O _ _ fun i =>
      hLog K A.v777681 O t (x i) (y i) (hgen.1 i)
  have hab := w589554 K A.v777681 A.dim m V hV w075085 w463900
  obtain ⟨h, hh, w003360⟩ := w093715 K A m hreg
  rw [hh] at hab
  have hab' : d * (-Real.log V / 2) ≤ d * h := by rw [w257869]; exact_mod_cast hab
  have w800715 : -Real.log V / 2 ≤ h := le_of_mul_le_mul_left hab' hd
  have w713276 : (w483221 m).Nonempty := ⟨_, w838739 0 K A S w613251 m hreg⟩
  have hst : h ≤ w512736 m := le_csInf w713276 fun H hH => w003360 H hH
  refine ⟨A, S, m, hdim, w613251, hreg, ?_⟩
  rw [← w257869, ← w134855]
  rw [← w257869] at w956764
  set w421579 := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) with w935674
  have w929277 : 0 ≤ w421579 := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have w496925 : Real.log t = T := by
    rw [w954161, w709570, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn : Real.log ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ Real.log 32 + T := by
    have hnle : ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ 32 * (t : ℝ) := by
      have : 2 * (16 * t - 1) ≤ 32 * t := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((2 * (16 * t - 1) : ℕ) : ℝ) := by
      have : 0 < 2 * (16 * t - 1) := by omega
      exact_mod_cast this
    calc _ ≤ Real.log (32 * (t : ℝ)) := Real.log_le_log hnpos hnle
      _ = Real.log 32 + T := by rw [Real.log_mul (by norm_num) w733085.ne', w496925]
  have w491809 : Real.log V = g * (Real.log (2 * w757551) + (ε - 1) * T) := by
    rw [w885043, Real.log_pow, hdim, Real.log_mul two_ne_zero (ne_of_gt (mul_pos w775492
      (Real.rpow_pos_of_pos w733085 _))), Real.log_mul w775492.ne' (Real.rpow_pos_of_pos w733085 _).ne',
      Real.log_rpow w733085, w496925, Real.log_mul two_ne_zero w775492.ne']
    ring
  have key : -Real.log V / 2 = a' * T + δ / 2 * T - g / 2 * Real.log (2 * w757551) := by
    rw [w491809]
    linear_combination (-T) * w930953 + (-T / 2) * w475632
  have w966046 : 0 ≤ (w421579 + D) / d := div_nonneg (by linarith) hd.le
  have hS1 : w421579 / d ≤ Real.log 32 + T := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hn hd.le
    linarith
  have hX : (w421579 + D) / d ≤ Real.log 32 + T + D / d := by rw [add_div]; linarith
  have h1 : a * ((w421579 + D) / d) ≤ a' * ((w421579 + D) / d) := mul_le_mul_of_nonneg_right w824370 w966046
  have h2 : a' * ((w421579 + D) / d) ≤ a' * (Real.log 32 + T + D / d) :=
    mul_le_mul_of_nonneg_left hX ha0
  have h3 : a' * (Real.log 32 + T + D / d) + C' = a' * T + B - g / 2 * Real.log (2 * w757551) := by
    rw [w332491]; ring
  linarith

end w439130.w611278.w732448
