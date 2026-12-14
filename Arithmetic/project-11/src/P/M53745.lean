import P.M35372

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w439130 w439130.D w357961.w560388.w846893
open w357961.w080701 (w702044)

section
variable {F : Type} [Field F] [NumberField F]

def w943011 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def w639024 (a N d : ℕ) : ℕ := (a * N + 2) * (w943011 a N d + d + 2)

def w998672 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + w639024 a N d) + 1 + w943011 a N d + w639024 a N d

private theorem w044480 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ w943011 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ w639024 a N d * X := by
  have key : n + (1 + n + c) * d + n * w943011 a N d ≤ w639024 a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (w943011 a N d) hn
    unfold w639024
    nlinarith
  have w415429 : (n : ℝ) + (1 + n + c) * d + n * w943011 a N d ≤ w639024 a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ w943011 a N d := by exact_mod_cast hj
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right w143865 hX
  have e2 : (n : ℝ) * j ≤ n * w943011 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' w143865).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * w943011 a N d) * X := by nlinarith
    _ ≤ w639024 a N d * X := mul_le_mul_of_nonneg_right w415429 (by linarith)

private theorem w891454 {a N : ℕ}
    {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w603371 a N w452882) {L : ℝ} (hL : 0 ≤ L)
    (w932139 : ∀ i e, Real.log (max 1 (house (((w452882.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative w452882).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [w970786, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine w970215 (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (w452882.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((w452882.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (w267072 (w932139 (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [w773364]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (w140253 ?_).trans_le (by positivity)
    simp [w016771]

private theorem w440555 (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F * (v152075 G + v088786 lam + w351061.ht α + w351061.ht β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧ (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := w893390
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := w893390 lam.support lam.coeff
  obtain ⟨m₃, w881370, w731926, w016268⟩ := w893390 Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ w881370) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * w351061.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * v152075 G := by
      rw [Finset.sum_sigma, v152075, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [v088786, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * w351061.ht (lam.coeff e) =
        finrank ℚ F * v088786 lam := by
      rw [v088786, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * w351061.ht (![α, β] i) =
        finrank ℚ F * (w351061.ht α + w351061.ht β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ w016268]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (w731926 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (w731926 1 (Finset.mem_univ _))

end

theorem w706114 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      w351061.ht t ≤ (w998672 w579948) a N d * w255201 G α β lam ∨
      ∃ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        w603371 a N w452882 ∧
        v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤
          (w998672 w579948) a N d * w255201 G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (w998672 w579948) a N d *
          w255201 G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (w998672 w579948) a N d *
          w255201 G α β lam ∧
        (∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤
          (w998672 w579948) a N d * w255201 G α β lam) ∧
        MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 ∧
        MvPolynomial.eval ![1, t'] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 ∧
        (w569867 w452882).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        w351061.ht t ≤ w351061.ht t' + (w998672 w579948) a N d * w255201 G α β lam ∧
        w351061.ht t' ≤ w351061.ht t + (w998672 w579948) a N d * w255201 G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := w255201 G α β lam with w836095
  set J := w943011 a N d with w094489
  set K0 := w639024 a N d with w950928
  set cm := (w998672 w579948 a N d : ℝ) with w725085
  set cr := (w579948 a N d : ℝ) with w330416
  have hN := hD.N2
  have ha := hD.a1
  have hsum : v152075 G + v088786 lam + w351061.ht α + w351061.ht β ≤ X := by
    simp only [w836095, w255201]
    linarith [w441119 F]
  have hX1 : 1 ≤ X := by
    simp only [w836095, w255201]
    linarith [w203215 G, w893037 lam, w552000 α, w552000 β, w441119 F]
  have w966046 : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w672386 : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [w725085, w330416, w998672, w094489, w950928]
    push_cast
    ring
  have w362347 : 0 ≤ cr := Nat.cast_nonneg _
  have w577001 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have w632629 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have w617371 : 0 ≤ cr * (1 + N + K0) := by positivity
  have w171091 : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ w966046
    linarith
  have w225890 : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ w966046
    linarith
  have w203211 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have w588376 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases w846707 : t = 0
  · left
    rw [w846707, w158926]
    exact mul_nonneg (by positivity) w966046
  have w594103 := w560924 hD.form
  obtain ⟨j, w061180, w226671, w192477⟩ := w083346 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (v163401 G (derivative G)))
    (w583992 w594103 (w253874 hD))
  have w138800 : j ≤ J := w061180.trans (by
    rw [hd, w094489, w943011]
    exact Nat.add_le_add_left (w496658 w594103) _)
  have w827809 : MvPolynomial.eval ![-(j : F), 1] (v163401 G (derivative G)) ≠ 0 := by
    rwa [w450815] at w226671
  have w627974 : (j : ℝ) ≤ J := by exact_mod_cast w138800
  have w252530 : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul w627974 (w203211.trans hX1) w588376 w632629
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := w192477 (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have w268762 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ w846707]; ring
    rw [e]
    exact mul_ne_zero w846707 hu0
  have w276472 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [w276472, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (w192477 w)
      _ = 2 := by norm_num
  have w106091 := (w525494.w038229 F (t⁻¹ + (j : F))).2.2.1
  have w490386 := (w525494.w038229 F t).2.2.1
  have w439820 : w351061.ht (t / (1 + (j : F) * t)) ≤ w351061.ht t + j * Real.log 2 := by
    rw [w276472, w106091, ← w490386]
    exact w041655 t⁻¹ j
  have w686100 : w351061.ht t ≤ w351061.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [w276472, w106091, ← w490386]
    simpa using w478525 (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, w496657, w330732, w133507, w372585, w813496⟩ := w440555 G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have w307600 (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace w496657 : Real.log m ≤ d * X :=
    hdR ▸ w496657.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have w740289 (x : F) (hx : w351061.ht x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := w723253 x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx w579870)
  have w568790 (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine w740289 _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, w158926]
      exact w966046
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc w351061.ht ((G.coeff i).coeff e) ≤ v088786 (G.coeff i) :=
          Finset.single_le_sum (f := fun e => w351061.ht ((G.coeff i).coeff e))
            (fun _ _ => w552000 _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ v152075 G := Finset.single_le_sum (f := fun i => v088786 (G.coeff i)) (fun _ _ => w893037 _) hi
      _ ≤ X := by linarith [w893037 lam, w552000 α, w552000 β]
  have w803139 (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine w740289 _ ?_
    by_cases he : e ∈ lam.support
    · calc w351061.ht (lam.coeff e) ≤ v088786 lam :=
            Finset.single_le_sum (f := fun e => w351061.ht (lam.coeff e)) (fun _ _ => w552000 _) he
        _ ≤ X := by linarith [w203215 G, w552000 α, w552000 β]
    · rw [MvPolynomial.notMem_support_iff.1 he, w158926]
      exact w966046
  have w882616 : Real.log (max 1 (house α)) ≤ d * X :=
    w740289 α (by linarith [w203215 G, w893037 lam, w552000 β])
  have w971392 : Real.log (max 1 (house β)) ≤ d * X :=
    w740289 β (by linarith [w203215 G, w893037 lam, w552000 α])
  have w118301 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have w551255 : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 w496657
  have w967377 : w603371 a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have w417284 : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have w707638 (i) : (G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := w136931 (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (w631687 w967377 he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (w307600 m) (e 0 + e 1 - 1)) (w330732 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [w417284, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨w452882, w498175⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (w707638 i))
  have w387192 : w569867 w452882 = G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F) := w498175
  obtain ⟨w359168, w069379⟩ := RingHom.mem_range.1 (w136931 lam m j 2 fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1
      (R.mul_mem (R.pow_mem (w307600 m) (e 0 + e 1 + 1)) (w133507 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
    ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem w372585 (R.mul_mem (w307600 j) w813496))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 w813496
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have w792779 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have w196031 : v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) := by
    rw [w387192, w069379, hα₁', w792779]
    exact w761238 hD w118301 (j : F)
  have w736285 : w603371 a N w452882 := w032341 RingOfIntegers.coe_injective
    ⟨w196031.form.monic, w196031.form.deg, w196031.form.hom⟩
  have w870431 : v163401 (w569867 w452882) (derivative (w569867 w452882)) =
      w702063 (m : F) (j : F) (v163401 G (derivative G)) := by
    rw [w387192]
    exact w160341 hD.form.monic _ _
  have w254759 :
      MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 := by
    rw [w870431, w393570, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      w119904 w594103]
    exact mul_ne_zero (pow_ne_zero _ w118301) w827809
  set t' := t / (1 + (j : F) * t) with ht'
  have w113279 : MvPolynomial.eval ![1, t'] (v163401 (w569867 w452882) (derivative (w569867 w452882))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (v163401 G (derivative G)) := by
    rw [w870431, w393570, ← w119904 w594103]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have w167635 : (w569867 w452882).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [w387192, w233419 hD.form (m : F) (j : F) s t w268762, hst, mul_zero]
  have w075897 (i e) : Real.log (max 1 (house (((w452882.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((w452882.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F)).coeff i).coeff e := by
      rw [← w387192, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := w407455 (hD.form.hom i hi.le) m j 0 hm1 (by positivity)
        (w568790 i) w496657 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (w044480 hn (by omega) w138800 hX1)
    · refine (w140253 ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact w016771.trans_le zero_le_one
      · rw [w417284, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact w171628.le
        · exact w016771.trans_le zero_le_one
  have w514489 (e) : Real.log (max 1 (house ((w359168.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((w359168.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * w702063 (m : F) (j : F) lam).coeff e := by
      rw [← w069379, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (w407455 hD.w605702 m j 2 hm1 (by positivity) w803139 w496657
      e).trans (w044480 (by omega) (by omega) w138800 hX1)
  have w152759 (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [w773364]
          exact mul_le_mul w551255 (w267072 hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have w450802 := w044480 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) w138800 hX1
  push_cast at w450802
  have w225469 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [w773364, add_mul, one_mul]
            gcongr
            exacts [w152759 α w882616, w152759 β w971392]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (w970215 (by positivity) h).trans ?_
    linarith only [w450802]
  have w480332 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [w792779]
    refine (w970215 (by positivity) (w152759 β w971392)).trans ?_
    linarith only [w450802, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (v163401 G (derivative G)) = 0
  · left
    have hz' :
        MvPolynomial.eval ![1, t'] (v163401 (w569867 w452882) (derivative (w569867 w452882))) = 0 := by
      rw [w113279, hz, mul_zero]
    have w888088 : (0 : ℝ) ≤ K0 * X := by positivity
    have w432456 := w924048 hd w736285 (L := N + K0 * X) (by positivity)
      (fun i e => (w075897 i e).trans (by linarith only [w595136])) (w891454 w736285
        w888088 w075897) w254759 hz' hw'
    have w454230 : cr ≤ cr * X := le_mul_of_one_le_right w362347 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [w672386]
      ring
    have w992221 : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [w686100, w432456, w252530, w454230, w203211, hX1, e1, e2, w888088, w992221]
  · right
    refine ⟨w452882, α₁, β₁, w359168, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', w736285, w196031,
      fun i e => (w075897 i e).trans w171091, w225469.trans w171091, w480332.trans w171091,
      fun e => (w514489 e).trans w171091, w254759, ?_, w167635, by linarith only [w686100, w252530, w225890],
      by linarith only [w439820, w252530, w225890], hw'⟩
    rw [w113279]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero w118301 w268762)) hz

end w403962.w897473
