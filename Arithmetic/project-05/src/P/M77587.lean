module
public import P.M89084

@[expose] public section

noncomputable section

namespace w439130.v648205.w308999

namespace w065918

open Polynomial

theorem v017624 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem w242273 {f : MvPolynomial (Fin 2) ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  rw [← v017624]
  exact MvPolynomial.le_totalDegree hm

theorem w789692 (f : MvPolynomial (Fin 2) ℚ) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := by
  simp [MvPolynomial.eval_eq', Fin.prod_univ_two]

theorem w416613 {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = MvPolynomial.eval ![0, 0] f
      + s * (MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f)
      + t * (MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f) := by
  calc MvPolynomial.eval ![s, t] f
        = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := w789692 f s t
    _ = ∑ m ∈ f.support, (f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
          + s * (f.coeff m * ((1 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))
          + t * (f.coeff m * ((0 : ℚ) ^ m 0 * (1 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h := (w242273 hm).trans hf
      obtain h | h | h :
          (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      all_goals simp [h.1, h.2, mul_comm]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, w789692]

theorem v683243 {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) :
    ¬ Function.Injective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f := by
  intro hinj
  set a := MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f with ha
  set b := MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f with hb
  have h1 : ((b, -a) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    rw [w416613 hf b (-a), w416613 hf 0 0]
    ring)
  have ha0 : a = 0 := by simpa using congrArg Prod.snd h1
  have h2 : ((1, 0) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    linarith)
  simp at h2

def v532100 (c : ℚ) : w260135 := C X + C (C c) * X

theorem w498279 (c : ℚ) : (v532100 c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem w946824 (c : ℚ) : (v532100 c).coeff 1 = C c := by
  simp [v532100]

def w191923 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) : w260135 :=
  MvPolynomial.eval₂ (C.comp C) ![v532100 c, X] f

theorem w013937 (f : MvPolynomial (Fin 2) ℚ) (c x y : ℚ) :
    (w191923 f c).evalEval x y = MvPolynomial.eval ![x + c * y, y] f := by
  rw [← coe_evalEvalRingHom, w191923, MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ (RingHom.id ℚ) ![x + c * y, y] f
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp [v532100]

theorem w521164 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    w191923 f c = ∑ m ∈ f.support, C (C (f.coeff m)) * (v532100 c ^ m 0 * X ^ m 1) := by
  simp [w191923, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem w684170 (c a : ℚ) (i j : ℕ) :
    (C (C a) * (v532100 c ^ i * X ^ j) : w260135).natDegree ≤ i + j := by
  calc (C (C a) * (v532100 c ^ i * X ^ j) : w260135).natDegree ≤ (v532100 c ^ i * X ^ j).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ (v532100 c ^ i).natDegree + (X ^ j : w260135).natDegree := natDegree_mul_le
    _ ≤ i * 1 + j :=
        add_le_add (natDegree_pow_le_of_le i (w498279 c)) (natDegree_X_pow_le j)
    _ = i + j := by rw [mul_one]

theorem w288017 (c a : ℚ) (i j : ℕ) :
    (C (C a) * (v532100 c ^ i * X ^ j) : w260135).coeff (i + j) = C (a * c ^ i) := by
  have h := coeff_pow_of_natDegree_le (m := i) (w498279 c)
  rw [mul_one] at h
  rw [coeff_C_mul, coeff_mul_X_pow, h, w946824, map_mul, map_pow]

def w830533 (f : MvPolynomial (Fin 2) ℚ) : ℚ[X] :=
  ∑ m ∈ f.support, if m 0 + m 1 = f.totalDegree then C (f.coeff m) * X ^ m 0 else 0

theorem w327905 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (w191923 f c).natDegree ≤ f.totalDegree := by
  rw [w521164]
  exact natDegree_sum_le_of_forall_le _ _ fun m hm => (w684170 c _ _ _).trans (w242273 hm)

theorem w148349 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (w191923 f c).coeff f.totalDegree = C ((w830533 f).eval c) := by
  rw [w521164, finsetSum_coeff, w830533, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [← h, w288017]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((w684170 c _ _ _).trans_lt
      (lt_of_le_of_ne (w242273 hm) h))]
    simp

theorem w803540 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) : w830533 f ≠ 0 := by
  have w713276 : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hf)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support w713276 fun s => s.sum fun _ e => e
  have hd : m 0 + m 1 = f.totalDegree := by
    rw [← v017624, MvPolynomial.totalDegree, hmax]
  intro h0
  have h := congrArg (fun p => Polynomial.coeff p (m 0)) h0
  simp only [w830533, finsetSum_coeff, coeff_zero] at h
  rw [Finset.sum_eq_single m] at h
  · exact (MvPolynomial.mem_support_iff.1 hm) (by simpa [hd] using h)
  · intro m' hm' hne'
    split_ifs with h'
    · rw [coeff_C_mul, coeff_X_pow]
      split_ifs with w918091
      · refine absurd (Finsupp.ext fun i => ?_) hne'
        fin_cases i <;> simp <;> omega
      · exact mul_zero _
    · exact coeff_zero _
  · intro hm'
    exact absurd hm hm'

theorem w116178 (c : ℚ) :
    Function.Bijective fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨u, v⟩
    exact ⟨(u - c * v, v), by simp⟩

end w065918

open Polynomial w065918 in
theorem w381272 : w065918 := by
  intro f hf
  have hd : 2 ≤ f.totalDegree := by
    by_contra h
    exact v683243 (by omega) hf.1
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hd
  have w264725 : ¬ ∀ r, (w830533 f).eval r = 0 := fun h =>
    w803540 w029106 (Polynomial.funext fun r => by simpa using h r)
  obtain ⟨c, hc⟩ := not_forall.1 w264725
  set e := (w830533 f).eval c
  have hcoeff : (C (C e⁻¹) * w191923 f c).coeff f.totalDegree = 1 := by
    rw [coeff_C_mul, w148349, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have w795580 : (C (C e⁻¹) * w191923 f c).natDegree = f.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans (w327905 f c))
      (by rw [hcoeff]; exact one_ne_zero)
  refine ⟨C (C e⁻¹) * w191923 f c, ?_, w795580 ▸ hd, ?_⟩
  · rw [Monic, leadingCoeff, w795580, hcoeff]
  · have h : ev (C (C e⁻¹) * w191923 f c) = (fun w => e⁻¹ * w) ∘
        (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) ∘
          fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
      funext z
      simp [ev, w013937]
    rw [h]
    exact (mulLeft_bijective₀ _ (inv_ne_zero hc)).comp (hf.comp (w116178 c))

end w439130.v648205.w308999
