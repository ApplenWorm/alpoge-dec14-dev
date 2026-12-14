import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

namespace w110496

theorem w388116 {A : v166225} {n : ℕ} (K : v479324 A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.v129527) * K.val f := by
  simp only [v479324.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem w419725 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have w970897 : (0 : ℝ) < (Q' : ℝ) := (hK.w654653 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.w705503 (hK.w654653 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' w970897).2 h).trans (div_le_div_of_nonneg_left hK.w705503.le (hK.w654653 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.v170258 hK.w705503.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end w110496

theorem w456246 : w042132 := by
  classical
  intro A T K a Q' M w197654 y e hK hQ w337813 hι hV
  have hN := hK.num
  have w190203 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have w463900 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.w986325 (Fin w197654.length × T.ι) (fun p => y (w197654.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul w337813 hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ w197654 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ w197654, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + w168457 (y v l)) := by
    intro v w573381 l
    have hs := (List.mem_iff_get.1 w573381).choose_spec
    have := hc' ((List.mem_iff_get.1 w573381).choose, l)
    simp only [hs] at this
    simp only [d, w573381, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := w110496.w419725 hN hQ w190203 (e v l) (hV.adm v l).2
    by_cases w573381 : v ∈ w197654
    · exact ((hd v w573381 l).2.2 I).trans hx
    · simp only [d, w573381, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.w892880 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.w382937 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.w705503.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.w892880 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 w463900
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.w892880 l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v w573381 => ?_, fun v w573381 l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.w892880 l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg w190203.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.w892880 l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.w892880 l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg w190203.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases w573381 : v ∈ w197654
      · exact (hd v w573381 l).2.1 hy
      · funext I
        simp only [d, w573381, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v w573381
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v w573381 l).1
    rw [w110496.w388116, ← h1]
    push_cast
    ring

end w439130.w906888.w682013.v992012
