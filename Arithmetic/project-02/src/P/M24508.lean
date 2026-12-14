import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

namespace w110496

theorem w052255 {F : Type} [Field F] [NumberField F] (c : ℤ) :
    |(c : ℝ)| ≤ Real.exp (w168457 (c : 𝓞 F)) := by
  unfold w168457
  have h : ((c : 𝓞 F) : F) = ((c : ℤ) : F) := rfl
  rw [h, house_intCast, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  push_cast
  exact le_max_right _ _

theorem w168284 {A : v166225} {n : ℕ} (K : v479324 A n) (k : ℤ) :
    K.val (fun I => if I = ∅ then k else 0) = (k : A.v129527) := by
  unfold v479324.val
  rw [Finset.sum_eq_single ∅ (fun I _ hI => by simp [hI]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [K.w588876]

end w110496

theorem w456246 : w042132 := by
  classical
  intro w736285 hH A T K a Q' M w197654 y e hK hQ w921568 _hι hV
  have hN := hK.num
  have hF := w736285 A.v129527 T.n
  have w190203 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have w463900 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have w970897 : (0 : ℝ) < (Q' : ℝ) := (hN.w654653 13).trans_le hQR
  have w936392 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hN.w705503.le (hN.w654653 13) hQR
  have w410355 : 0 ≤ K.J / (Q' : ℝ) := div_nonneg hN.w705503.le w970897.le
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hN.v170258 hN.w705503.le (by norm_num)
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hN.w705503 (hN.w654653 13)).le
  have hx0 : 0 ≤ K.x := hN.w846178.2.2.2.2.2
  have hoff : ∀ I, K.v187697 I ≤ K.x := fun I => by unfold v479324.v187697; split_ifs <;> linarith
  have w204977 : K.v187697 ∅ = 0 := by simp [v479324.v187697]
  have w070983 : ∀ l, 3 * K.x ≤ a.w892880 l * Real.log ((a.q : ℕ) : ℝ) := fun l =>
    hN.flat.1.trans ((hV.flat.2.1 l).trans (a.w382937 l).1)
  have w080981 : ∀ l I, K.w654594 (a.w892880 l * Real.log ((a.q : ℕ) : ℝ)) I =
      K.J / (K.Q : ℝ) ^ 12 - K.v187697 I := fun l I => by
    unfold v479324.w654594; simp only [w070983 l, ↓reduceIte]
  have he : ∀ v l, e v l ≤ a.w892880 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.w382937 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.w705503.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.w892880 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 w463900
  have w331628 : ∀ v l, w168457 (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
    intro v l
    have h := (le_div_iff₀' w970897).2 (hV.adm v l).2
    linarith
  have hlq : ∀ k : ℕ, w168457 (((a.q : ℕ) : A.v129527) ^ k) ≤ k * Real.log ((a.q : ℕ) : ℝ) := by
    intro k
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 (((a.q : ℕ) : ℤ) ^ k) (k * Real.log ((a.q : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) w463900.le) (by
        rw [Real.exp_nat_mul, Real.exp_log w190203]; push_cast
        exact (abs_of_nonneg (by positivity)).le)
    push_cast at h
    exact h
  have hw : ∀ v l, ∃ c : K.C → ℤ, K.val c = 1 * ((a.q : ℕ) : A.v129527) ^ (a.w892880 l - e v l) * y v l ∧
      (y v l = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.w892880 l *
        Real.exp (K.w654594 (a.w892880 l * Real.log ((a.q : ℕ) : ℝ)) I) := by
    intro v l
    have hfl : w780992 T.n (((a.q : ℕ) : A.v129527) ^ (a.w892880 l - e v l) * y v l) := by
      have h1 : w780992 T.n (((((a.q : ℕ) : ℤ) ^ (a.w892880 l - e v l) : ℤ) : A.v129527)) := hF.1 _
      push_cast at h1
      exact ((hF.2.1 _ _ h1 (hV.flat.2.2.1 v l)).2.2)
    have hz : w168457 (((a.q : ℕ) : A.v129527) ^ (a.w892880 l - e v l) * y v l) ≤
        a.w892880 l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
      have h1 := (hH (F := A.F) (((a.q : ℕ) : A.v129527) ^ (a.w892880 l - e v l)) (y v l)).2.2.1
      have h2 := hlq (a.w892880 l - e v l)
      have h3 := w331628 v l
      have h4 : ((a.w892880 l - e v l : ℕ) : ℝ) = a.w892880 l - e v l := Nat.cast_sub (he v l)
      rw [h4] at h2
      have h5 : ((a.w892880 l : ℝ) - e v l) * Real.log ((a.q : ℕ) : ℝ) + e v l * Real.log ((a.q : ℕ) : ℝ) =
          a.w892880 l * Real.log ((a.q : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨c, hc, hc0, hcb⟩ := hK.w986325 _ _ hfl hz (by linarith [w070983 l])
    refine ⟨c, by rw [one_mul, ← hc], fun hy => hc0 (by rw [hy, mul_zero]), fun I => ?_⟩
    rw [w080981 l I]
    calc |(c I : ℝ)|
        ≤ Real.exp (a.w892880 l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' + K.J / (K.Q : ℝ) ^ 13 - K.x) := hcb I
      _ ≤ Real.exp (a.w892880 l * Real.log ((a.q : ℕ) : ℝ) + (K.J / (K.Q : ℝ) ^ 12 - K.v187697 I)) :=
          Real.exp_le_exp.2 (by linarith [hoff I])
      _ = ((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.v187697 I) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log w190203]
  choose w879939 w613851 using hw
  choose c0 hc0 using hV.flat.2.2.2
  have w080625 : ∀ v (h : v ∈ T.small) l, |(c0 v h l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v h l
    have h1 := w110496.w052255 (F := A.F) (c0 v h l)
    have h2 := w331628 v l
    have he0 : e v l = 0 := by simp [hV.small v h]
    rw [he0, hc0 v h l, Nat.cast_zero, zero_mul, zero_add] at h2
    exact h1.trans (Real.exp_le_exp.2 (h2.trans (w936392.trans (by linarith))))
  let c : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ T.small then fun I => if I = ∅ then c0 v h l * ((a.q : ℕ) : ℤ) ^ a.w892880 l else 0
    else w879939 v l
  refine ⟨1, c, ⟨one_ne_zero, ?_⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v w573381 => ?_, fun v _ l => ?_⟩
  ·
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    push_cast at h
    exact h.trans hN.w705503.le
  ·
    show |(((c v l I : ℤ)) : ℝ)| ≤ ((1 : ℕ) : ℝ) *
      (((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.w654594 (a.w892880 l * Real.log ((a.q : ℕ) : ℝ)) I))
    rw [Nat.cast_one, one_mul]
    by_cases w573381 : v ∈ T.small
    · simp only [c, w573381, ↓reduceDIte]
      rw [w080981 l I]
      split_ifs with hI
      · subst hI
        push_cast
        rw [abs_mul, abs_of_nonneg (pow_nonneg w190203.le _), mul_comm, w204977, sub_zero]
        exact mul_le_mul_of_nonneg_left (w080625 v w573381 l) (pow_nonneg w190203.le _)
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · simp only [c, w573381, ↓reduceDIte]
      exact (w613851 v l).2.2 I
  ·
    by_cases w573381 : v ∈ T.small
    · have h0 : c0 v w573381 l = 0 := by
        have h := hc0 v w573381 l
        rw [hy] at h
        exact_mod_cast h.symm
      funext I
      simp [c, w573381, h0]
    · simp only [c, w573381, ↓reduceDIte]
      exact (w613851 v l).2.1 hy
  ·
    refine ⟨fun l I => if I = ∅ then c0 v w573381 l else 0, fun l I => ?_, ?_⟩
    · dsimp only
      rw [w080981 l ∅, w204977, sub_zero]
      split_ifs with hI
      · exact w080625 v w573381 l
      · simp
    · funext l I
      simp only [c, w573381, ↓reduceDIte]
      split_ifs <;> simp
  ·
    by_cases w573381 : v ∈ T.small
    · simp only [c, w573381, ↓reduceDIte]
      have he0 : e v l = 0 := by simp [hV.small v w573381]
      rw [w110496.w168284, hc0 v w573381 l, he0, Nat.sub_zero]
      push_cast
      ring
    · simp only [c, w573381, ↓reduceDIte]
      exact (w613851 v l).1

end w439130.w906888.w682013.v992012
