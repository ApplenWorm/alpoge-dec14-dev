module
public import P.M57487
public import P.M50773
public import P.M46233

@[expose] public section

noncomputable section

namespace w439130.v648205.w308999
open Polynomial

namespace w590787

theorem w390372 (R : w260135) (x y : ℚ) :
    aevalAeval (R := ℚ) (x : ℂ) (y : ℂ) R = ((R.evalEval x y : ℚ) : ℂ) := by
  have h : (aevalAeval (R := ℚ) (x : ℂ) (y : ℂ)) = (Algebra.ofId ℚ ℂ).comp (aevalAeval x y) := by
    apply (aevalAevalEquiv ℚ ℂ).symm.injective
    simp
  rw [h, AlgHom.comp_apply, coe_aevalAeval_eq_evalEval]
  rfl

theorem shift (G : w260135) (hm : G.Monic) (hq : ∀ q : ℚ[X], G.eval q ≠ 0) (a : ℚ)
    (hs : (G.map (evalRingHom a)).Separable) : ∃ G₁ : w260135, G₁.Monic ∧
    (G₁.map (evalRingHom 0)).Separable ∧ (∀ q : ℚ[X], G₁.eval q ≠ 0) ∧
    ∀ s θ : ℚ, G₁.evalEval s θ = G.evalEval (s + a) θ := by
  set φ := compRingHom (X + C a : ℚ[X])
  have hφ : ∀ P : ℚ[X], (G.map φ).eval (φ P) = φ (G.eval P) := fun P => by
    rw [eval_map, eval₂_hom]
  refine ⟨G.map φ, hm.map _, ?_, ?_, ?_⟩
  · have : (evalRingHom (0 : ℚ)).comp φ = evalRingHom a := by
      ext <;> simp [φ]
    rwa [Polynomial.map_map, this]
  · intro q w190203
    apply hq (q.comp (X - C a))
    have h1 : φ (q.comp (X - C a)) = q := by simp [φ, comp_assoc]
    have h2 : ∀ P : ℚ[X], (φ P).comp (X - C a) = P := fun P => by simp [φ, comp_assoc]
    rw [← h2 (G.eval _), ← hφ, h1, w190203, zero_comp]
  · intro s θ
    have h1 : φ (C θ) = C θ := by simp [φ]
    rw [evalEval, ← h1, hφ, evalEval]
    simp [φ, eval_comp]

theorem w662859 (δ B : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ (1 / n : ℝ) ≤ δ ∧ B * (1 / n : ℝ) ^ M ≤ δ := by
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun n : ℕ => B * (1 / (n : ℝ)) ^ M) Filter.atTop (nhds 0) := by
    simpa [zero_pow (by omega : M ≠ 0)] using (h1.pow M).const_mul B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.eventually_gt_atTop 0).and
    ((h1.eventually (eventually_le_nhds hδ)).and (h2.eventually (eventually_le_nhds hδ))))
  exact ⟨N, hN⟩

theorem w078104 (η : PowerSeries ℂ) (e M : ℕ) (hM : e + 1 ≤ M)
    (h : ¬ ∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) :
    PowerSeries.trunc M η = PowerSeries.trunc (e + 1) η ∧
      ((PowerSeries.trunc (e + 1) η : ℂ[X]) : PowerSeries ℂ) = η := by
  push Not at h
  constructor
  · ext j
    simp only [PowerSeries.coeff_trunc]
    split_ifs with h1 h2 h2
    · rfl
    · exact h j (by omega)
    · omega
    · rfl
  · ext j
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hj
    · rfl
    · exact (h j (by omega)).symm

theorem v537254 (hE : w068351) (hW : v501792) (R : w260135) (hm : R.Monic)
    (hs : (R.map (evalRingHom 0)).Separable) (hq : ∀ q : ℚ[X], R.eval q ≠ 0) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ θ : ℚ, R.evalEval (1 / (n : ℚ)) θ ≠ 0 := by
  classical
  obtain ⟨e, D, hD, hint⟩ := v950772 R hm
  obtain ⟨η, w458178, w238385⟩ := hE R hm hs
  set W := R.natDegree * (e + 1)
  have h1 : ∀ i, ∃ M₀ : ℕ, (∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0) → ∀ M, M₀ ≤ M →
      ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
        ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M (η i)).eval (1 / l : ℂ)‖ ≤
          B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1 := by
    intro i
    by_cases hb : ∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0
    · obtain ⟨M₀, h⟩ := hW (η i) e D W hD hb
      exact ⟨M₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose M₀ w140021 using h1
  set M := e + 1 + ∑ i, M₀ i
  obtain ⟨B, δ, hδ, w342519⟩ := w238385 M
  have h2 : ∀ i, ∃ n₀ : ℕ, (∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0) → ∀ n, n₀ ≤ n →
      ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
        ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M (η i)).eval (1 / l : ℂ)‖ ≤
          B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1 := by
    intro i
    by_cases hb : ∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0
    · have hle : M₀ i ≤ M := by
        have := Finset.single_le_sum (f := M₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      obtain ⟨n₀, h⟩ := w140021 i hb M hle B
      exact ⟨n₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose n₀ hn₀ using h2
  have h3 : ∀ i, ∃ K : ℕ, ¬ (∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0) → ∀ n : ℕ,
      (∃ r : ℚ, (PowerSeries.trunc (e + 1) (η i)).eval (1 / (n : ℂ)) = r) → n ≤ K := by
    intro i
    by_cases hb : ∃ j, e < j ∧ PowerSeries.coeff j (η i) ≠ 0
    · exact ⟨0, fun h => absurd hb h⟩
    · have hp := (w078104 (η i) e (e + 1) le_rfl hb).2
      obtain ⟨K, hK⟩ := (w467033 R hq _ (w488439 R (η i) (w458178 i) _ hp)).bddAbove
      exact ⟨K, fun _ n hn => hK hn⟩
  choose K hK using h3
  obtain ⟨N₁, hN₁⟩ := w662859 δ B hδ M (by omega)
  set n₁ := N + N₁ + ∑ i, n₀ i + ∑ i, K i + 1
  by_contra hcon
  push Not at hcon
  choose! θ hθ using hcon
  have h4 : ∀ n ∈ Finset.Icc n₁ (n₁ + W), ∃ i, ‖(θ n : ℂ) - (PowerSeries.trunc M (η i)).eval
      (1 / (n : ℂ))‖ ≤ B * (1 / n : ℝ) ^ M ∧ ∀ θ' : ℂ, aevalAeval (1 / (n : ℂ)) θ' R = 0 →
        ‖θ' - θ n‖ ≤ δ → θ' = θ n := by
    intro n hn
    have hn1 : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
    obtain ⟨hpos, w740289, -⟩ := hN₁ n (by omega)
    have w432456 : aevalAeval (1 / (n : ℂ)) (θ n : ℂ) R = 0 := by
      have := w390372 R (1 / n) (θ n)
      rw [hθ n (by omega)] at this
      push_cast at this
      exact this
    have hnorm : ‖(1 / (n : ℂ))‖ = (1 / n : ℝ) := by simp
    obtain ⟨i, hi1, w264240⟩ := w342519 (1 / (n : ℂ)) (θ n) (by rw [hnorm]; exact w740289) w432456
    exact ⟨i, by rw [hnorm] at hi1; exact hi1, w264240⟩
  have : Nonempty (Fin R.natDegree) := ⟨(h4 n₁ (by simp)).choose⟩
  choose! ι hι using h4
  have h5 : ∀ n ∈ Finset.Icc n₁ (n₁ + W), ∃ j, e < j ∧ PowerSeries.coeff j (η (ι n)) ≠ 0 := by
    intro n hn
    by_contra hb
    obtain ⟨hi1, w264240⟩ := hι n hn
    have hn1 : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
    obtain ⟨-, -, w460958⟩ := hN₁ n (by omega)
    obtain ⟨w592256, hp⟩ := w078104 (η (ι n)) e M (by omega) hb
    have hex := w488439 R _ (w458178 _) _ hp (1 / (n : ℂ))
    have heq := w264240 _ hex (by rw [norm_sub_rev, ← w592256]; linarith)
    have hle := hK (ι n) hb n ⟨θ n, heq⟩
    have := Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (ι n))
    omega
  have w911673 : ∀ i : Fin R.natDegree,
      ((Finset.Icc n₁ (n₁ + W)).filter (fun n => ι n = i)).card ≤ e + 1 := by
    intro i
    rcases ((Finset.Icc n₁ (n₁ + W)).filter (fun n => ι n = i)).eq_empty_or_nonempty with
      hT | ⟨n, hn⟩
    · simp [hT]
    · have w517172 := Finset.mem_filter.mp hn
      have hb := h5 n w517172.1
      rw [w517172.2] at hb
      have hle : n₀ i ≤ n₁ := by
        have := Finset.single_le_sum (f := n₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine hn₀ i hb n₁ hle _ (Finset.filter_subset _ _) ?_
      intro l hl
      obtain ⟨w239942, w667311⟩ := Finset.mem_filter.mp hl
      have w491648 : n₁ ≤ l := (Finset.mem_Icc.mp w239942).1
      obtain ⟨m, hm'⟩ := hint l (by omega) (θ l) (hθ l (by omega))
      refine ⟨m, ?_⟩
      have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      have w058356 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      have hq' : (m : ℂ) / (D * l ^ e) = (θ l : ℂ) := by
        rw [div_eq_iff (mul_ne_zero w058356 (pow_ne_zero _ hlc))]
        have : ((m : ℚ) : ℂ) = ((D * l ^ e * θ l : ℚ) : ℂ) := by rw [hm']
        push_cast at this
        rw [this]; ring
      rw [hq', ← w667311]
      exact (hι l w239942).1
  have h7 : Finset.Icc n₁ (n₁ + W) ⊆ Finset.univ.biUnion
      (fun i : Fin R.natDegree => (Finset.Icc n₁ (n₁ + W)).filter (fun n => ι n = i)) := by
    intro n hn
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨ι n, hn, rfl⟩
  have w376869 := (Finset.card_le_card h7).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun i _ => w911673 i)))
  simp only [Nat.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at w376869
  omega

end w590787

theorem w758097 : w590787 := by
  intro hE hW R hm hq
  obtain ⟨G, w723505, w305340, ⟨a, w391614⟩, w967377⟩ := w590787.reduce R hm hq
  obtain ⟨G₁, w400513, h1s, w813849, w310858⟩ := w590787.shift G w723505 w305340 a w391614
  have hS : {n : ℕ | ∀ θ : ℚ, G₁.evalEval (1 / (n : ℚ)) θ ≠ 0}.Infinite :=
    Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨n, hn, h⟩ := w590787.v537254 hE hW G₁ w400513 h1s w813849 N
      exact ⟨n, h, hn⟩
  refine ((hS.image (f := fun n : ℕ => 1 / (n : ℚ) + a) ?_).mono ?_)
  · intro x _ y _ hxy
    simpa using hxy
  · rintro s ⟨n, hn, rfl⟩ θ h0
    exact hn θ (by rw [w310858]; exact w967377 _ _ h0)

end w439130.v648205.w308999
