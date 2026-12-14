module

public import P.M09698
public import P.M50558
public import P.M73232
public import P.M79337
public import P.M51800
public import P.M48809
public import P.M71475
public import P.M47090
public import P.M46865

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w095610 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : w518834 K Q) (hK : K' ≤ K) :
    w518834 K' Q := by
  intro i
  refine le_trans ?_ (h i)
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem w776630 {sc : w816080} (hT : (100 : ℝ) ^ 27 ≤ sc.T) : 45 * w648824.v670591 sc 2 ≤ w648824.v670591 sc 3 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) = 100 ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (42 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) := by rw [h1] at h2; linarith
  unfold w648824.v670591
  have e2 : -((1 / 3 : ℝ) ^ 3) = -((1 / 3 : ℝ) ^ 2) + 2 / 27 := by norm_num
  rw [e2, Real.rpow_add w404670]
  have h4 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 2)) := by positivity
  nlinarith

open Classical in
theorem w072878 : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.w514595 sc (Q i) a) (B : w131897 → w231710 (κ := κ) Q), w369767 B →
      sc.ω.w953472 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n)),
        w098394 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.w420401 P ((w966174 ϖ R fun v => w117314 (κ := κ) J v).Y B))
          ((w.core P).v133105 (ϖ⁻¹ • v812354 (P : ℕ) (w747023 P) (fun x => (ϖ * w364621 (v253188 (w812163 P x))) •
            w381257 Finset.univ fun k : Fin κ =>
              w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (v253188 (w812163 P x))) (v617641.v500975 P (some 0)))) ≤ w648824.v670591 sc 3 := by
  obtain ⟨w929975, hA⟩ := w581439.w047191
  obtain ⟨w010438, hB⟩ := w096848.w354379
  obtain ⟨w591178, hC⟩ := w000674.w999336
  obtain ⟨w930378, w378662⟩ := w542741.w941044
  refine ⟨0, max (max w929975 w010438) (max (max w591178 w930378) 30), ?_⟩
  intro w sc g w556666 Θ hΘ w731313 κ m hm1 w394628 w263410 ϖ R w070453 w263270 w209166 w889387 Q _ w430553 w463900 a J B w955620
  have w970366 : w929975 ≤ max (max w929975 w010438) (max (max w591178 w930378) 30) := le_trans (le_max_left _ _) (le_max_left _ _)
  have w536415 : w010438 ≤ max (max w929975 w010438) (max (max w591178 w930378) 30) := le_trans (le_max_right _ _) (le_max_left _ _)
  have w772902 : w591178 ≤ max (max w929975 w010438) (max (max w591178 w930378) 30) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have w643909 : w930378 ≤ max (max w929975 w010438) (max (max w591178 w930378) 30) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have w105879 : 30 ≤ max (max w929975 w010438) (max (max w591178 w930378) 30) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w048194 : ∀ c' ≤ max (max w929975 w010438) (max (max w591178 w930378) 30), Θ ^ c' ≤ sc.T := fun c' h =>
    (pow_le_pow_right₀ w650868 h).trans w731313
  have hβ : sc.T ^ (max (max w929975 w010438) (max (max w591178 w930378) 30)) ≤ g.β := w556666.w654594.2.2.2.1
  have w320978 : 1 ≤ g.β * sc.T := by
    have h1 : 1 ≤ sc.T ^ (max (max w929975 w010438) (max (max w591178 w930378) 30)) := one_le_pow₀ (by linarith)
    nlinarith
  have w417893 : ∀ c' ≤ max (max w929975 w010438) (max (max w591178 w930378) 30), w518834 ((g.β * sc.T) ^ c') Q := fun c' h =>
    w095610 w430553 (pow_le_pow_right₀ w320978 h)
  have w361177 := hA w sc g (w556666.mono w970366) Θ hΘ (w048194 w929975 w970366) κ m hm1 w394628 w263410 Q (w417893 w929975 w970366) w463900 a J B w955620
  have w801486 : 0 ≤ w648824.v670591 sc 2 := by unfold w648824.v670591; positivity
  have w037412 : w648824.v670591 sc 2 ≤ 1 := by
    unfold w648824.v670591
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have w386164 := hB w sc g (w556666.mono w536415) ϖ R w070453 w263270 w209166 w889387
    (fun i => w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) J (w071925 i))) w801486 w037412
    (fun i => hC w sc g (w556666.mono w772902) Θ hΘ (w048194 w591178 w772902) κ m hm1 w394628 w263410 ϖ R w070453 w209166 Q a J (w071925 i))
    (fun i => w378662 w sc g (w556666.mono w643909) Θ hΘ (w048194 w930378 w643909) κ m hm1 w394628 w263410 ϖ R w070453 w263270 w209166 w889387 Q
      (w417893 w930378 w643909) w463900 a J (w071925 i)) le_rfl B w955620
  have w955314 : (100 : ℝ) ^ 27 ≤ sc.T :=
    le_trans (pow_le_pow_left₀ (by norm_num) hΘ 27) (w048194 27 (by omega))
  refine v052466.w953472.mono _ (v052466.w953472.v873474 _ w361177 w386164) (by norm_num) fun P _ hP => ?_
  obtain ⟨hL, hC'⟩ := hP
  intro h7 E hE
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have w713276 : ∀ k : ℕ, 0 < k → k < (P : ℕ) → ((k : ℕ) : (ZMod (P : ℕ))) ≠ 0 := fun k hk w967363 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have w754179 : (1 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast w713276 1 (by norm_num) (by omega)
  have w739633 : (2 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast w713276 2 (by norm_num) (by omega)
  have h21 : (2 : (ZMod (P : ℕ))) ≠ 1 := fun h => w754179 (by linear_combination h)
  have w459886 : (-2 : (ZMod (P : ℕ))) ≠ -1 := fun h => w754179 (by linear_combination -h)
  let w279451 : v617641 → (w.core P).W'.M.F := fun v => w381257 Finset.univ fun k : Fin κ =>
    w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) v
  let y : Fin 3 → (w.core P).W'.M.F := fun i => w364621 (w071925 i) • w279451 (w071925 i)
  let w182391 : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun x => (ϖ * w364621 (v253188 (w812163 (P : ℕ) x))) • w279451 (v253188 (w812163 (P : ℕ) x))
  let z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun u =>
    if u = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 0 else if u = ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 1 else ϖ • y 2
  have hbase : ∀ i : Fin 3, w071925 i = v253188 (![2, 1, 0] i) := by
    intro i
    fin_cases i <;> rfl
  have w351557 : ∀ v : v617641, (w364621 v : ℝ) ≤ 4 := by
    intro v
    cases v <;> norm_num [w364621]
  have hy0 : ∀ i, (y i).v463997 = 0 := by
    intro i
    show (w364621 (w071925 i) • w279451 (w071925 i)).v463997 = 0
    rw [w560912.w064075, hbase i,
      show (w279451 (v253188 (![2, 1, 0] i))).v463997 = 0 from (hL h7 E hE (![2, 1, 0] i)).2, mul_zero]
  have w333658 : z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 0 := by simp [z']
  have w922698 : z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 1 := by simp [z', w754179]
  have hz2 : z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 2 := by simp [z', w739633, h21]
  have hc := hC' h7 y z' hy0 w333658 w922698 hz2
  have w291060 : w812163 (P : ℕ) ((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 0 := by simp [w812163, v253188, v617641.v500975]
  have w093913 : w812163 (P : ℕ) ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 1 := by simp [w812163, v253188, v617641.v500975, w459886]
  have w898147 : w812163 (P : ℕ) OnePoint.infty = 2 := by simp [w812163, v253188, v617641.v500975]
  have w114136 := w920300.v173046.w935942 (P : ℕ) hP2 w182391 z'
    (by rw [hz2]; simp only [w182391, w291060, y, mul_smul]; rfl)
    (by rw [w922698]; simp only [w182391, w093913, y, mul_smul]; rfl)
    (by rw [w333658]; simp only [w182391, w898147, y, mul_smul]; rfl)
  have w360284 : w747023 (P : ℕ) = {((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), OnePoint.infty} := by
    ext x
    simp only [w747023, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v <;> simp [v253188, v617641.v500975]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [v253188, v617641.v500975]⟩
      · exact ⟨1, by simp [v253188, v617641.v500975]⟩
      · exact ⟨2, by simp [v253188, v617641.v500975]⟩
  have w100499 : v617641.v500975 (P : ℕ) (some 0) = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) := by simp [v617641.v500975]
  have w845218 : (ϖ : ℝ≥0) ≠ 0 := by
    intro h
    have : (ϖ : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hinv : ϖ⁻¹ = (3 : ℝ≥0) * (3 * ϖ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  show dist (w.A.w420401 P ((3 : ℝ≥0) • (v477383.w482450 w999859 (1, 0) ϖ R
      fun i => w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) J (w071925 i))).Y B))
    ((w.core P).v133105 (ϖ⁻¹ • v812354 (P : ℕ) (w747023 (P : ℕ)) w182391 (v617641.v500975 (P : ℕ) (some 0)))) ≤ w648824.v670591 sc 3
  rw [w360284, w100499, ← w114136, hinv, mul_smul, Core.w460046, v746865.w817772, w920300.v493898.w925054.w800711]
  have w833458 : ∀ i : Fin 3, dist (w.A.w420401 P ((w889322.smul (w364621 (w071925 i)) (w117314 (κ := κ) J (w071925 i))).Y B))
      ((w.core P).v133105 (y i)) ≤ 4 * w648824.v670591 sc 2 := by
    intro i
    show dist (w.A.w420401 P (w364621 (w071925 i) • (w117314 (κ := κ) J (w071925 i)).Y B))
      ((w.core P).v133105 (w364621 (w071925 i) • w279451 (w071925 i))) ≤ 4 * w648824.v670591 sc 2
    rw [v746865.w817772, Core.w460046, w920300.v493898.w925054.w800711, hbase i]
    have h := (hL h7 E hE (![2, 1, 0] i)).1
    exact mul_le_mul (w351557 _) h dist_nonneg (by norm_num)
  rw [Fin.sum_univ_three] at hc
  have w859713 := w776630 w955314
  have w308160 := w833458 0
  have w239942 := w833458 1
  have w667311 := w833458 2
  push_cast
  linarith

end w920300.Filter
