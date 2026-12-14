module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M14048
public import P.M60266
public import P.M23726
public import P.M60817
public import P.M19984
public import P.M28842

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w248216

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter

open Classical

theorem w988689 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (w007812 : ℕ) (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ w007812 →
    (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    w648824.w841544 sc →
    ∀ S : w908784 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.w514595 sc Q₁ ((w189047.w225257 (g a)).w321324 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      Le (w961946 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (w966174 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (w255945 r (w889322.v361912 fun a => (J a).tow223076.tow889322)))
        (w966174 (Real.toNNReal (2 / 5 * h)) w007812 fun v =>
      v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (w255945 r S.st.y))
        ((C * r * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1, hA⟩ := w977403.w996897 hH hT
  obtain ⟨e2, hB⟩ := w977403.w754723 hH hT
  obtain ⟨w694113, hF⟩ := w977403.w812297 hH hT
  obtain ⟨w033666, hG⟩ := w977403.w542240 hH hT
  refine ⟨max e1 (max e2 (max w694113 w033666)), fun ce hce => ?_⟩
  obtain ⟨C1, hA⟩ := hA ce (by omega)
  obtain ⟨w171972, hB⟩ := hB ce (by omega)
  obtain ⟨w534748, hF⟩ := hF ce (by omega)
  obtain ⟨w790561, hG⟩ := hG ce (by omega)
  refine ⟨max C1 (max w171972 (max w534748 w790561)), fun C hC A => ?_⟩
  obtain ⟨c1, hA⟩ := hA C (le_trans (le_max_left _ _) hC) A
  obtain ⟨c2, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC) A
  obtain ⟨w915672, hF⟩ := hF C (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  obtain ⟨w905775, hG⟩ := hG C (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  refine ⟨max c1 (max c2 (max w915672 w905775)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ w978939 w878374 hr1 hrm hmn w531083 hη w018422 hq w747603 hq' w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 w282965 S Q₀ Q₁ _ _ w307765 w146387 w790384 w801193 w762142 w050881 J R' w313588 w062886
  have w925635 := fun v w573381 => hA c (by omega) Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ w978939 w878374 hr1 hrm hmn w531083 hη w018422 hq w747603 hq' w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 w282965 S Q₀ Q₁ w307765 w146387 w790384 w801193 w762142 w050881 J R' w313588 w062886 v w573381
  have w547959 := fun v w573381 => hB c (by omega) Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ w978939 w878374 hr1 hrm hmn w531083 hη w018422 hq w747603 hq' w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 w282965 S Q₀ Q₁ w307765 w146387 w790384 w801193 w762142 w050881 J R' w313588 w062886 v w573381
  have w852486 := fun v w573381 => hF c (by omega) Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ w978939 w878374 hr1 hrm hmn w531083 hη w018422 hq w747603 hq' w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 w282965 S Q₀ Q₁ w307765 w146387 w790384 w801193 w762142 w050881 J R' w313588 w062886 v w573381
  have w648310 := hG c (by omega) Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ w978939 w878374 hr1 hrm hmn w531083 hη w018422 hq w747603 hq' w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 w282965 S Q₀ Q₁ w307765 w146387 w790384 w801193 w762142 w050881 J R' w313588 w062886
  have w605118 : ∀ i : Fin 3, w071925 i = some (-1) ∨ w071925 i = some (-2) ∨ w071925 i = none := by
    intro i
    fin_cases i <;> simp [w071925]
  have w735590 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) w282965.1
  have w767044 : 0 < h := lt_of_lt_of_le (pow_pos w735590 c) w978939.w712866
  have hϖ : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have w167635 : w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  unfold w966174
  refine w920300.v477383.w879698 (w920300.v477383.w196144 (w920300.v477383.w322387 w999859 w167635 (by norm_num) hϖ
    (fun i => w925635 (w071925 i) (w605118 i)) (fun i => w547959 (w071925 i) (w605118 i))
    (fun i => w852486 (w071925 i) (w605118 i))) 3) ?_
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [h3, add_mul]
  linarith

end w920300.v599355.w248216
