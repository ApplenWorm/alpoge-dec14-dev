module
public import P.M58418
public import P.M09036
public import P.M82894
public import P.M63088
public import P.M97058
public import P.M04715
public import P.M11961

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w883580.Field.v690086.w993584.w665345
open w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w689320 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (h : (w663863 p j α : w820567 κ Ps n) = w663863 p j' α') : α = α' := by
  unfold w663863 at h
  split_ifs at h <;> simp_all

theorem w593031 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≠ 0) (α : κ) :
    (w663863 p j α : w820567 κ Ps n) =
      Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := if_neg hj

theorem w346618 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≤ 2 * n) (α : κ) :
    (w663863 p j α : w820567 κ Ps n) ≠ w663863 p (j + 1) α := by
  intro h
  rw [w593031 p (Nat.succ_ne_zero j)] at h
  by_cases h0 : j = 0
  · subst h0
    simp [w663863] at h
  · rw [w593031 p h0] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem w978608 {κ ν : Type} [Fintype κ] [DecidableEq κ] (F : (κ → ν) → ℝ) (a b : κ → ν) (ε : ℝ)
    (h : ∀ (M : Finset κ) (α₀ : κ), α₀ ∉ M →
      F (fun α => if α ∈ M then b α else a α) ≤
        F (Function.update (fun α => if α ∈ M then b α else a α) α₀ (b α₀)) + ε) :
    F a ≤ F b + Fintype.card κ * ε := by
  have key : ∀ M : Finset κ, F a ≤ F (fun α => if α ∈ M then b α else a α) + M.card * ε := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert x M hx ih =>
      have h1 := h M x hx
      have e : Function.update (fun α => if α ∈ M then b α else a α) x (b x) =
          fun α => if α ∈ insert x M then b α else a α := by
        funext α
        by_cases hα : α = x
        · subst hα; simp
        · simp [Function.update, hα]
      rw [e] at h1
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have := key Finset.univ
  simpa using this

theorem w774511 (G : ℕ → ℝ) (n k : ℕ) (ε : ℝ) (h : ∀ j, n ≤ j → j < n + k → G j ≤ G (j + 1) + ε) :
    G n ≤ G (n + k) + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (n + k) (by omega) (by omega)
    show G n ≤ G (n + k + 1) + ((k + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

theorem w308323 (β η a t P : ℝ) (f : ℕ) (hβ : 0 < β) (hf : 1 ≤ f) (hP : 0 < P)
    (w306891 : 16 * Real.exp ((t - a) * η) ≤ P) :
    P ^ (f - 1) * (β * Real.exp (t * η)) ≤ P ^ f * (β * Real.exp (a * η)) / 2 := by
  have hA : 0 ≤ P ^ (f - 1) * (β * Real.exp (a * η)) := by positivity
  have he : Real.exp (t * η) = Real.exp (a * η) * Real.exp ((t - a) * η) := by
    rw [← Real.exp_add]; ring_nf
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  rw [he, hPf]
  have h2 : Real.exp ((t - a) * η) ≤ P / 2 := by linarith [Real.exp_pos ((t - a) * η)]
  calc P ^ (f - 1) * (β * (Real.exp (a * η) * Real.exp ((t - a) * η)))
      = (P ^ (f - 1) * (β * Real.exp (a * η))) * Real.exp ((t - a) * η) := by ring
    _ ≤ (P ^ (f - 1) * (β * Real.exp (a * η))) * (P / 2) := mul_le_mul_of_nonneg_left h2 hA
    _ = P ^ (f - 1) * P * (β * Real.exp (a * η)) / 2 := by ring

theorem w255423 (x y P : ℝ) (f : ℕ) (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  have hq : 0 ≤ P ^ (f - 1) := by positivity
  have h' : 4 * x ≤ y * P := by rwa [div_le_iff₀ hP] at h
  rw [hPf]
  nlinarith [mul_le_mul_of_nonneg_left h' hq, mul_nonneg hq hx]

theorem w136579 (g : w566519) {i i' : ℕ} (h : i ≤ i') : w484201 g i ≤ w484201 g i' := by
  unfold w484201
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) g.w890138.le)) g.w751549.le

theorem w566137 (g : w566519) (i : ℕ) : g.β ≤ w484201 g i := by
  have := w136579 g (Nat.zero_le i)
  simpa [w484201] using this

theorem w347385 (g : w566519) (i : ℕ) : Real.exp (-g.η) * w484201 g (i + 1) = w484201 g i := by
  unfold w484201
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

end w883580.Field.v690086.w993584.w665345

namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w328359 (hH : w416668 L) : ∃ w168776 : ℕ, 10 ≤ w168776 ∧ ∀ c₂ : ℕ, w168776 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504; ∀ p (hp : p ∈ Ps),
      w530770 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843))
               (w.w420401 p ((U.ctx p hp).U.w978769 _ ((U.ctx p hp).w858108 fun α => (U.w033691 p hp).2 _)
                 fun α => U.lv.w117843 (w663863 ⟨p, hp⟩ sc.n α))) ≤
        w530770 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843))
          (w.w420401 p ((U.ctx p hp).U.w978769 _ ((U.ctx p hp).w858108 fun α => (U.w033691 p hp).2 _)
            fun α => U.lv.w117843 (w663863 ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by

  obtain ⟨w929975, w970366, hA⟩ := w931721 hH
  obtain ⟨w010438, w536415, hB⟩ := w665979 hH
  refine ⟨max w929975 w010438, le_trans (by norm_num) (le_trans w970366 (le_max_left _ _)), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨c1, h1⟩ := w658316 (L := L) c₂ cF
  obtain ⟨c2, h2⟩ := w668561 (L := L) c₂ cF
  obtain ⟨w915672, h3⟩ := w635910 (L := L) c₂ cF
  obtain ⟨w905775, h4⟩ := w832832.w312805 hH c₂ cF
  refine ⟨max (max c1 c2) (max w915672 w905775), ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.w536504
  have hc1 : c1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have w009678 : c2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : w915672 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have w148024 : w905775 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have w621878 := h4 c w148024 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U
  have w398159 := U.w033691 p hp
  have w050955 : (U.ctx p hp).iA = iA := U.w600412 p hp
  have w313416 := h3 c hc3 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp hσ
  have hn1 : 1 ≤ sc.n := sc.w098468
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w491383 : Real.exp (g.K * g.η) ≤ sc.T := hyp.w654594.1.2.2.1
  have hf := w039709.w472434 p
  have w094430 : (0 : ℝ) < w147085 p := by exact_mod_cast p.1.P.2.pos
  have w146387 : (1 : ℝ) ≤ w998438 p := one_le_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le)
  have hunif : w369767 (fun o γ => U.lv.w117843 γ o) := (w357961.w080701.w352282.w477848 U.lv.w802675).1
  have hε : sc.T ^ (-30 : ℤ) = (sc.T ^ 30)⁻¹ := by rw [zpow_neg]; norm_cast
  have w930558 : ∀ k, k ≠ 0 → k ≤ 2 * sc.n + 1 → ∀ α,
      (U.ctx p hp).v886155 (w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ k α)) := by
    intro k hk _ α
    rw [w665345.w593031 _ hk]
    exact h1 c hc1 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp α _
  have w622636 : ∀ i, i ≤ g.K → w484201 g i ≤ g.β * sc.T ^ 2 := by
    intro i hi
    unfold w484201
    refine mul_le_mul_of_nonneg_left ?_ g.w751549.le
    calc Real.exp (i * g.η) ≤ Real.exp (g.K * g.η) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) g.w890138.le)
      _ ≤ sc.T := w491383
      _ ≤ sc.T ^ 2 := by nlinarith
  have w306891 : ∀ α : κ, (16 : ℝ) ≤ w147085 p := by
    intro α
    have h := (hyp.w473136 p hp).2.2.2 α
    have : (1 : ℝ) ≤ Real.exp ((w563421 α - iA α : ℝ) * g.η) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles α).1)) g.w890138.le)
    linarith
  let F : (κ → w820567 κ Ps sc.n) → ℝ := fun pos =>
    w530770 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843))
      (w.w420401 p ((U.ctx p hp).U.w978769 (fun α => w115894 (Ps := Ps) g sc.T sc.n q (pos α))
        ((U.ctx p hp).w858108 fun α => w398159.2 (pos α)) fun α => U.lv.w117843 (pos α)))
  have w378092 : ∀ j, sc.n ≤ j → j < sc.n + (sc.n + 1) →
      F (fun α => w663863 ⟨p, hp⟩ j α) ≤
        F (fun α => w663863 ⟨p, hp⟩ (j + 1) α) + Fintype.card κ * (sc.T ^ 30)⁻¹ := by
    intro j hj1 hj2
    apply w665345.w978608
    intro M α₀ hα₀
    have hj0 : j ≠ 0 := by omega
    have hxy := w665345.w346618 (κ := κ) (Ps := Ps) (n := sc.n) ⟨p, hp⟩
      (by omega : j ≤ 2 * sc.n) α₀
    have hinj : Function.Injective (fun α => if α ∈ M then w663863 ⟨p, hp⟩ (j + 1) α
        else (w663863 ⟨p, hp⟩ j α : w820567 κ Ps sc.n)) := by
      intro α α' h
      simp only at h
      split_ifs at h <;> exact w665345.w689320 _ h
    have hy : (w663863 ⟨p, hp⟩ (j + 1) α₀ : w820567 κ Ps sc.n) ∉ Set.range (fun α => if α ∈ M then
        w663863 ⟨p, hp⟩ (j + 1) α else (w663863 ⟨p, hp⟩ j α : w820567 κ Ps sc.n)) := by
      rintro ⟨α, hα⟩
      have e : α = α₀ := by
        simp only at hα
        split_ifs at hα <;> exact w665345.w689320 _ hα
      subst e
      simp only [hα₀, if_false] at hα
      exact hxy hα
    have hpos : (fun α => if α ∈ M then w663863 ⟨p, hp⟩ (j + 1) α
        else (w663863 ⟨p, hp⟩ j α : w820567 κ Ps sc.n)) α₀ = w663863 ⟨p, hp⟩ j α₀ := by
      simp [hα₀]
    have w871604 : ∀ α, (U.ctx p hp).v886155 (w115894 (Ps := Ps) g sc.T sc.n q ((fun α => if α ∈ M then
        w663863 ⟨p, hp⟩ (j + 1) α else (w663863 ⟨p, hp⟩ j α : w820567 κ Ps sc.n)) α)) := by
      intro α
      simp only
      split_ifs
      · exact w930558 (j + 1) (by omega) (by omega) α
      · exact w930558 j hj0 (by omega) α
    have hΓ : (w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ j α₀) := by
      exact_mod_cast h2 c w009678 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have w346592 : ∀ m μ, (w564402 (w477810 g sc.T) ((U.ctx p hp).iA α₀) (w998438 p) m μ : ℝ) ≠ 0 →
        w484201 g (iA α₀ + 1) ≤ μ ∧ μ ≤ w484201 g (iA α₀) * w998438 p * Real.exp (-g.η) := by
      intro m μ hm
      have hP := (w962778 (w477810 g sc.T) ((U.ctx p hp).iA α₀) w146387).2.2.2 m μ
        (fun h => hm (by rw [h, NNReal.coe_zero]))
      rw [w050955] at hP
      exact ⟨hP.1.le, hP.2⟩
    have w971163 : 0 ≤ w484201 g (iA α₀) := le_trans g.w751549.le (w665345.w566137 g _)
    rcases Nat.lt_or_ge j (sc.n + 1) with hjn | hjn
    ·
      have hj : j = sc.n := by omega
      subst hj
      have := hA c₂ (le_trans (le_max_left _ _) hc₂) cF hcF w U.sc₂ (w477810 g sc.T) sc.T σ p κ (U.ctx p hp)
        (w820567 κ Ps sc.n) (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S) _ U.lv.Λ le_rfl
        w398159 w621878.1 U.lv.w117843 hunif w621878.2
        (w663863 ⟨p, hp⟩ sc.n α₀) (w663863 ⟨p, hp⟩ (sc.n + 1) α₀) (w484201 g (iA α₀)) (w484201 g (w563421 α₀))
        hxy hσ (w665345.w566137 g _) (w665345.w136579 g (hyp.tiles α₀).1)
        (w622636 _ (hyp.tiles α₀).2)
        (w930558 _ hj0 (by omega) α₀) (w930558 _ (by omega) (by omega) α₀) hΓ
        _ hinj w871604 α₀ hpos hy _ _ w346592 (w313416 α₀).2.1
        (w665345.w136579 g (Nat.le_succ _))
        (by
          have := w665345.w308323 g.β g.η (iA α₀) (w563421 α₀) (w147085 p) (w852458 p) g.w751549 hf w094430
            ((hyp.w473136 p hp).2.2.2 α₀)
          unfold w484201 w998438
          exact this)
        (le_of_eq (by show _ = Real.exp (-g.η) * _ * _; ring))
      rw [hε] at this
      exact this
    ·
      obtain ⟨r, hr⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
      subst hr
      have hrn : r < sc.n := by omega
      have hO := (w313416 α₀).2.2 r hrn
      rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by ring] at hO
      have w368823 : 4 ≤ w147085 p := by
        have := w306891 α₀
        exact_mod_cast (by linarith : (4 : ℝ) ≤ w147085 p)
      have w935669 := w700633 g (iA α₀) (w147085 p) w368823
      have := hB c₂ (le_trans (le_max_right _ _) hc₂) cF hcF w U.sc₂ (w477810 g sc.T) sc.T σ p κ (U.ctx p hp)
        (w820567 κ Ps sc.n) (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S) _ U.lv.Λ le_rfl
        w398159 w621878.1 U.lv.w117843 hunif w621878.2
        (w663863 ⟨p, hp⟩ (sc.n + 1 + r) α₀) (w663863 ⟨p, hp⟩ (sc.n + 1 + r + 1) α₀)
        (w484201 g (w740515 g (iA α₀) (w147085 p))) (w484201 g (iA α₀))
        hxy hσ (w665345.w566137 g _) (w665345.w136579 g (Nat.sub_le _ _))
        (w622636 _ ((hyp.tiles α₀).1.trans (hyp.tiles α₀).2))
        (w930558 _ hj0 (by omega) α₀) (w930558 _ (by omega) (by omega) α₀) hΓ
        _ hinj w871604 α₀ hpos hy _ _ w346592 hO
        (le_of_eq (w665345.w347385 g (iA α₀)).symm)
        (mul_le_of_le_one_right (mul_nonneg w971163 (by linarith))
          (Real.exp_le_one_iff.2 (by linarith [g.w890138, (w477810 g sc.T).w890138])))
        (by
          have := w665345.w255423 (w484201 g (iA α₀)) (w484201 g (w740515 g (iA α₀) (w147085 p))) (w147085 p) (w852458 p)
            w971163 hf w094430 w935669.1
          unfold w998438
          rw [mul_comm (w484201 g (iA α₀))]
          exact this)
      rw [hε] at this
      exact this
  have hch := w665345.w774511 (fun j => F (fun α => w663863 ⟨p, hp⟩ j α)) sc.n (sc.n + 1) _ w378092
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring] at hch
  have e : ((sc.n + 1 : ℕ) : ℝ) * (Fintype.card κ * (sc.T ^ 30)⁻¹) =
      (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by push_cast; ring
  rw [e] at hch
  exact hch

end w883580.Field.v690086.w993584
