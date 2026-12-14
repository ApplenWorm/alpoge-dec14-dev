import Mathlib
import P.M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.B.w235215

open scoped NNReal ENNReal

noncomputable section

def v957260 {w373012 : Type} [Fintype w373012] (f : w373012 →₀ ℕ) : ℕ := ∑ j, f j

theorem w763942 {w373012 : Type} [Fintype w373012] (f g : w373012 →₀ ℕ) : v957260 (f + g) = v957260 f + v957260 g := by
  simp [v957260, Finset.sum_add_distrib]

def v688272 {w373012 : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → w373012 →₀ ℕ) : w373012 →₀ ℕ := ∑ i, χ i • b i

theorem w824595 {w373012 : Type} {r : ℕ} (b : Fin r → w373012 →₀ ℕ) : v688272 0 b = 0 := by
  simp [v688272]

theorem w568853 {w373012 : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → w373012 →₀ ℕ) (i : Fin r) :
    v688272 (χ + Pi.single i 1) b = v688272 χ b + b i := by
  simp only [v688272, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

def w228222 {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) : ℂ := ∏ i, lam i ^ χ i

theorem w555537 {r : ℕ} (lam : Fin r → ℂ) : w228222 lam 0 = 1 := by
  simp [w228222]

theorem w534501 {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) (i : Fin r) :
    w228222 lam (χ + Pi.single i 1) = w228222 lam χ * lam i := by
  simp only [w228222, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem w135705 {σ : Type} [Fintype σ] (x : σ → ℂ) (a b : σ →₀ ℕ) :
    w211692.B.w595827 x (a + b) = w211692.B.w595827 x a * w211692.B.w595827 x b := by
  simp [w211692.B.w595827, pow_add, Finset.prod_mul_distrib]

theorem w658897 {w373012 : Type} {ℓ : ℕ} (κ : w373012 → Fin ℓ → ℚ) (a b : w373012 →₀ ℕ) :
    w211692.F.w927159 κ (a + b) = w211692.F.w927159 κ a + w211692.F.w927159 κ b := by
  unfold w211692.F.w927159
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ m n => by simp [add_smul])

theorem w307830 {w373012 : Type} [Finite w373012] (lt : (w373012 →₀ ℕ) → (w373012 →₀ ℕ) → Prop)
    [IsStrictTotalOrder (w373012 →₀ ℕ) lt] (w081924 : ∀ a b c, lt a b → lt (a + c) (b + c))
    (h0 : ∀ b, b ≠ 0 → lt 0 b) : WellFounded lt := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hdesc : ∀ m k, lt (f (m + k + 1)) (f m) := by
    intro m k
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact _root_.trans (hf (m + k + 1)) ih
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le (α := w373012 →₀ ℕ)) f
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  have hlt : lt (f n) (f m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    exact hdesc m k
  by_cases w579870 : d = 0
  · rw [w579870, add_zero] at hd
    rw [hd] at hlt
    exact irrefl _ hlt
  · have h1 := w081924 0 d (f m) (h0 d w579870)
    rw [zero_add, add_comm, ← hd] at h1
    exact irrefl _ (_root_.trans h1 hlt)

theorem w164239 {w373012 : Type} [Finite w373012] (E : Set (w373012 →₀ ℕ)) :
    ∃ G : Finset (w373012 →₀ ℕ), (∀ g ∈ G, g ∈ E) ∧ ∀ b ∈ E, ∃ g ∈ G, g ≤ b := by
  classical
  have hfin : {m | Minimal (· ∈ E) m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain
      (fun a ha b hb hab hle => hab (le_antisymm hle (hb.2 ha.1 hle)))
  refine ⟨hfin.toFinset, fun g hg => ((hfin.mem_toFinset).1 hg).1, fun b hb => ?_⟩
  obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) b hb
  exact ⟨g, (hfin.mem_toFinset).2 hg, hgb⟩

theorem v133275 {w373012 : Type} [Fintype w373012] {r : ℕ} (lt : (w373012 →₀ ℕ) → (w373012 →₀ ℕ) → Prop)
    (hwf : WellFounded lt) (w081924 : ∀ a b c, lt a b → lt (a + c) (b + c))
    (E : Set (w373012 →₀ ℕ)) (bs bs' : Fin r → w373012 →₀ ℕ) (hgen : ∀ b ∈ E, ∃ i, bs i ≤ b)
    (hlt : ∀ i, lt (bs' i) (bs i)) (b : w373012 →₀ ℕ) :
    ∃ (χ : Fin r → ℕ) (w277002 : w373012 →₀ ℕ), w277002 ∉ E ∧ b + v688272 χ bs' = w277002 + v688272 χ bs ∧
      v957260 b ≤ v957260 w277002 + (∑ i, v957260 (bs i)) * ∑ i, χ i ∧
      ∀ (ν : w373012 → ℂ) (lam : Fin r → ℂ), (∀ i, w211692.B.w595827 ν (bs i) = lam i * w211692.B.w595827 ν (bs' i)) →
        w211692.B.w595827 ν b = w228222 lam χ * w211692.B.w595827 ν w277002 := by
  induction b using hwf.induction with
  | _ b ih =>
  by_cases hb : b ∈ E
  · obtain ⟨i, hi⟩ := hgen b hb
    obtain ⟨δ, hδ⟩ := exists_add_of_le hi
    have hc : lt (bs' i + δ) b := by
      rw [hδ]
      exact w081924 _ _ δ (hlt i)
    obtain ⟨χ, w277002, w055743, w759487, w795580, w295639⟩ := ih (bs' i + δ) hc
    refine ⟨χ + (Pi.single i 1 : Fin r → ℕ), w277002, w055743, ?_, ?_, ?_⟩
    · rw [w568853, w568853, hδ]
      calc bs i + δ + (v688272 χ bs' + bs' i) = (bs' i + δ + v688272 χ bs') + bs i := by abel
        _ = (w277002 + v688272 χ bs) + bs i := by rw [w759487]
        _ = w277002 + (v688272 χ bs + bs i) := by abel
    · have e1 : v957260 b = v957260 (bs i) + v957260 δ := by rw [hδ]; exact w763942 _ _
      have e2 : v957260 (bs' i + δ) = v957260 (bs' i) + v957260 δ := w763942 _ _
      have w694113 : v957260 (bs i) ≤ ∑ k, v957260 (bs k) :=
        Finset.single_le_sum (f := fun k => v957260 (bs k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have w033666 : ∑ k, (χ + (Pi.single i 1 : Fin r → ℕ)) k = ∑ k, χ k + 1 := by
        simp [Finset.sum_add_distrib]
      rw [w033666, mul_add, mul_one]
      generalize (∑ k, v957260 (bs k)) * ∑ k, χ k = t at *
      generalize ∑ k, v957260 (bs k) = C at *
      omega
    · intro ν lam hrel
      rw [w534501, hδ, w135705, hrel i, mul_assoc, ← w135705, w295639 ν lam hrel]
      ring
  · refine ⟨0, b, hb, by simp [w824595], by simp, fun ν lam _ => by simp [w555537]⟩

def w893115 {Y w373012 : Type} [Finite w373012] (γ : Y ⊕ w373012 →₀ ℕ) : w373012 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ (Sum.inr j))

def w351251 {Y w373012 : Type} [Finite Y] [Finite w373012] {r : ℕ} (w344779 : (w373012 →₀ ℕ) → Fin r → ℕ)
    (w296325 : (w373012 →₀ ℕ) → w373012 →₀ ℕ) (γ : Y ⊕ w373012 →₀ ℕ) : Y ⊕ (Fin r ⊕ w373012) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun y => γ (Sum.inl y)) (Sum.elim (w344779 (w893115 γ)) (fun j => w296325 (w893115 γ) j)))

def w129255 {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  Function.extend e (fun γ => MvPowerSeries.coeff γ Φ) 0

theorem w189576 {σ τ : Type} {e : (σ →₀ ℕ) → (τ →₀ ℕ)} (he : Function.Injective e)
    (Φ : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (e γ) (w129255 e Φ) = MvPowerSeries.coeff γ Φ := by
  rw [MvPowerSeries.coeff_apply]
  exact he.extend_apply _ _ _

theorem w391431 {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ)
    (γ' : τ →₀ ℕ) (h : ¬ ∃ γ, e γ = γ') : MvPowerSeries.coeff γ' (w129255 e Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply]
  unfold w129255
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem w618559 {Y w373012 : Type} [Finite Y] [Finite w373012] {r : ℕ} (w344779 : (w373012 →₀ ℕ) → Fin r → ℕ)
    (w296325 : (w373012 →₀ ℕ) → w373012 →₀ ℕ) (γ : Y ⊕ w373012 →₀ ℕ) :
    w211692.B.w028931 (w351251 w344779 w296325 γ) = w296325 (w893115 γ) := by
  ext j
  simp only [w211692.B.w028931, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rfl


theorem w215451 {Y w373012 : Type} [Fintype Y] [Fintype w373012] {r : ℕ} (w344779 : (w373012 →₀ ℕ) → Fin r → ℕ)
    (w296325 : (w373012 →₀ ℕ) → w373012 →₀ ℕ) (bs bs' : Fin r → w373012 →₀ ℕ)
    (w759487 : ∀ b, b + v688272 (w344779 b) bs' = w296325 b + v688272 (w344779 b) bs) :
    Function.Injective (w351251 (Y := Y) w344779 w296325) := by
  intro w674276 w780643 h
  have hY : ∀ y, w674276 (Sum.inl y) = w780643 (Sum.inl y) := fun y => DFunLike.congr_fun h (Sum.inl y)
  have w613870 : w344779 (w893115 w674276) = w344779 (w893115 w780643) :=
    funext fun i => DFunLike.congr_fun h (Sum.inr (Sum.inl i))
  have w055743 : w296325 (w893115 w674276) = w296325 (w893115 w780643) :=
    Finsupp.ext fun j => DFunLike.congr_fun h (Sum.inr (Sum.inr j))
  have w247376 : w893115 w674276 = w893115 w780643 := by
    have h1 := w759487 (w893115 w674276)
    have h2 := w759487 (w893115 w780643)
    rw [w613870, w055743, ← h2] at h1
    exact add_right_cancel h1
  ext k
  rcases k with y | j
  · exact hY y
  · exact DFunLike.congr_fun w247376 j

theorem w867951 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    w211692.B.wt ρ α = ((∏ i, ρ i ^ α i : ℝ≥0) : ℝ≥0∞) := by
  simp [w211692.B.wt]

theorem w569586 {Y w373012 : Type} [Fintype Y] [Fintype w373012] {r : ℕ} (w344779 : (w373012 →₀ ℕ) → Fin r → ℕ)
    (w296325 : (w373012 →₀ ℕ) → w373012 →₀ ℕ) (C : ℕ)
    (w795580 : ∀ b, v957260 b ≤ v957260 (w296325 b) + C * ∑ i, w344779 b i)
    (w873201 : Y ⊕ w373012 → ℝ≥0) (s : ℝ≥0) (hs1 : s ≤ 1) (hs : ∀ k, s ≤ w873201 k) (γ : Y ⊕ w373012 →₀ ℕ) :
    w211692.B.wt (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : w373012 => s)))
      (w351251 w344779 w296325 γ) ≤ w211692.B.wt w873201 γ := by
  rw [w867951, w867951, ENNReal.coe_le_coe]
  have hd := w795580 (w893115 γ)
  have e1 : (∏ k, (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : w373012 => s)) k)
      ^ (w351251 w344779 w296325 γ k)) =
      s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, w344779 (w893115 γ) i + v957260 (w296325 (w893115 γ)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_add, pow_mul]
    rfl
  have e2 : (∏ k, s ^ γ k) = s ^ (∑ a, γ (Sum.inl a) + v957260 (w893115 γ)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type]
    rfl
  rw [e1]
  calc s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, w344779 (w893115 γ) i + v957260 (w296325 (w893115 γ))))
      ≤ s ^ (∑ a, γ (Sum.inl a) + v957260 (w893115 γ)) :=
        pow_le_pow_of_le_one (zero_le) hs1 (by omega)
    _ = ∏ k, s ^ γ k := e2.symm
    _ ≤ ∏ k, w873201 k ^ γ k :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun k _ => pow_le_pow_left₀ (zero_le) (hs k) _)

theorem w952066 {Y w373012 : Type} [Fintype Y] [Fintype w373012] {r : ℕ} (w344779 : (w373012 →₀ ℕ) → Fin r → ℕ)
    (w296325 : (w373012 →₀ ℕ) → w373012 →₀ ℕ) (y : Y → ℂ) (lam : Fin r → ℂ) (ν : w373012 → ℂ) (γ : Y ⊕ w373012 →₀ ℕ)
    (hm : w211692.B.w595827 ν (w893115 γ) = w228222 lam (w344779 (w893115 γ)) * w211692.B.w595827 ν (w296325 (w893115 γ))) :
    w211692.B.w595827 (Sum.elim y (Sum.elim lam ν)) (w351251 w344779 w296325 γ) = w211692.B.w595827 (Sum.elim y ν) γ := by
  have h1 : w211692.B.w595827 (Sum.elim y ν) γ = (∏ a, y a ^ γ (Sum.inl a)) * w211692.B.w595827 ν (w893115 γ) := by
    simp only [w211692.B.w595827, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have h2 : w211692.B.w595827 (Sum.elim y (Sum.elim lam ν)) (w351251 w344779 w296325 γ) =
      (∏ a, y a ^ γ (Sum.inl a)) * (w228222 lam (w344779 (w893115 γ)) * w211692.B.w595827 ν (w296325 (w893115 γ))) := by
    simp only [w211692.B.w595827, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, w228222]; rfl
  rw [h1, h2, hm]

theorem w930764 {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ≥0) (k : ι) :
    ∏ i, min 1 (ρ i) ≤ ρ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hp : ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _)
  calc min 1 (ρ k) * ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ min 1 (ρ k) * 1 := by gcongr
    _ ≤ ρ k := by rw [mul_one]; exact min_le_right _ _

end

end w211692.B.w235215

namespace w211692.B

open scoped NNReal ENNReal

theorem w389173 : w211692.B.w455145 := by
  intro Y w373012 _ _ ℓ lt hlt w081924 h0 κ
  have := hlt
  classical
  have hwf := w235215.w307830 lt w081924 h0
  let E : Set (w373012 →₀ ℕ) := {b | ∃ b', lt b' b ∧ w211692.F.w927159 κ b' = w211692.F.w927159 κ b}
  obtain ⟨G, hGE, hG⟩ := w235215.w164239 E
  let bs : Fin G.card → w373012 →₀ ℕ := fun i => (G.equivFin.symm i : w373012 →₀ ℕ)
  have w208581 : ∀ i, ∃ b', lt b' (bs i) ∧ w211692.F.w927159 κ b' = w211692.F.w927159 κ (bs i) :=
    fun i => hGE _ (G.equivFin.symm i).2
  choose bs' w477650 using w208581
  have hgen : ∀ b ∈ E, ∃ i, bs i ≤ b := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := hG b hb
    exact ⟨G.equivFin ⟨g, hg⟩, by simpa [bs] using hgb⟩
  have hdist : ∀ w747348 w583709, w747348 ∉ E → w583709 ∉ E → w211692.F.w927159 κ w747348 = w211692.F.w927159 κ w583709 → w747348 = w583709 := by
    intro w747348 w583709 h1 h2 hk
    refine Std.Trichotomous.trichotomous (r := lt) w747348 w583709 ?_ ?_
    · intro h
      apply h2
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨w747348, h, hk⟩
    · intro h
      apply h1
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨w583709, h, hk.symm⟩
  refine ⟨G.card, bs, bs', fun i => ⟨(w477650 i).1, (w477650 i).2.symm⟩, ?_⟩
  intro Φ hΦ
  choose w344779 w296325 w456602 w759487 w795580 w295639 using
    w235215.v133275 lt hwf w081924 E bs bs' hgen (fun i => (w477650 i).1)
  have he : Function.Injective (w235215.w351251 (Y := Y) w344779 w296325) := w235215.w215451 w344779 w296325 bs bs' w759487
  have hr : ∀ w570956, MvPowerSeries.coeff w570956 (w235215.w129255 (w235215.w351251 (Y := Y) w344779 w296325) Φ) ≠ 0 →
      ∃ a, w235215.w351251 (Y := Y) w344779 w296325 a = w570956 := by
    intro w570956 h
    by_contra hn
    exact h (w235215.w391431 _ Φ w570956 hn)
  refine ⟨w235215.w129255 (w235215.w351251 (Y := Y) w344779 w296325) Φ, ?_, ?_, ?_⟩
  · rw [w211692.B.w636764, Set.mem_ofPred_eq] at hΦ ⊢
    obtain ⟨w873201, hpos, hfin⟩ := hΦ
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ ∀ k, s ≤ w873201 k :=
      ⟨_, Finset.prod_pos (fun k _ => lt_min one_pos (hpos k)),
        Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _),
        w235215.w930764 w873201⟩
    refine ⟨Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin G.card => s ^ (∑ i, w235215.v957260 (bs i)))
      (fun _ : w373012 => s)), ?_, ?_⟩
    · intro k
      rcases k with y | i | j
      · exact hs0
      · exact pow_pos hs0 _
      · exact hs0
    · refine lt_of_le_of_lt ?_ hfin
      unfold w211692.B.w982518
      rw [← he.tsum_eq]
      · refine ENNReal.tsum_le_tsum fun γ => ?_
        rw [w235215.w189576 he]
        have hw := w235215.w569586 w344779 w296325 _ w795580 w873201 s hs1 hs γ
        gcongr
      · intro γ' hγ'
        by_contra hn
        apply hγ'
        simp [w235215.w391431 _ Φ γ' hn]
  · intro γ γ' h1 h2 hk
    obtain ⟨a, rfl⟩ := hr γ h1
    obtain ⟨a', rfl⟩ := hr γ' h2
    rw [w235215.w618559, w235215.w618559] at hk ⊢
    exact hdist _ _ (w456602 _) (w456602 _) hk
  · refine ⟨1, one_pos, le_rfl, 0, ?_⟩
    intro y lam ν _ _ _ hrel
    unfold w211692.B.ev w211692.B.w588466
    rw [← he.tsum_eq]
    · refine tsum_congr fun γ => ?_
      rw [w235215.w189576 he, w235215.w952066 w344779 w296325 y lam ν γ (w295639 _ ν lam hrel)]
    · intro γ' hγ'
      by_contra hn
      apply hγ'
      simp [w235215.w391431 _ Φ γ' hn]

end w211692.B
