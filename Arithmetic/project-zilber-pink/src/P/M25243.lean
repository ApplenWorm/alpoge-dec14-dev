import P.M52171
import P.M02070

namespace w277889

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {F G : (σ → ℂ) → ℂ} {z : ℂ}

theorem w787938.mono (h : w787938 H A F) (hAB : A ≤ B) : w787938 H B F := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, ha, fun d => (hc d).mono (Nat.pow_le_pow_right (by omega) hAB)⟩

theorem w787938.congr (h : w787938 H A F) (hFG : ∀ ξ ∈ H, F ξ = G ξ) : w787938 H A G := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, fun ξ hξ => hFG ξ hξ ▸ ha ξ hξ, hc⟩

theorem w787938.const (h : IsOfFinOrder z) : w787938 H 0 fun _ => z := by
  classical
  refine ⟨MvPowerSeries.C z, w935909.const z, fun d => ?_⟩
  rw [pow_zero, MvPowerSeries.coeff_C]
  split_ifs
  · exact w624957.w251297 h
  · exact w624957.v665726

theorem w787938.v319878 (hz : IsOfFinOrder z) (h : w787938 H A F) : w787938 H A fun ξ => z * F ξ := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨MvPowerSeries.C z * a, (w935909.const z).mul ha, fun d => ?_⟩
  rw [MvPowerSeries.coeff_C_mul]
  simpa only [one_mul] using (w624957.w251297 hz).mul (hc d)

theorem w787938.v480196 (h : w787938 H A F) : w787938 H A fun ξ => -F ξ := by
  have hz : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩
  exact (h.v319878 hz).congr fun ξ _ => neg_one_mul (F ξ)

theorem w787938.mul (hF : w787938 H A F) (hG : w787938 H B G) :
    w787938 H (A + B + Fintype.card σ) fun ξ => F ξ * G ξ := by
  obtain ⟨a, ha, hca⟩ := hF
  obtain ⟨b, hb, hcb⟩ := hG
  exact ⟨a * b, ha.mul hb, w844975 hca hcb⟩

private theorem w334670 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i ∈ s, w787938 H A (F i)) :
    ∃ a, w935909 H a (fun ξ => ∑ i ∈ s, F i ξ) ∧
      ∀ d, w624957 (s.card * (d.degree + 2) ^ A) (MvPowerSeries.coeff d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MvPowerSeries.C 0, by simpa using w935909.const (H := H) 0, fun d => ?_⟩
    simpa using w624957.v665726
  | insert i s hi ih =>
    obtain ⟨a, ha, hca⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hcb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, by simpa only [Finset.sum_insert hi] using ha.add hb, fun d => ?_⟩
    rw [map_add, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (hca d).add (hcb d)

theorem w787938.v078602 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, w787938 H A (F i)) :
    w787938 H (A + s.card) fun ξ => ∑ i ∈ s, F i ξ := by
  obtain ⟨a, ha, hc⟩ := w334670 h
  refine ⟨a, ha, fun d => (hc d).mono ?_⟩
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

theorem w787938.v227210 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, w787938 H A (F i)) :
    w787938 H (s.card * (A + Fintype.card σ)) fun ξ => ∏ i ∈ s, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w787938.const (H := H) (IsOfFinOrder.one (G := ℂ))
  | insert i s hi ih =>
    have hm := (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (hm.mono (le_of_eq ?_)).congr fun ξ _ => by rw [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem w787938.pow (h : w787938 H A F) (k : ℕ) :
    w787938 H (k * (A + Fintype.card σ)) fun ξ => F ξ ^ k := by
  simpa using w787938.v227210 (s := Finset.range k) (F := fun _ => F) fun _ _ => h

theorem w787938.det {ι : Type} [Fintype ι] [DecidableEq ι] {F : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, w787938 H A fun ξ => F ξ i j) :
    w787938 H (Fintype.card ι * (A + Fintype.card σ) + (Fintype.card ι).factorial) fun ξ => (F ξ).det := by
  have w220495 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      w787938 H (Fintype.card ι * (A + Fintype.card σ)) fun ξ => Equiv.Perm.sign p • ∏ i, F ξ (p i) i := by
    intro p _
    have hp := w787938.v227210 (s := Finset.univ) (F := fun i ξ => F ξ (p i) i) fun i _ => h (p i) i
    rw [Finset.card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
    · exact hp.congr fun ξ _ => by rw [e, one_smul]
    · exact hp.v480196.congr fun ξ _ => by rw [e, Units.neg_smul, one_smul]
  have hs := w787938.v078602 w220495
  rw [Finset.card_univ, Fintype.card_perm] at hs
  exact hs.congr fun ξ _ => (Matrix.det_apply (F ξ)).symm

end w277889
