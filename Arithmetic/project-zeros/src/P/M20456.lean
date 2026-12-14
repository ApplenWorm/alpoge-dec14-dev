module

public import P.M85473
public import P.M14356
public import P.M42866
public import P.M75290
public import P.M69489
public import P.M43038
public import P.M87635
public import P.M64123
public import P.M52753
public import P.M42036
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w665872
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w711016 (E : w541013 L) {m q : ℕ} [NeZero q] {a : w354910 L} {X : w131897 → w778835 E.w.D q}
    (hf : E.w323743 m a q) (hX : w369767 X) : (E.ℛ.w293067 a q X).v463997 = 0 := by
  obtain ⟨h1, hn, -, ha, hq⟩ := hf
  exact (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem w946388 (E : w541013 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (w381257 s u).v463997 = ∑ i ∈ s, (u i).v463997 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).v463997 = (l.map w560912.v463997).sum := by
    intro l
    induction l with
    | nil => simpa using w560912.w745794
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, w560912.w115079, ih]
  unfold w381257
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem w525529 : ∀ κ : ℕ, ∃ κ' c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    F.p.v463997 = 0 ∧ F.w660904.v463997 = 0 ∧ w225675 F.p ≤ E.Z ^ κ' ∧ w225675 F.w660904 ≤ E.Z ^ κ' := by
  intro κ
  obtain ⟨w229224, hR⟩ := w776504 (L := L)
  obtain ⟨cF, hF⟩ := w641658 (L := L)
  refine ⟨κ + 2, w229224 + cF, fun E hE F hM => ?_⟩
  obtain ⟨w604799, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, w836815, -, -⟩ := w180326 F
  have w844149 : E.w323743 F.m F.w456816 F.q := w604799 F.w456816 (by simp) F.q (by simp)
  have w596599 : E.w323743 F.m F.s F.q₁ := w604799 F.s (by simp) F.q₁ (by simp)
  have hfy : E.w323743 F.m F.y F.q₁ := w604799 F.y (by simp) F.q₁ (by simp)
  have w399732 : ∀ k, w369767 (F.w220291 k) := fun k => w387129.w673995 E F.w220291 w836815 k
  have hp0 : F.p.v463997 = 0 := by
    show (E.ℛ.w293067 F.w456816 F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k)).v463997 = 0
    rw [w560912.w115079, w711016 E w844149 hUX, w946388,
      Finset.sum_eq_zero fun k _ => w711016 E w596599 (w399732 k), add_zero]
  have w276530 : F.w660904.v463997 = 0 := by
    show (w381257 Finset.univ fun k => E.ℛ.w293067 F.y F.q₁ (F.w220291 k)).v463997 = 0
    rw [w946388]
    exact Finset.sum_eq_zero fun k _ => w711016 E hfy (w399732 k)
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hnr : ∀ {q : ℕ} [NeZero q] {a : w354910 L} {X : w131897 → w778835 E.w.D q}, E.w323743 F.m a q → w369767 X →
      w225675 (E.ℛ.w293067 a q X) ≤ E.Z := by
    intro q _ a X hf hX
    have h := hR E (hE.mono (by omega)) F.m q a X hf hX
    have h0 := w603083 (E.ℛ.w293067 a q X)
    nlinarith
  have hsum : ∀ a : w354910 L, E.w323743 F.m a F.q₁ →
      w225675 (w381257 Finset.univ fun k => E.ℛ.w293067 a F.q₁ (F.w220291 k)) ≤ E.Z ^ (κ + 1) := by
    intro a hf
    have h1 := w920300.w185903.w331343.w954858 (E := E) Finset.univ fun k => E.ℛ.w293067 a F.q₁ (F.w220291 k)
    have h2 : ∑ k : Fin F.M, w225675 (E.ℛ.w293067 a F.q₁ (F.w220291 k)) ≤ ∑ _k : Fin F.M, E.Z :=
      Finset.sum_le_sum fun k _ => hnr hf (w399732 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (F.M : ℝ) * E.Z ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hM (by linarith)
    rw [pow_succ]
    linarith
  have w180398 : E.Z ≤ E.Z ^ (κ + 1) := by simpa using pow_le_pow_right₀ w081952 (show 1 ≤ κ + 1 by omega)
  have hZ2 : 2 * E.Z ^ (κ + 1) ≤ E.Z ^ (κ + 2) := by
    rw [show κ + 2 = (κ + 1) + 1 by omega, pow_succ E.Z (κ + 1)]; nlinarith [one_le_pow₀ (n := κ + 1) w081952, E.w472339]
  refine ⟨hp0, w276530, ?_, ?_⟩
  · show w225675 (E.ℛ.w293067 F.w456816 F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k)) ≤ _
    have h1 := w920300.w717963.w342624 (E.ℛ.w293067 F.w456816 F.q F.X) (w381257 Finset.univ fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k))
    have h2 := hnr w844149 hUX
    have h3 := hsum F.s w596599
    linarith
  · have h3 := hsum F.y hfy
    have : w225675 F.w660904 ≤ E.Z ^ (κ + 1) := h3
    linarith [one_le_pow₀ (n := κ + 1) w081952]

theorem w769281 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (F.M : ℝ) ≤ E.Z ^ κ → (∀ j, -(E.Z ^ k)⁻¹ ≤ w530770 (F.w292559 j) F.p) ∧ -(E.Z ^ k)⁻¹ ≤ w530770 F.p F.w145145 := by
  intro κ k
  obtain ⟨cF, hF⟩ := w641658 (L := L)
  refine ⟨cF + (k + 2 * κ + 3), fun E hE F hM => ?_⟩
  obtain ⟨w604799, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, w836815, hUc, -⟩ := w180326 F
  have w399732 : ∀ k, w369767 (F.w220291 k) := fun k => w387129.w673995 E F.w220291 w836815 k
  have w844149 : E.w323743 F.m F.w456816 F.q := w604799 F.w456816 (by simp) F.q (by simp)
  have w596599 : E.w323743 F.m F.s F.q₁ := w604799 F.s (by simp) F.q₁ (by simp)
  have hfc : E.w323743 F.m F.c F.q := w604799 F.c (by simp) F.q (by simp)
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have hneg : ∀ {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : w354910 L} {X : w131897 → w778835 E.w.D q}
      {X' : w131897 → w778835 E.w.D q'}, E.w323743 F.m a q → E.w323743 F.m a' q' → w369767 X → w369767 X' →
      -(E.sc.e * E.sc.T ^ 2) ≤ w530770 (E.ℛ.w293067 a q X) (E.ℛ.w293067 a' q' X') := by
    intro q q' _ _ a a' X X' hf hf' hX hX'
    obtain ⟨h1, hn, -, ha, hq⟩ := hf
    obtain ⟨w860464, hn', -, ha', hq'⟩ := hf'
    exact E.ℛ.w389633 hc1 ⟨h1, hn, E.g, E.w654594, E.w989337, ha⟩ ⟨w860464, hn', E.g, E.w654594, E.w989337, ha'⟩ hq hq' hX hX'
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.w126749.le (by positivity)
  have w991838 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2 * κ + 1))⁻¹ := w964170.w711425 E _ (hE.mono (by omega))
  set ε := E.sc.e * E.sc.T ^ 2 with hε
  have w218842 : F.p = E.ℛ.w293067 F.w456816 F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k) := rfl
  have h1 : ∀ j, -((F.M : ℝ) + 1) * ε ≤ w530770 (F.w292559 j) F.p := by
    intro j
    rw [w218842]
    have hb := w828581 (F.w292559 j) (E.ℛ.w293067 F.w456816 F.q F.X) (w381257 Finset.univ fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k))
    have ht := v024065.w178441 Finset.univ (fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k)) (F.w292559 j)
    have h0 : -ε ≤ w530770 (F.w292559 j) (E.ℛ.w293067 F.w456816 F.q F.X) := hneg hfc w844149 (hUc j) hUX
    have hs : ∑ _k : Fin F.M, (-ε) ≤ ∑ k : Fin F.M, w530770 (F.w292559 j) (E.ℛ.w293067 F.s F.q₁ (F.w220291 k)) :=
      Finset.sum_le_sum fun k _ => hneg hfc w596599 (hUc j) (w399732 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have h2 : -((F.M : ℝ) * ((F.M : ℝ) + 1)) * ε ≤ w530770 F.p F.C := by
    have ht := v024065.w178441 Finset.univ F.w292559 F.p
    have hl : ∀ l, -((F.M : ℝ) + 1) * ε ≤ w530770 F.p (F.w292559 l) := fun l => by rw [w044525]; exact h1 l
    have hs : ∑ _l : Fin F.M, (-((F.M : ℝ) + 1) * ε) ≤ ∑ l : Fin F.M, w530770 F.p (F.w292559 l) :=
      Finset.sum_le_sum fun l _ => hl l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hC : w381257 Finset.univ F.w292559 = F.C := rfl
    rw [hC] at ht
    linarith
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.w392930
  have hK : 0 ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by positivity
  have h3 : -((F.M : ℝ) * ((F.M : ℝ) + 1) * ε) ≤ w530770 F.p F.w145145 := by
    have w672386 : w530770 F.p F.w145145 = (((F.M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * w530770 F.p F.C := by
      show w530770 F.p ((F.M : ℝ≥0)⁻¹ • F.C) = _
      rw [w659468]
    rw [w672386]
    push_cast
    have w846707 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    have w038255 : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have h4 := mul_le_mul_of_nonneg_left h2 w846707
    have h5 := mul_le_of_le_one_left hK w038255
    linarith
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w725415 : (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ 2 * E.Z ^ (2 * κ) := by
    have w806963 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ w081952
    have w911673 : (F.M : ℝ) + 1 ≤ 2 * E.Z ^ κ := by linarith
    calc (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ E.Z ^ κ * (2 * E.Z ^ κ) :=
          mul_le_mul hM w911673 (by positivity) (by positivity)
      _ = 2 * E.Z ^ (2 * κ) := by rw [two_mul κ, pow_add]; ring
  have w036682 : 2 * E.Z ^ (2 * κ) * (E.Z ^ (k + 2 * κ + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hA : 0 < E.Z ^ (2 * κ) := by positivity
    have hB : 0 < E.Z ^ k := by positivity
    rw [show E.Z ^ (k + 2 * κ + 1) = E.Z ^ (2 * κ) * E.Z ^ k * E.Z by rw [pow_succ, pow_add]; ring]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : (E.Z ^ k)⁻¹ * (E.Z ^ (2 * κ) * E.Z ^ k * E.Z) = E.Z ^ (2 * κ) * E.Z := by
      field_simp
    rw [he]
    nlinarith
  have w619423 : (F.M : ℝ) * ((F.M : ℝ) + 1) * ε ≤ (E.Z ^ k)⁻¹ := by
    have h7 := mul_le_mul w725415 w991838 hε0 (by positivity)
    linarith
  have w740289 : ((F.M : ℝ) + 1) * ε ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by
    have w376869 : 0 ≤ ((F.M : ℝ) + 1) * ε := by positivity
    nlinarith
  refine ⟨fun j => ?_, by linarith⟩
  have := h1 j
  linarith

end w920300.w541013.w665872

end
