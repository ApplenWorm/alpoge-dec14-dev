module

public import P.M42866
public import P.M26611
public import P.M80163
public import P.M88853
public import P.M42036
public import P.M02951
public import P.M00967

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w267916

variable {E : w541013 L}

theorem w166541 (F : E.w958371) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : F.y τ k μ = 0 ∨ F.y τ k μ = 1 := by
  have hi : F.i < E.w646443 := by have := F.w431157; omega
  simp only [w958371.y, w541013.v500975]
  rw [Finset.sum_eq_single F.i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)]
  · split_ifs
    · by_cases hμ : μ ∈ E.w317654 F.i
      · right
        simp [Set.indicator_of_mem hμ]
      · left
        simp [Set.indicator_of_notMem hμ]
    · left
      rfl
  · simp [w637528, hj]

theorem w473087 (F : E.w958371) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (F.y τ k μ : ℝ) * F.y τ k μ = F.y τ k μ := by
  rcases w166541 F τ k μ with h | h <;> simp [h]

theorem w868906 (F : E.w958371) (m : ℕ) : w850857 m F.y = w979548 m F.y F.y := by
  simp only [w850857, w979548, w604244, w081091, w473087]

theorem w033588 (m : ℕ) : w850857 m (0 : w354910 L) = 0 := by
  simp [w850857, w604244]

theorem w438578 (x : E.w.W.M.F) : w530770 x 0 = 0 := by
  simp [w903466.w530770, w903466.w225675]

theorem w598026 (E : w541013 L) (k : ℕ) : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w579332 : 0 < (E.Z ^ k)⁻¹ := by positivity
  have w084368 : E.Z⁻¹ * 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ w019127]
    linarith
  rw [pow_succ, mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left w084368 w579332.le]

theorem w465361 (E : w541013 L) {M : ℝ} {κ : ℕ} (hM : M ≤ E.Z ^ κ) (k : ℕ) :
    M * (E.Z ^ (k + κ + 1))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  calc M * (E.Z ^ (k + κ + 1))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (E.Z ^ (k + 1))⁻¹ := by
        rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add]
        field_simp

end w267916

open w267916 in
theorem w915326 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    w530770 (E.S.v040221 F.p) (E.S.v040221 F.w660904) ≤ w225675 F.w660904 ^ 2 + (E.Z ^ k)⁻¹ ∧ w225675 F.w660904 ^ 2 ≤ w530770 F.p F.w660904 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := w572716 (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, h₂⟩ := w230596 hH k'
  obtain ⟨c₃, h₃⟩ := w641658 (L := L)
  obtain ⟨c₄, h₄⟩ := w415458.w587482.w450418.w514222 hH (k + κ + 1)
  refine ⟨c₁ + c₂ + c₃ + c₄ + κ + k + 3, ?_⟩
  intro E hE F hM
  obtain ⟨w604799, w910240, w679150, w465483⟩ := h₃ E (hE.mono (by omega)) F
  obtain ⟨-, w932241⟩ := h₂ E (hE.mono (by omega)) F
  obtain ⟨-, hXs, -, w911548⟩ := w180326 F
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have hc3 : 3 ≤ E.w229224 := le_trans (by omega) hE.1
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w735590 : 0 < E.sc.T := lt_of_lt_of_le one_pos w857782
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have w166399 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right w166399 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have w404670 : E.sc.T ≠ 0 := w735590.ne'
          field_simp
  have w658307 : E.Z ^ (k + κ + 1) ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hE.2.1
  have w233168 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    have w646646 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
    calc (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ F.M * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (w251178.trans (inv_anti₀ (by positivity) w658307)) w646646
      _ ≤ (E.Z ^ (k + 1))⁻¹ := w465361 E hM k
  have w186242 := w598026 E k
  let w517334 : Option (Fin F.M) → w354910 L := fun i => i.elim F.w456816 fun _ => F.s
  let co : Option (Fin F.M) → w354910 L := fun i => i.elim 0 fun _ => F.y
  have w125360 := w604799 F.w456816 (by simp) F.q (by simp)
  have w799827 : w354910.w662836 E.g F.m (0 : w354910 L) := by
    have h := w122085 (w415458.w907917.w165576 F) (t := 0) zero_le_one
    rwa [zero_smul] at h
  have w172889 : ∀ i, E.w323743 F.m (w517334 i) (F.w397086 i) := by
    intro i
    cases i with
    | none => exact w125360
    | some _ => exact w604799 F.s (by simp) F.q₁ (by simp)
  have hFc : ∀ i, E.w323743 F.m (co i) (F.w397086 i) := by
    intro i
    cases i with
    | none => exact ⟨w125360.1, w125360.2.1, w125360.2.2.1, w799827, w125360.2.2.2.2⟩
    | some _ => exact w604799 F.y (by simp) F.q₁ (by simp)
  have w979950 : E.w328791 F.m (2 * F.r) (E.Z ^ k')⁻¹ (0 : w354910 L) := by
    intro q q' _ _ X X' _ _ _ _ _
    show dist (E.S.v040221 (E.ℛ.w293067 0 q X)) (E.S.v040221 (E.ℛ.w293067 0 q' X')) ≤ _
    rw [E.ℛ.zero, E.ℛ.zero, dist_self]
    positivity
  have w797648 : ∀ i, E.w328791 F.m (2 * F.r) (E.Z ^ k')⁻¹ (co i) := by
    intro i
    cases i with
    | none => exact w979950
    | some _ => exact w932241
  have hSo : ∀ i, E.v886155 F.m (2 * F.r) (F.w397086 i) := by
    intro i
    cases i with
    | none => exact w910240 F.q (by simp)
    | some _ => exact w910240 F.q₁ (by simp)
  have w132871 : ∀ i, F.w397086 i * E.Υ ≤ E.top := by
    intro i
    cases i with
    | none => exact w679150
    | some _ => exact w465483
  have hUo : ∀ i, w369767 (F.w110366 i) := (w834876.mp w911548).1
  have w050328 : ∀ {a : w354910 L} {q : ℕ}, E.w323743 F.m a q → w920300.w733139 E.w E.sc E.w229224 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  have w285842 : ∀ i, w521195 (E.ℛ.w293067 (w517334 i) (F.w397086 i) (F.w110366 i)) :=
    fun i => E.ℛ.w252960 _ (w050328 (w172889 i)) (w172889 i).2.2.2.2 (hUo i)
  have w755456 : ∀ i, v050344 (F.w110366 i) (E.ℛ.w293067 (w517334 i) (F.w397086 i) (F.w110366 i)) :=
    fun i => E.ℛ.fix _ (w050328 (w172889 i)) (w172889 i).2.2.2.2 (hUo i)
  have w291209 : ∀ i, w521195 (E.ℛ.w293067 (co i) (F.w397086 i) (F.w110366 i)) :=
    fun i => E.ℛ.w252960 _ (w050328 (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have w327966 : ∀ i, v050344 (F.w110366 i) (E.ℛ.w293067 (co i) (F.w397086 i) (F.w110366 i)) :=
    fun i => E.ℛ.fix _ (w050328 (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hp : E.w158919 w517334 F.w397086 F.w110366 = F.p := w920300.v476373.w352778 w911548 _ w285842 w755456
  have w336925 : E.w158919 co F.w397086 F.w110366 = F.w660904 := by
    refine (w920300.v476373.w352778 w911548 _ w291209 w327966).trans ?_
    show E.ℛ.w293067 0 F.q F.X ⊞₂ F.w660904 = F.w660904
    rw [E.ℛ.zero, w903466.w305512]
  have hfy := w604799 F.y (by simp) F.q₁ (by simp)
  have w123109 : ∀ j, w369767 (F.w220291 j) := (w834876.mp hXs).1
  have w328037 : ∀ j, w521195 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) := fun j => E.ℛ.w252960 _ (w050328 hfy) hfy.2.2.2.2 (w123109 j)
  have w726112 : ∀ j, v050344 (F.w220291 j) (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) :=
    fun j => E.ℛ.fix _ (w050328 hfy) hfy.2.2.2.2 (w123109 j)
  have w823462 : w225675 F.w660904 ^ 2 = ∑ j, w225675 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) ^ 2 := by
    rw [← w903466.w206583]
    rw [show F.w660904 = w381257 Finset.univ fun j => E.ℛ.w293067 F.y F.q₁ (F.w220291 j) from rfl]
    rw [w920300.v476373.w862793 hXs _ _ w328037 w328037 w726112 w726112]
    simp only [w903466.w206583]
  constructor
  ·
    have hmm := h₁ E (hE.mono (by omega)) F.m (2 * F.r) w517334 co F.w397086 F.w110366 ?_ ?_ w172889 hFc w797648 hSo w132871 w911548
    · rw [hp, w336925, Fintype.sum_option] at hmm
      have hsum : ∑ j : Fin F.M, w850857 F.m (co (some j)) = F.M * w979548 F.m F.y F.y := by
        show ∑ _j : Fin F.M, w850857 F.m F.y = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w868906]
      have h0 : w850857 F.m (co none) = 0 := w033588 F.m
      rw [hsum, h0, zero_add] at hmm
      have w570746 : ∀ j, w979548 F.m F.y F.y - E.sc.e * E.sc.T ^ 2 ≤ w225675 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) ^ 2 := by
        intro j
        have h := w920300.v476373.w169249 E.ℛ (by omega) (by omega) (w050328 hfy) (w050328 hfy)
          hfy.2.2.2.2 (w123109 j)
        rw [w903466.w206583] at h
        linarith [(abs_le.mp h).1]
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => w570746 j
      rw [Finset.sum_sub_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      rw [w823462]
      nlinarith [w233168, w186242]
    · rw [Fintype.card_option, Fintype.card_fin, pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
      nlinarith
    · have hr : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
      have hm := F.w032480
      have hZ2 : 2 ≤ E.Z * E.Z := by nlinarith
      push_cast
      nlinarith
  ·
    have hip : w530770 F.p F.w660904 = ∑ j, w530770 (E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) := by
      rw [← hp, ← w336925]
      unfold w541013.w158919
      rw [w920300.v476373.w862793 w911548 _ _ w285842 w291209 w755456 w327966, Fintype.sum_option]
      have h0 : w530770 (E.ℛ.w293067 (w517334 none) (F.w397086 none) (F.w110366 none)) (E.ℛ.w293067 (co none) (F.w397086 none) (F.w110366 none)) = 0 := by
        show w530770 (E.ℛ.w293067 F.w456816 F.q F.X) (E.ℛ.w293067 0 F.q F.X) = 0
        rw [E.ℛ.zero]
        exact w438578 _
      rw [h0, zero_add]
      rfl
    have w570746 : ∀ j, w225675 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) ^ 2 - (E.Z ^ (k + κ + 1))⁻¹ ≤
        w530770 (E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) := by
      intro j
      rw [w903466.w044525]
      exact h₄ E (hE.mono (by omega)) F j
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => w570746 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hMk := w465361 E hM k
    rw [hip, w823462]
    nlinarith [hMk, w186242, inv_pos.mpr (pow_pos w019127 (k + 1))]

end w920300.w541013

end
