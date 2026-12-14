module

public import P.M87576
public import P.M80163
public import P.M12704
public import P.M11702
public import P.M42036
public import P.M33987

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458.w587482.w450418
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w451006 {E : w541013 L} (F : E.w958371) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.w132638
  have hq : 0 < (E.w646443 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.w431157; omega) hm
  show F.i < F.i + (E.w646443 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.w646443 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem w514222 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, ∀ j : Fin F.M,
      w225675 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) ^ 2 - (E.Z ^ k)⁻¹ ≤
        w530770 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) (E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) := by
  intro k
  obtain ⟨c₁, hc₁⟩ := w907917.w086354 (L := L)
  refine ⟨c₁ + k + 6, ?_⟩
  intro E hE F j
  classical
  have hcR : c₁ + k + 6 ≤ E.w229224 := hE.1
  have hZc : E.Z ^ (c₁ + k + 6) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.w562341
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : w920300.w668408 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hXs : w369767 (fun ω k' => F.w220291 k' ω) :=
    w063112.w949131 (E := F.X) (E' := fun ω k' => F.w220291 k' ω) F.w405995
  have w404303 : w369767 (F.w220291 j) := ((w834876 (E := F.w220291)).mp hXs).1 j
  have w050328 : ∀ a : w354910 L, w354910.w662836 E.g F.m a → w920300.w733139 E.w E.sc E.w229224 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.w654594, E.w989337, h⟩
  set a' : w354910 L := E.v500975 (w637528 F.V.1 F.V.2 F.r) with ha'
  have w976902 : w354910.w662836 E.g F.m a' := w481474.w680212 E fun τ' j' => by
    simp only [w637528]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  have hsum : F.s = F.y + a' := by
    have hV := w451006 F
    funext τ' k' μ
    simp only [w958371.s, w958371.y, ha', w541013.v500975, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [w637528]
    split_ifs <;> simp_all <;> omega
  have w083031 := w050328 _ (w907917.w165576 F)
  have w553500 := w050328 _ w976902
  have hTs : w920300.w733139 E.w E.sc E.w229224 E.B F.m (F.y + a') := hsum ▸ w050328 _ (w907917.w993398 F)
  set u := E.ℛ.w293067 F.y F.q₁ (F.w220291 j) with hu
  set v := E.ℛ.w293067 a' F.q₁ (F.w220291 j) with w573381
  set s' := E.ℛ.w293067 F.s F.q₁ (F.w220291 j) with hs'
  have hd : dist (u ⊞₂ v) s' ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm, hs', hsum]
    exact w920300.v476373.w830214 E.ℛ (by omega) w083031 w553500 hTs hq₁ w404303
  have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ w530770 u v :=
    w920300.v476373.w389633 E.ℛ (by omega) w083031 w553500 hq₁ hq₁ w404303 w404303
  have w046396 := w828581 u u v
  have w547274 := w206583 u
  have hlip := w000746 u (u ⊞₂ v) s'
  have w654061 : w225675 u ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T :=
    w920300.v476373.w353427 E.ℛ (by omega) (by omega) w083031 hq₁ w404303
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega : c₁ + k + 6 ≠ 0)).trans hZc
  have w522437 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.w982104
    have h1 : (Fintype.card E.w.D : ℝ) ≤ 5 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 5)).le
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le)
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.w126749.le
  have w143865 : 0 ≤ w225675 u := w603083 u
  have w247376 : w225675 u ≤ 1 + 2 * E.sc.T ^ 2 := by
    have h1 : w225675 u ^ 2 ≤ 2 * E.sc.T ^ 2 := w654061.trans (by nlinarith [w522437, hZT])
    nlinarith
  have w671926 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0 (sq_nonneg _)
  have w216720 : E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have w806963 : 0 < E.Z ^ k := pow_pos (by linarith) k
    rw [inv_eq_one_div, le_div_iff₀ w806963]
    have h1 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT k
    have h2 : 2 + 2 * E.sc.T ^ 2 ≤ 4 * E.sc.T ^ 2 := by nlinarith
    have h3 : 4 * E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.w229224 := by
      calc 4 * E.sc.T ^ (k + 4) ≤ E.sc.T * E.sc.T ^ (k + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = E.sc.T ^ (k + 5) := by ring
        _ ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : E.sc.e * E.sc.T ^ E.w229224 ≤ 1 := by
      rw [← le_div_iff₀ (pow_pos (by linarith) _), one_div]
      exact he
    calc E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) * E.Z ^ k
        ≤ E.sc.e * E.sc.T ^ 2 * (4 * E.sc.T ^ 2) * E.sc.T ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 w671926) h1 w806963.le (mul_nonneg w671926 (by positivity))
      _ = E.sc.e * (4 * E.sc.T ^ (k + 4)) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.w229224 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := h4
  have w728137 : w225675 u * dist (u ⊞₂ v) s' ≤ (1 + 2 * E.sc.T ^ 2) * (E.sc.e * E.sc.T ^ 2) :=
    mul_le_mul w247376 hd dist_nonneg (by positivity)
  linarith

end w920300.w541013.w415458.w587482.w450418

end
