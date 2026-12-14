module

public import P.M87576
public import P.M80163
public import P.M12704
public import P.M88853
public import P.M43692
public import P.M42036
public import P.M02951
public import P.M00967
public import P.M33987

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458.w587482
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w529125 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * w225675 F.w660904 ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ (E.A : ℝ) * w530770 F.w660904 (w244122 F) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := w907917.w086354 (L := L)
  obtain ⟨c₂, hc₂⟩ := w450418.w514222 hH (k + κ + 1)
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM
  classical
  have hq₁ : w920300.w668408 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have w570746 := hc₂ E (hE.mono (by omega)) F
  have hXs : w369767 (fun ω k' => F.w220291 k' ω) :=
    w063112.w949131 (E := F.X) (E' := fun ω k' => F.w220291 k' ω) F.w405995
  have w123109 : ∀ k', w369767 (F.w220291 k') := (w834876 (E := F.w220291)).mp hXs |>.1
  have w050328 : ∀ a : w354910 L, w354910.w662836 E.g F.m a → w920300.w733139 E.w E.sc E.w229224 E.B F.m a :=
    fun a h => ⟨F.w562341, F.m_le_n, E.g, E.w654594, E.w989337, h⟩
  have w083031 := w050328 _ (w907917.w165576 F)
  have hTs := w050328 _ (w907917.w993398 F)
  have w328037 : ∀ j, w521195 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) := fun j => E.ℛ.w252960 _ w083031 hq₁ (w123109 j)
  have w726112 : ∀ j, v050344 (F.w220291 j) (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) := fun j => E.ℛ.fix _ w083031 hq₁ (w123109 j)
  have hsN : ∀ j, w521195 (E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) := fun j => E.ℛ.w252960 _ hTs hq₁ (w123109 j)
  have hsF : ∀ j, v050344 (F.w220291 j) (E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) := fun j => E.ℛ.fix _ hTs hq₁ (w123109 j)
  have h1 : w530770 F.w660904 (w244122 F) =
      ∑ j, w530770 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) (E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) :=
    w920300.v476373.w862793 hXs _ _ w328037 hsN w726112 hsF
  have h2 : w225675 F.w660904 ^ 2 = ∑ j, w225675 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) ^ 2 := by
    rw [← w903466.w206583]
    rw [show F.w660904 = w381257 Finset.univ fun j => E.ℛ.w293067 F.y F.q₁ (F.w220291 j) from rfl]
    rw [w920300.v476373.w862793 hXs _ _ w328037 w328037 w726112 w726112]
    simp only [w903466.w206583]
  have h3 : ∑ j, w225675 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) ^ 2 ≤
      ∑ j, w530770 (E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) (E.ℛ.w293067 F.s F.q₁ (F.w220291 j)) +
        (F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹ := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => w570746 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w814361 : 0 < E.g.β := E.g.w751549
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have w806963 : 0 < E.Z ^ k := pow_pos w019127 k
  have w180398 : 0 < E.Z ^ κ := pow_pos w019127 κ
  have w036682 : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have he : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) = (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ := by
      rw [pow_add, pow_add, pow_one]
      field_simp
    rw [he]
    calc (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := by
          gcongr
          exact (div_le_one w180398).2 hM
      _ = (E.Z ^ k)⁻¹ := one_mul _
  rw [h1, h2, hA]
  have e1 := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos w814361 w019127))
  have e2 := mul_le_mul_of_nonneg_left w036682 w814361.le
  nlinarith [e1, e2]

end w920300.w541013.w415458.w587482

end
