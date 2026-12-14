module

public import P.M87576
public import P.M80163
public import P.M12704
public import P.M03623
public import P.M43692
public import P.M42036
public import P.M00967
public import P.M33987
public import P.M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w010934 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : w131897 → w778835 E.w.D F.q,
      w369767 (fun ω => (X₀ ω, fun k => F.w220291 k ω)) →
      E.S.b (w089264 F X₀) (E.w306712 (E.ℛ.w293067 F.v116123 F.q X₀ ⊞₂ w244122 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (w089264 F X₀) (E.w306712 (w252150 F X₀)) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := w907917.w086354 (L := L)
  obtain ⟨c₂, hc₂⟩ := w907917.w591687 (L := L) κ
  refine ⟨c₁ + c₂ + κ + k + 8, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hcR : c₁ + c₂ + κ + k + 8 ≤ E.w229224 := hE.1
  have hZc : E.Z ^ (c₁ + c₂ + κ + k + 8) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.w562341
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : w920300.w668408 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have w981415 : w225675 (w089264 F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := hc₂ E (hE.mono (by omega)) F hM X₀ hU
  have w640087 : w369767 X₀ := w063112.w812984 (E := X₀) (E' := fun ω k => F.w220291 k ω) hU
  have hXs : w369767 (fun ω k => F.w220291 k ω) := w063112.w949131 (E := X₀) (E' := fun ω k => F.w220291 k ω) hU
  have w418712 := (w250976 (E := X₀) (E' := fun ω k => F.w220291 k ω)).mp hU |>.2.2
  have w123109 : ∀ k', w369767 (F.w220291 k') := (w834876 (E := F.w220291)).mp hXs |>.1
  have w050328 : ∀ a : w354910 L, w354910.w662836 E.g F.m a → w920300.w733139 E.w E.sc E.w229224 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.w654594, E.w989337, h⟩
  have w814361 : 0 < E.g.β := E.g.w751549
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have w671926 : (0 : ℝ) < (E.A : ℝ≥0) := by rw [hA]; positivity
  have w042980 : F.v116123 = F.w456816 + F.c := w907917.w733527 F
  have w189243 : w354910.w662836 E.g F.m F.v116123 := by
    refine w777362.w528179.w958108 E (fun τ j k' => ?_) (fun τ j k' => ?_) (fun τ j k' hk' => ?_)
    · simp only [w541013.w409180]
      split_ifs
      · exact Real.toNNReal_le_one.mpr ((div_le_one w671926).mpr (F.w364546 k'))
      · exact zero_le
    · simp only [w541013.w409180]
      split_ifs with h1 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.w208730 (Nat.le_succ k')) w671926.le)
      · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
      · exact zero_le
      · exact le_refl _
    · simp only [w541013.w409180]
      have : ¬ k' < F.r := by have := F.r_le; omega
      simp [this]
  have w112154 := w050328 _ (w907917.w183203 F)
  have w236722 := w050328 _ (w907917.w355349 F)
  have hTs := w050328 _ (w907917.w993398 F)
  have w270907 : w920300.w733139 E.w E.sc E.w229224 E.B F.m (F.w456816 + F.c) := w042980 ▸ w050328 _ w189243
  have hd : dist (E.ℛ.w293067 F.v116123 F.q X₀) (E.ℛ.w293067 F.w456816 F.q X₀ ⊞₂ E.ℛ.w293067 F.c F.q X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [w042980]
    exact w920300.v476373.w830214 E.ℛ (by omega) w112154 w236722 w270907 F.adm w640087
  have : E.w.W.IsDense := E.w.toExt.w175832
  have hsN : w521195 (w244122 F) :=
    w920300.v476373.w398724 hXs _ (fun k' => E.ℛ.w252960 _ hTs hq₁ (w123109 k')) (fun k' => E.ℛ.fix _ hTs hq₁ (w123109 k'))
  have hsF : v050344 (fun ω k' => F.w220291 k' ω) (w244122 F) :=
    w920300.v476373.w185167 hXs _ (fun k' => E.ℛ.w252960 _ hTs hq₁ (w123109 k')) (fun k' => E.ℛ.fix _ hTs hq₁ (w123109 k'))
  have haF : v050344 X₀ (E.ℛ.w293067 F.w456816 F.q X₀) := E.ℛ.fix X₀ w112154 F.adm w640087
  have hcF : v050344 X₀ (E.ℛ.w293067 F.c F.q X₀) := E.ℛ.fix X₀ w236722 F.adm w640087
  have w795422 := (w408906 w418712.symm hsN hsF haF hcF).2
  have w167635 : w252150 F X₀ = w244122 F ⊞₂ (E.ℛ.w293067 F.w456816 F.q X₀ ⊞₂ E.ℛ.w293067 F.c F.q X₀) := by
    unfold w252150
    rw [w903466.w661912 (E.ℛ.w293067 F.w456816 F.q X₀) (w244122 F), w795422]
  have hP : dist (E.ℛ.w293067 F.v116123 F.q X₀ ⊞₂ w244122 F) (w252150 F X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [w167635, w903466.w661912 (E.ℛ.w293067 F.v116123 F.q X₀) (w244122 F)]
    calc _ ≤ dist (w244122 F) (w244122 F) + dist (E.ℛ.w293067 F.v116123 F.q X₀) (E.ℛ.w293067 F.w456816 F.q X₀ ⊞₂ E.ℛ.w293067 F.c F.q X₀) :=
          w903466.w933315 _ _ _ _
      _ ≤ _ := by rw [dist_self, zero_add]; exact hd
  have w749115 : w357961.v296260 (E.w.tov166225.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact E.w.tov166225.W.mass
  set u₁ := E.ℛ.w293067 F.v116123 F.q X₀ ⊞₂ w244122 F with hu₁
  set w188269 := w252150 F X₀ with hu₂
  have hv₁ : E.S.v485645.w907786 (E.S.v485645.v885041 (E.A • u₁)) = 0 := (E.S.v485645.w453492 _ 0).2.1
  have hv₂ : E.S.v485645.w907786 (E.S.v485645.v885041 (E.A • w188269)) = 0 := (E.S.v485645.w453492 _ 0).2.1
  have hn : dist (E.S.v485645.v885041 (E.A • u₁)) (E.S.v485645.v885041 (E.A • w188269)) ≤
      (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    calc dist (E.S.v485645.v885041 (E.A • u₁)) (E.S.v485645.v885041 (E.A • w188269)) ≤ dist (E.A • u₁).w219048 (E.A • w188269).w219048 :=
          (E.S.v485645.w453492 _ _).1
      _ ≤ dist (E.A • u₁) (E.A • w188269) := w357961.w560912.w473092 w749115 _ _
      _ = (E.A : ℝ) * dist u₁ w188269 := w903466.v039638 _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (NNReal.coe_nonneg _)
  have hb := w883580.w169977.w542989 E.S.v485645 (w089264 F X₀) hv₁ hv₂
  have w829029 : w225675 (w089264 F X₀).w219048 ≤ w225675 (w089264 F X₀) := w357961.w560912.w257955 w749115 (w089264 F X₀)
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega : c₁ + c₂ + κ + k + 8 ≠ 0)).trans hZc
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.w126749.le
  have w806963 : 0 < E.Z ^ k := by positivity
  have h2 : 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T ^ E.w229224 := by
    calc 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 := by
          gcongr; linarith
      _ = E.sc.T ^ (κ + k + 5) := by ring
      _ ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : E.sc.e * E.sc.T ^ E.w229224 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have w137697 : 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ w806963]
    have h1 : E.Z ^ (κ + 1 + k) ≤ E.sc.T ^ (κ + 1 + k) := pow_le_pow_left₀ (by linarith) hZT _
    calc 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) * E.Z ^ k
        = 2 * E.Z ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by ring
      _ ≤ 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by gcongr
      _ ≤ E.sc.T ^ E.w229224 * E.sc.e := mul_le_mul_of_nonneg_right h2 he0
      _ ≤ 1 := by linarith [h3]
  have hfin : w225675 (w089264 F X₀).w219048 * dist (E.S.v485645.v885041 (E.A • u₁)) (E.S.v485645.v885041 (E.A • w188269)) ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    calc w225675 (w089264 F X₀).w219048 * dist (E.S.v485645.v885041 (E.A • u₁)) (E.S.v485645.v885041 (E.A • w188269))
        ≤ (2 * E.Z ^ κ * E.sc.T) * ((E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul (w829029.trans w981415) hn dist_nonneg (by positivity)
      _ = E.g.β * (2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2))) := by rw [hA]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left w137697 w814361.le
  have hb' := (abs_le.mp hb).2
  show E.S.v485645.b (w089264 F X₀) (E.S.v485645.v885041 (E.A • u₁)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.v485645.b (w089264 F X₀) (E.S.v485645.v885041 (E.A • w188269))
  linarith

end w920300.w541013.w415458

end
