module
public import P.M87576
public import P.M00549
public import P.M46143
public import P.M50052
public import P.M49876
public import P.M61650
public import P.M28371
public import P.M81243
public import P.M22994
public import P.M14136
public import P.M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w693048 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b (w089264 F (w876644 F j)) (E.w306712 (w252150 F (w876644 F j))) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.w890725 j) := by
  intro κ k
  obtain ⟨cF, hF⟩ := w920300.w541013.w264789.w221204 (L := L)
  obtain ⟨w333408, hW⟩ := w920300.w541013.w264789.w232090 (L := L)
  obtain ⟨cN, hN⟩ := w920300.w541013.w184827.w902757.w283708 (L := L)
  obtain ⟨w879939, w748464⟩ := w920300.w541013.w200861.w837589.w880173 (L := L) (k + κ + 7)
  refine ⟨max (max (max cF w333408) (max cN w879939)) 1, ?_⟩
  intro E hE F hM j
  obtain ⟨w817022, w066661, w844149, w596599, hfc⟩ := hF E (hE.mono (by omega)) F
  have w069565 := hW E (hE.mono (by omega)) F j
  have hε := w748464 E (hE.mono (by omega))
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have w678104 : w733139 E.w E.sc E.w229224 E.B F.m F.y := ⟨w817022.1, w817022.2.1, E.g, E.w654594, E.w989337, w817022.2.2.2.1⟩
  have w274629 : w733139 E.w E.sc E.w229224 E.B F.m F.w456816 := ⟨w844149.1, w844149.2.1, E.g, E.w654594, E.w989337, w844149.2.2.2.1⟩
  have w684822 : w733139 E.w E.sc E.w229224 E.B F.m F.s := ⟨w596599.1, w596599.2.1, E.g, E.w654594, E.w989337, w596599.2.2.2.1⟩
  have hUX : w369767 F.X := w812984 (E' := fun ω k => F.w220291 k ω) F.w405995
  have w339956 : w369767 (fun ω k => F.w220291 k ω) := w949131 (E := F.X) (E' := fun ω k => F.w220291 k ω) F.w405995
  have w836815 : ∀ i : Fin F.M, w369767 (F.w220291 i) := by
    intro i
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : Fin F.M => w778835 E.w.D F.q₁) i) :=
      fun y => ⟨fun _ => y, rfl⟩
    exact w369767.comp w339956 (w904530 _ hs)
  have w404303 : w369767 (v908891 F.X (F.w220291 j)) := by
    have hs : Function.Surjective ((AddMonoidHom.fst (w778835 E.w.D F.q) (Fin F.M → w778835 E.w.D F.q₁)).prod
        ((Pi.evalAddMonoidHom (fun _ : Fin F.M => w778835 E.w.D F.q₁) j).comp (AddMonoidHom.snd _ _))) :=
      fun y => ⟨(y.1, fun _ => y.2), rfl⟩
    exact w369767.comp F.w405995 (w904530 _ hs)
  have w978978 : w369767 (w876644 F j) := w812984 (E' := fun ω k => F.w220291 k ω) (w309317 F j)
  have w240862 := w920300.v476373.w688120 E.ℛ (a := F.y) (a' := F.y) hc1 w678104 w678104 (fun _ _ _ => le_rfl)
    w817022.2.2.2.2 w066661.2.2.2.2 w817022.2.2.2.2 w404303 w978978 1 (Or.inl rfl) w069565
  have w140055 := w920300.v476373.w688120 E.ℛ (a := F.w456816) (a' := F.s) hc1 w274629 w684822
    (w920300.w541013.w264789.w754420 F)
    w844149.2.2.2.2 w596599.2.2.2.2 w844149.2.2.2.2 w404303 w978978 1 (Or.inl rfl) w069565
  have w962793 := w920300.w541013.w264789.w365964 F w817022 w066661 F.X F.w405995 j
  have w826751 := w920300.w541013.w264789.w365964 F w817022 w066661 (w876644 F j) (w309317 F j) j
  have w190416 := w920300.w541013.w264789.w365964 F w844149 w596599 F.X F.w405995 j
  have w952381 := w920300.w541013.w264789.w365964 F w844149 w596599 (w876644 F j) (w309317 F j) j
  set ε := E.sc.e * E.sc.T ^ 2 with w262948
  have w492105 : dist (w089264 F (w876644 F j)) F.Y ≤ ε := by
    show dist (E.ℛ.w293067 F.y F.q (w876644 F j) ⊞₂ w381257 Finset.univ (fun k => E.ℛ.w293067 F.y F.q₁ (F.w220291 k)))
      (E.ℛ.w293067 F.y F.q F.X ⊞₂ w381257 Finset.univ (fun k => E.ℛ.w293067 F.y F.q₁ (F.w220291 k))) ≤ ε
    rw [w826751, w962793]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact w240862
  set u' := w252150 F (w876644 F j) with hu'
  set u := F.p ⊞₂ F.w292559 j with hu
  have w237790 : dist u' u ≤ ε := by
    show dist ((E.ℛ.w293067 F.w456816 F.q (w876644 F j) ⊞₂ w381257 Finset.univ (fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k))) ⊞₂
        E.ℛ.w293067 F.c F.q (w876644 F j))
      ((E.ℛ.w293067 F.w456816 F.q F.X ⊞₂ w381257 Finset.univ (fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k))) ⊞₂
        E.ℛ.w293067 F.c F.q (w876644 F j)) ≤ ε
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero, w952381, w190416]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact w140055
  have nb : ∀ x y : E.w.W.M.F, w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
    intro x y
    show dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
    calc dist (x ⊞₂ y) 0 = dist (x ⊞₂ y) (0 ⊞₂ 0) := by rw [w305512]
      _ ≤ dist x 0 + dist y 0 := w933315 _ _ _ _
  have w530810 : E.v364617 cN := hE.mono (by omega)
  have w584844 : ∀ (a : w354910 L), E.w323743 F.m a F.q₁ →
      w225675 (w381257 Finset.univ fun i => E.ℛ.w293067 a F.q₁ (F.w220291 i)) ≤ F.M * E.Z ^ 2 := by
    intro a ha
    refine (w920300.w541013.w139210.w870740 _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hN E w530810 F.m F.q₁ a (F.w220291 i) ha (w836815 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set N : ℝ := ((F.M : ℝ) + 2) * E.Z ^ 2 with w902749
  have hZ2 : 0 ≤ E.Z ^ 2 := sq_nonneg _
  have w370372 : w225675 F.Y ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E w530810 F.m F.q F.y F.X w817022 hUX
    have h2 : w225675 F.w660904 ≤ F.M * E.Z ^ 2 := w584844 F.y w066661
    show w225675 (E.ℛ.w293067 F.y F.q F.X) + w225675 F.w660904 ≤ N
    rw [w902749]
    nlinarith
  have w535036 : w225675 u' ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E w530810 F.m F.q F.w456816 (w876644 F j) w844149 w978978
    have h2 := w584844 F.s w596599
    have h3 := hN E w530810 F.m F.q F.c (w876644 F j) hfc w978978
    have h4 := nb (E.ℛ.w293067 F.w456816 F.q (w876644 F j)) (w244122 F)
    show w225675 (E.ℛ.w293067 F.w456816 F.q (w876644 F j) ⊞₂ w244122 F) + w225675 (E.ℛ.w293067 F.c F.q (w876644 F j)) ≤ N
    have h2' : w225675 (w244122 F) ≤ F.M * E.Z ^ 2 := h2
    rw [w902749]
    nlinarith
  have w143865 : E.S.v485645.w907786 (E.w306712 u') = 0 := w883580.Field.v690086.w528661.w247495 E.S.v485645 _
  have w160907 : E.S.v485645.w907786 (E.w306712 u) = 0 := w883580.Field.v690086.w528661.w247495 E.S.v485645 _
  have hL := E.S.v485645.w917559 (w089264 F (w876644 F j)) F.Y w143865
  have hR := E.S.v485645.w388680 F.Y w143865 w160907
  have w227239 : dist (E.w306712 u') v887503.o ≤ E.A * N := by
    refine le_trans (le_of_eq (E.S.v485645.w128974 _)) ?_
    refine (w560912.w257955 E.S.v485645.w136977 _).trans ?_
    rw [w889675]
    exact mul_le_mul_of_nonneg_left w535036 (NNReal.coe_nonneg _)
  have hdn : dist (E.w306712 u') (E.w306712 u) ≤ E.A * ε := by
    refine (w883580.Field.v690086.w528661.w995829 E.S.v485645 _ _).trans ?_
    rw [w903466.w889043]
    exact mul_le_mul_of_nonneg_left w237790 (NNReal.coe_nonneg _)
  have hε0 : 0 ≤ ε := le_trans dist_nonneg w492105
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w814361 : 0 < E.g.β := by
    obtain ⟨⟨_, hW'⟩, _⟩ := E.w654594
    obtain ⟨_, _, w874779, _, _⟩ := hW'
    have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
    linarith [(one_le_pow₀ w857782 : (1 : ℝ) ≤ E.sc.T ^ E.w229224), w874779]
  have hA : (E.A : ℝ) ≤ E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity)]
  have w671926 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have w595136 : 0 ≤ N := by positivity
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.w392930
  have w360284 : N ≤ 3 * E.Z ^ κ * E.Z ^ 2 := by
    rw [w902749]
    nlinarith
  have w019326 : (12 : ℝ) ≤ E.Z ^ 4 := by
    have : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 4]
  have hfin : 4 * E.A * N * ε ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * E.A * N * ε ≤ 4 * (E.g.β * E.Z) * (3 * E.Z ^ κ * E.Z ^ 2) * (E.Z ^ (k + κ + 7))⁻¹ := by
          gcongr
      _ = 12 * E.g.β * (E.Z ^ k * E.Z ^ 4)⁻¹ := by
          field_simp
          ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
          have h4 : 12 * (E.Z ^ 4)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact w019326
          rw [mul_inv]
          calc 12 * E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 4)⁻¹) = E.g.β * (E.Z ^ k)⁻¹ * (12 * (E.Z ^ 4)⁻¹) := by ring
            _ ≤ E.g.β * (E.Z ^ k)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left h4 (mul_nonneg w814361.le (by positivity))
            _ = E.g.β * (E.Z ^ k)⁻¹ := by ring
  have key : E.S.b (w089264 F (w876644 F j)) (E.w306712 u') - E.S.b F.Y (E.w306712 u) ≤ 4 * E.A * N * ε := by
    have e1 : E.S.b (w089264 F (w876644 F j)) (E.w306712 u') - E.S.b F.Y (E.w306712 u') ≤
        2 * dist (w089264 F (w876644 F j)) F.Y * dist (E.w306712 u') v887503.o := (abs_le.mp hL).2
    have e2 : E.S.b F.Y (E.w306712 u') - E.S.b F.Y (E.w306712 u) ≤
        2 * w225675 F.Y * dist (E.w306712 u') (E.w306712 u) := (abs_le.mp hR).2
    have t1 : 2 * dist (w089264 F (w876644 F j)) F.Y * dist (E.w306712 u') v887503.o ≤ 2 * ε * (E.A * N) := by
      gcongr
    have t2 : 2 * w225675 F.Y * dist (E.w306712 u') (E.w306712 u) ≤ 2 * N * (E.A * ε) := by
      gcongr
    nlinarith
  show E.S.b (w089264 F (w876644 F j)) (E.w306712 u') - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (E.w306712 u)
  linarith

end w920300.w541013.w415458

end
