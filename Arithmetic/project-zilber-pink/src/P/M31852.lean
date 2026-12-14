module
public import P.M37104
public import P.M81199
public import P.M97111
public import P.M41392

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w428207

theorem w945659 (t : ℝ) (k : ℤ) : (t ^ 30) ^ k = t ^ (30 * k) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

theorem w029762 {t : ℝ} (ht : 0 < t) (a b : ℤ) : t ^ a * t ^ b = t ^ (a + b) :=
  (zpow_add₀ ht.ne' a b).symm

theorem w150855 {t : ℝ} (ht : 1 ≤ t) {a b : ℤ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  zpow_le_zpow_right₀ ht h

theorem v537254 {t : ℝ} (ht : 100 ≤ t) : 20 * t ^ (-600 : ℤ) + t ^ (-142 : ℤ) ≤ t ^ (-140 : ℤ) := by
  have w846707 : 0 < t := by linarith
  have h1 : t ^ (-600 : ℤ) ≤ t ^ (-142 : ℤ) := w150855 (by linarith) (by norm_num)
  have h2 : t ^ (2 : ℤ) * t ^ (-142 : ℤ) = t ^ (-140 : ℤ) := by rw [w029762 w846707]; norm_num
  have h3 : (21 : ℝ) ≤ t ^ (2 : ℤ) := by
    have : t ^ (2 : ℤ) = t ^ 2 := by exact_mod_cast zpow_natCast t 2
    rw [this]; nlinarith
  have h4 : 0 ≤ t ^ (-142 : ℤ) := by positivity
  nlinarith

theorem w877595 {t x : ℝ} (ht : 100 ≤ t) (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ t ^ 6) :
    (x + 1) * (t ^ 30) ^ (-8 : ℤ) ≤ t ^ (-200 : ℤ) := by
  have w846707 : 0 < t := by linarith
  rw [w945659]
  have w694113 : t ^ (3 : ℤ) = t ^ 3 := by exact_mod_cast zpow_natCast t 3
  have hx3 : x ≤ t ^ 3 := by
    have hp : 0 < x + t ^ 3 := by positivity
    nlinarith
  have h1 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have h3 : x + 1 ≤ 2 * t ^ (3 : ℤ) := by rw [w694113]; linarith
  have h4 : (2 : ℝ) ≤ t ^ (37 : ℤ) := by
    have : t ^ (37 : ℤ) = t ^ 37 := by exact_mod_cast zpow_natCast t 37
    rw [this]; nlinarith [le_self_pow₀ (show (1 : ℝ) ≤ t by linarith) (show (37 : ℕ) ≠ 0 by norm_num)]
  have ha : 0 ≤ t ^ ((30 : ℤ) * (-8 : ℤ)) := by positivity
  calc (x + 1) * t ^ ((30 : ℤ) * (-8 : ℤ)) ≤ (2 * t ^ (3 : ℤ)) * t ^ ((30 : ℤ) * (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_right h3 ha
    _ = 2 * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) := by ring
    _ ≤ t ^ (37 : ℤ) * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = t ^ (-200 : ℤ) := by rw [w029762 w846707, w029762 w846707]; norm_num

end w883580.Field.v690086.w993584.w428207

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w529625

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (S : w529625 w sc g c σ₀ w743383 w700772 N w340002 C p)

set_option maxHeartbeats 800000 in
theorem w126701 (ζ : w628217 (w035765 p.1.P) (w.A.res p.1.P).M) (w174256 HI : ℝ≥0) (w125775 w117776 : ℝ)
    (w513829 : S.w472106 ζ w174256 HI w125775 w117776) (w455685 : g.β ≤ w174256) (w642599 : (w174256 : ℝ) ≤ g.β * S.w465045 ^ 2)
    (w203023 : (w174256 : ℝ) = S.E.w696289.w056814) (w929220 : (w174256 : ℝ) ≤ S.E.lo) (w316253 : 1 ≤ HI) (w151834 : S.E.hi ≤ HI)
    (w004708 : (HI : ℝ) ≤ g.β * sc.T ^ 2) (w585883 : (HI : ℝ) ≤ g.β * S.w465045 ^ 3) (w636060 : (HI : ℝ) ≤ Fintype.card C * w174256 / 2) :
    w530770 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ w530770 ζ S.E.v932159 + S.w465045 ^ (-31 : ℤ) := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨S.D.c₀⟩
  obtain ⟨w632629, w108903, hJ1, hJ2, w846345, w984489⟩ := w513829
  have w879478 : (100 : ℝ) ≤ S.w465045 := S.w509209
  have w404670 : 0 < S.w465045 := by linarith
  have w814361 : 0 < g.β := g.w751549
  have w444516 : (1 : ℝ) ≤ sc.T := by rw [S.T_eq]; exact one_le_pow₀ (by linarith)
  have w195375 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := S.E.w654594
    exact (one_le_pow₀ w444516).trans h3
  have w801633 : (0 : ℝ) ≤ w174256 := w174256.2
  have w775400 : (0 : ℝ) ≤ HI := HI.2
  have w106041 : 0 < w174256 := by
    have : (0 : ℝ) < w174256 := lt_of_lt_of_le w814361 w455685
    exact_mod_cast this
  have w350280 : 0 < HI := lt_of_lt_of_le one_pos w316253
  have w899938 : ((S.δ : ℝ≥0) : ℝ) = S.w465045 ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hδ1 : S.δ ≤ 1 := by
    have : S.w465045 ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    exact Real.toNNReal_le_one.2 this
  have w297183 : 0 ≤ S.w195518 := by unfold w195518; positivity
  have ho₁ : (0 : ℝ) ≤ S.w465045 ^ (-200 : ℤ) := by positivity
  have w897846 : S.E.o = 20 * g.β * S.w465045 ^ (-600 : ℤ) := by
    unfold w196957.o; rw [S.T_eq, w428207.w945659]; norm_num
  have w359813 := w428207.v537254 w879478
  have w184511 : S.w465045 ^ (-143 : ℤ) ≤ S.w465045 ^ (-142 : ℤ) := w428207.w150855 (by linarith) (by norm_num)
  have w947493 : S.w465045 ^ (-198 : ℤ) ≤ S.w465045 ^ (-142 : ℤ) := w428207.w150855 (by linarith) (by norm_num)
  have e2 : S.w465045 ^ 2 * S.w465045 ^ (-145 : ℤ) = S.w465045 ^ (-143 : ℤ) := by
    rw [← zpow_natCast, w428207.w029762 w404670]; norm_num
  have w694113 : S.w465045 ^ 3 * S.w465045 ^ (-145 : ℤ) = S.w465045 ^ (-142 : ℤ) := by
    rw [← zpow_natCast, w428207.w029762 w404670]; norm_num
  have w376330 : S.w465045 ^ 2 * S.w465045 ^ (-200 : ℤ) = S.w465045 ^ (-198 : ℤ) := by
    rw [← zpow_natCast, w428207.w029762 w404670]; norm_num
  have w488871 : S.w195518 = g.β * S.w465045 ^ (-140 : ℤ) := rfl
  have hinj : Function.Injective S.E.v749107 := fun a b h => S.E.inj (OnePoint.coe_injective h)
  obtain ⟨w586492, hleft⟩ : ∃ w586492 : OnePoint (w637941 p.1.P) → C, ∀ v, w586492 (S.E.v749107 v) = v :=
    ⟨Function.invFun S.E.v749107, Function.leftInverse_invFun hinj⟩
  set V : Finset (OnePoint (w637941 p.1.P)) := Finset.univ.image S.E.v749107 with w885043
  have w628649 : (OnePoint.infty : OnePoint (w637941 p.1.P)) ∉ V := by
    simp [w885043, w196957.v749107]
  have hcard : V.card = Fintype.card C := by
    rw [w885043, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have w967358 : (HI : ℝ) ≤ V.card * w174256 / 2 := by rw [hcard]; exact w636060
  have hoff : ∀ v v', S.E.w696289.τ • S.D.ul v ≠ (S.E.cur.cN v' : 𝓞 L) := by
    intro v v'; have := S.E.off v v'; rwa [S.w691220] at this
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := by
    intro v
    have hH := S.E.w671160 v
    rw [S.w691220] at hH
    have w152520 : 0 ≤ NumberField.house (S.D.ul v : L) := NumberField.house_nonneg _
    have w681954 : (100 : ℝ) ≤ sc.T := by
      rw [S.T_eq]; exact w879478.trans (le_self_pow₀ (by linarith) (by norm_num))
    have w619322 : 1 ≤ sc.T ^ 62 := one_le_pow₀ w444516
    have h1 : 1 + NumberField.house (S.D.ul v : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 63 = sc.T * sc.T ^ 62 := by ring
      rw [this]; nlinarith
    have h2 : Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ 63 * Real.log sc.T := by
      have e : Real.log (sc.T ^ 63) = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by linarith) h1
    have h3 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos (show 0 < sc.T by linarith); linarith
    nlinarith
  have w356218 : 20 * (g.β * S.w465045 ^ (-600 : ℤ)) + g.β * S.w465045 ^ (-142 : ℤ) ≤ g.β * S.w465045 ^ (-140 : ℤ) := by
    have := mul_le_mul_of_nonneg_left w359813 w814361.le
    linarith
  have w354727 : g.β * S.w465045 ^ (-143 : ℤ) ≤ g.β * S.w465045 ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left w184511 w814361.le
  have w481895 : g.β * S.w465045 ^ (-198 : ℤ) ≤ g.β * S.w465045 ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left w947493 w814361.le
  have w678956 : 0 ≤ g.β * S.w465045 ^ (-600 : ℤ) := by positivity
  have w509713 : 0 ≤ g.β * S.w465045 ^ (-142 : ℤ) := by positivity
  have hx0 : 0 ≤ w225675 (w.w420401 p (S.us S.D.c₀)) := dist_nonneg
  have hs := w428207.w877595 w879478 hx0 S.w558046
  have w428883 : w225675 S.E.v932159 ^ 2 ≤ S.w535036 + S.w465045 ^ (-200 : ℤ) := by
    obtain ⟨V₀, w846249, hpr, w592256⟩ := S.w713545 S.D.c₀
    have h := S.E.w075954 (S.D.ul S.D.c₀) (hoff S.D.c₀) (hh S.D.c₀) V₀ w846249 hpr _ w592256
    rw [S.T_eq] at h
    unfold w529625.w535036 w529625.u
    linarith
  have w904298 : 0 ≤ S.E.w117776 := by
    unfold w196957.w117776 w604244
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hFs : ∀ z ∈ V, S.E.w664428 S.E.Y ⊞₂ (fun z => S.E.w664428 fun o => (S.E.w248530 (w586492 z) o, S.E.w696289.T₀ o)) z =
      w.w420401 p (S.B.top w.W) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact w851247.w629953 S v
  have hΦ : ∀ z ∈ V, w225675 ((fun z => S.Φ (w586492 z)) z) ^ 2 = S.w524383 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, w529625.Φ, w529625.w524383, S.w632920 v]
  have hu : ∀ z ∈ V, w225675 ((fun z => S.u (w586492 z)) z) ^ 2 = S.w535036 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, w529625.u, w529625.w535036, S.w977304 v]
  have he : ∀ z ∈ V, w530770 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ w530770 ((fun z => S.Φ (w586492 z)) z) ((fun z => S.u (w586492 z)) z) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, w529625.Φ, w529625.u]
    exact le_of_eq (S.w360990 v).symm
  have w265527 : -S.w195518 ≤ w628217.v748064 OnePoint.infty (HI • S.E.w664428 S.E.Y) S.E.v932159 - S.E.v932159.v201174 := by
    have h := S.E.w946472 HI w316253 w151834 w004708
    have : (0 : ℝ) ≤ HI * S.E.w117776 := mul_nonneg w775400 w904298
    rw [w488871]
    linarith
  have w978833 : ∀ z ∈ V, (w174256 : ℝ) * w125775 - S.w195518 ≤
      w628217.v748064 z (w174256 • (fun z => S.E.w664428 fun o => (S.E.w248530 (w586492 z) o, S.E.w696289.T₀ o)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact hJ2 v
  have w999319 : ∀ z ∈ V, (w174256 : ℝ) * S.w535036 - S.w195518 ≤
      w628217.v748064 z (w174256 • (fun z => S.E.w664428 fun o => (S.E.w248530 (w586492 z) o, S.E.w696289.T₀ o)) z) S.E.v932159 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    have h := S.E.w255323 v w174256 w929220
    have h1 : (w174256 : ℝ) * S.w535036 ≤ w174256 * (S.E.w125775 + S.w257478) := mul_le_mul_of_nonneg_left S.w120621 w801633
    have h2 : (w174256 : ℝ) * S.w257478 ≤ g.β * S.w465045 ^ 2 * S.w465045 ^ (-145 : ℤ) :=
      mul_le_mul w642599 S.w884194 S.w677612 (by positivity)
    rw [mul_assoc, e2] at h2
    rw [w488871]
    linarith
  have w852373 : ∀ z ∈ V, ((S.δ * w174256 : ℝ≥0) : ℝ) * S.w524383 - S.w195518 ≤
      w628217.v748064 z ((S.δ * w174256) • (fun z => S.Φ (w586492 z)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact w846345 v
  have w194434 : ∀ z ∈ V, (w174256 : ℝ) * S.w535036 - S.w195518 ≤ w628217.v748064 z (w174256 • (fun z => S.u (w586492 z)) z) S.E.v932159 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    obtain ⟨V₁, hV₁, w668570, w882212⟩ := S.w713545 v
    have h := S.E.w573146 (S.D.ul v) (hoff v) (hh v) v (by rw [S.w691220]) V₁ hV₁ w668570 (S.us v) w882212 w174256 w203023.le
    rw [S.w977304 v, S.T_eq] at h
    have h3 : (w174256 : ℝ) * ((w225675 (w.w420401 p (S.us S.D.c₀)) + 1) * (S.w465045 ^ 30) ^ (-8 : ℤ)) ≤
        g.β * S.w465045 ^ 2 * S.w465045 ^ (-200 : ℤ) := mul_le_mul w642599 hs (by positivity) (by positivity)
    rw [mul_assoc, w376330] at h3
    unfold w529625.w535036 w529625.u
    rw [w488871]
    linarith
  have w773094 : -(HI : ℝ) * S.w535036 - S.w195518 ≤ HI * w530770 S.E.v932159 (w628217.w220534 (w035765 p.1.P) (w.w420401 p (S.B.v480196 w.W))) := by
    have hB' : S.B.Is fun o => (S.E.w696289.X o, S.E.w696289.T₀ o, S.E.Y o) := by
      rw [S.X_eq, S.w826658, S.w800080]; exact S.hB
    have h := S.E.w578267 S.B hB'
    have h1 := mul_le_mul_of_nonneg_left h w775400
    have hm := mul_le_mul_of_nonneg_left S.w421748 w775400
    have w296309 : 0 ≤ S.E.o := by rw [w897846]; positivity
    have hr : (HI : ℝ) / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ w004708 (by positivity)
    have h2 : (HI : ℝ) * (S.E.o / (g.β * sc.T ^ 2)) ≤ S.E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right w296309 hr
    have h3 : (HI : ℝ) * S.w257478 ≤ g.β * S.w465045 ^ 3 * S.w465045 ^ (-145 : ℤ) :=
      mul_le_mul w585883 S.w884194 S.w677612 (by positivity)
    rw [mul_assoc, w694113] at h3
    unfold w529625.w535036 w529625.u
    rw [w488871]
    linarith
  have key := w883580.Field.w993584.w481245 (K := w637941 p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V w628649 hq w174256 HI S.δ
    w106041 w350280 w967358 hδ hδ1 w297183 ho₁ (T := w.w420401 p (S.B.top w.W)) (T' := w.w420401 p (S.B.v480196 w.W))
    (w781969 := S.E.w664428 S.E.Y) S.w068201 (fun z => S.E.w664428 fun o => (S.E.w248530 (w586492 z) o, S.E.w696289.T₀ o))
    (fun z => S.Φ (w586492 z)) (fun z => S.u (w586492 z)) hFs w125775 w117776 S.w524383 S.w535036 (w530770 (S.Φ S.D.c₀) (S.u S.D.c₀)) hΦ hu he
    (ξ := ζ) (η := S.E.v932159) w632629 S.E.w361703 w108903 w428883 hJ1 w265527 w978833 w999319 w852373 w194434 w984489 w773094
  rw [w899938, w488871] at key
  have hnum := w891026 (nN := S.w524383) (w535036 := S.w535036) w879478 w195375 w455685 (sq_nonneg _) S.w024251 (sq_nonneg _) S.w558046
  refine key.trans ?_
  show w530770 ζ S.E.v932159 + S.w465045 ^ (-40 : ℤ) * (S.w524383 + S.w535036) / 2 + 12 * (g.β * S.w465045 ^ (-140 : ℤ)) / ((S.w465045 ^ (-40 : ℤ)) ^ 2 * w174256) +
    2 * S.w465045 ^ (-200 : ℤ) / S.w465045 ^ (-40 : ℤ) ≤ w530770 ζ S.E.v932159 + S.w465045 ^ (-31 : ℤ)
  linarith

end w529625

end w883580.Field.v690086.w993584
