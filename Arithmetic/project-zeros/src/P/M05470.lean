module
public import P.M49040
public import P.M92779
public import P.M82098
public import P.M79310
public import P.M87147
public import P.M26011
public import P.M71638
public import P.M58795
public import P.M40657
public import P.M81450
public import P.M50749

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
theorem w627671 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] (N : ℕ) [NeZero N]
    (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : v916385 w.toExt)
    (p : v921748 L) (S : w379801 w.tov166225 cp p) (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S),
    w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 (Q.us Q.D.c₀)) ≤ w530770 Q.w079477 Q.w186325 + K * Q.w048350 ^ K * (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro w sc g c σ₀ w674330 w399631 w743383 w700772 w514551 w532452 w760360 w852352 N w771264 w340002 w743392 C w314678 w891766 cp p S Q
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨Q.D.c₀⟩
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  have w814361 : 0 < g.β := g.w751549
  have w195375 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := Q.D.w654594
    exact (one_le_pow₀ w857782).trans h3
  have w081952 : 1 ≤ Q.w048350 := Q.w589432
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 w404670
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ w857782
  have w254762 : x * sc.T = 1 := by rw [hx]; exact inv_mul_cancel₀ w404670.ne'
  have w042980 : ∀ k : ℕ, sc.T ^ (-(k : ℤ)) = x ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, hx, inv_pow]
  have hZT : Q.w048350 ≤ sc.T ^ 2 := by
    have h1 := Q.w858998
    have h2 : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [Real.rpow_two] at h2
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ((p.1.P : ℕ) : ℝ) ^ Q.b' := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ hP1
  have w888057 : 1 ≤ A' := by rw [hA']; exact one_le_pow₀ hP1
  have w142865 : A ≤ Q.w048350 ^ 3 := by rw [hA]; exact Q.pow_le.1
  have w017532 : A' ≤ Q.w048350 ^ 3 := by rw [hA']; exact Q.pow_le.2
  have w970366 : ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) = A := by rw [hA]; push_cast; ring
  have w179122 : ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) = A' := by rw [hA']; push_cast; ring
  have hnpos : 0 < (p.1.P : ℕ) ^ Q.b := pow_pos p.1.P.2.pos _
  have w305445 : 0 < (p.1.P : ℕ) ^ Q.b' := pow_pos p.1.P.2.pos _
  have hcoe : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, w970366]
  have w388024 : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A' := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, w179122]
  have w898410 : ∀ s z, w628217.v748064 s (((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) • z) Q.w079477 =
      ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) * w628217.v748064 ((w035765 p.1.P).up Q.b s) z Q.D.v932159 := fun s z => by
    rw [(Q.w932965 s z).1]; push_cast; ring
  have w878459 : ∀ s z, w628217.v748064 s (((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) • z) Q.w186325 =
      ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) * w628217.v748064 ((w035765 p.1.P).up Q.b' s) z Q.E.v932159 := fun s z => by
    rw [(Q.w932965 s z).2]; push_cast; ring
  have w797468 := Q.D.w406919
  have w348618 := Q.D.lo_le
  have w096345 := Q.D.w518708
  have w836071 := Q.E.w406919
  have w525367 := Q.E.lo_le
  have w710680 := Q.E.w518708
  obtain ⟨w268687, w697895⟩ : ∃ r : ℝ, r = max (A * Q.D.hi) (A' * Q.E.hi) := ⟨_, rfl⟩
  obtain ⟨w340942, w369704⟩ : ∃ r : ℝ, r = min (A * Q.D.lo) (A' * Q.E.lo) := ⟨_, rfl⟩
  obtain ⟨w429232, w552076⟩ : ∃ r : ℝ, r = g.β * min A A' := ⟨_, rfl⟩
  have w895078 : 1 ≤ min A A' := le_min hA1 w888057
  have w054024 : min A A' ≤ A := min_le_left _ _
  have w760177 : min A A' ≤ A' := min_le_right _ _
  have w197356 : A * Q.D.hi ≤ w268687 := w697895 ▸ le_max_left _ _
  have w151834 : A' * Q.E.hi ≤ w268687 := w697895 ▸ le_max_right _ _
  have w341223 : w340942 ≤ A * Q.D.lo := w369704 ▸ min_le_left _ _
  have w203023 : w340942 ≤ A' * Q.E.lo := w369704 ▸ min_le_right _ _
  have w078355 : g.β * A ≤ A * Q.D.lo := by
    rw [mul_comm A]; exact mul_le_mul_of_nonneg_right w797468 (by linarith)
  have w040263 : g.β * A' ≤ A' * Q.E.lo := by
    rw [mul_comm A']; exact mul_le_mul_of_nonneg_right w836071 (by linarith)
  have w455685 : g.β ≤ w340942 := by
    rw [w369704]
    exact le_min ((le_mul_of_one_le_right w814361.le hA1).trans w078355)
      ((le_mul_of_one_le_right w814361.le w888057).trans w040263)
  have w318080 : g.β ≤ w429232 := by rw [w552076]; exact le_mul_of_one_le_right w814361.le w895078
  have w285593 : w429232 ≤ w340942 := by
    rw [w552076, w369704]
    exact le_min ((mul_le_mul_of_nonneg_left w054024 w814361.le).trans w078355)
      ((mul_le_mul_of_nonneg_left w760177 w814361.le).trans w040263)
  have w314618 : w429232 ≤ g.β * A := by rw [w552076]; exact mul_le_mul_of_nonneg_left w054024 w814361.le
  have w198732 : w429232 ≤ g.β * A' := by rw [w552076]; exact mul_le_mul_of_nonneg_left w760177 w814361.le
  have w993429 : w268687 ≤ g.β * Q.w048350 := by
    rw [w697895, hA, hA']
    exact max_le Q.w825179.1 Q.w825179.2
  have w585883 : w268687 ≤ g.β * sc.T ^ 2 := w993429.trans (mul_le_mul_of_nonneg_left hZT w814361.le)
  have w193087 : w268687 ≤ Fintype.card C / 2 * w340942 := by
    rw [w697895, w369704, hA, hA']
    exact Q.wide
  have w801633 : 0 < w340942 := by linarith
  have w775400 : 0 < w268687 := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) w197356
  have w926587 : 0 < w429232 := by linarith
  obtain ⟨HI, w309376⟩ : ∃ t : ℝ≥0, (t : ℝ) = w268687 := ⟨w268687.toNNReal, Real.coe_toNNReal _ w775400.le⟩
  obtain ⟨w174256, w047199⟩ : ∃ t : ℝ≥0, (t : ℝ) = w340942 := ⟨w340942.toNNReal, Real.coe_toNNReal _ w801633.le⟩
  obtain ⟨a₀, w234631⟩ : ∃ t : ℝ≥0, (t : ℝ) = w429232 := ⟨w429232.toNNReal, Real.coe_toNNReal _ w926587.le⟩
  obtain ⟨δ, w943137⟩ : ∃ t : ℝ≥0, (t : ℝ) = x ^ 2 := ⟨(x ^ 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨w314287, w595136⟩ : ∃ r : ℝ, r = w225675 (S.v040221 (Q.xs Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨w647341, w416294⟩ : ∃ r : ℝ, r = w225675 (S.v040221 (Q.us Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  have w701523 : w314287 ≤ Q.w048350 := w595136 ▸ Q.w847700.1
  have w597570 : w647341 ≤ Q.w048350 := w416294 ▸ Q.w847700.2.1
  have w978878 : 0 ≤ w225675 (S.v040221 (Q.xs Q.D.c₀)) := dist_nonneg
  have w948946 : 0 ≤ w225675 (S.v040221 (Q.us Q.D.c₀)) := dist_nonneg
  have hnx : w225675 (S.v040221 (Q.xs Q.D.c₀)) ≤ Q.w048350 := w929060.w246497 w978878 Q.w847700.1 w081952
  have w247376 : w225675 (S.v040221 (Q.us Q.D.c₀)) ≤ Q.w048350 := w929060.w246497 w948946 Q.w847700.2.1 w081952
  obtain ⟨o, ho⟩ : ∃ r : ℝ, r = w429232 * (Q.w048350 + 1) * x ^ 8 + 20 * Q.w048350 ^ 3 * g.β * x ^ 20 := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ r : ℝ, r = (Q.w048350 + 1) * x ^ 8 := ⟨_, rfl⟩
  have w767005 : Q.D.o = 20 * g.β * x ^ 20 := by
    unfold w196957.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, w042980]
  have w897846 : Q.E.o = 20 * g.β * x ^ 20 := by
    unfold w196957.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, w042980]
  have w795835 : sc.T ^ (-8 : ℤ) = x ^ 8 := by rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, w042980]
  have w934531 : 1 ≤ Q.w048350 ^ 3 := one_le_pow₀ w081952
  have w214327 : 0 ≤ x ^ 20 := by positivity
  have w418287 : 0 ≤ x ^ 8 := by positivity
  have w809025 : 0 ≤ Q.D.o := by rw [w767005]; positivity
  have w296309 : 0 ≤ Q.E.o := by rw [w897846]; positivity
  have w122650 : A * Q.D.o ≤ o := by
    rw [w767005, ho]
    have h1 : A * (20 * g.β * x ^ 20) ≤ Q.w048350 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right w142865 (by positivity)
    have h2 : 0 ≤ w429232 * (Q.w048350 + 1) * x ^ 8 := by positivity
    linarith
  have w854914 : A' * Q.E.o ≤ o := by
    rw [w897846, ho]
    have h1 : A' * (20 * g.β * x ^ 20) ≤ Q.w048350 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right w017532 (by positivity)
    have h2 : 0 ≤ w429232 * (Q.w048350 + 1) * x ^ 8 := by positivity
    linarith
  have w929984 : Q.D.o ≤ o := le_trans (le_mul_of_one_le_left w809025 hA1) w122650
  have w521152 : Q.E.o ≤ o := le_trans (le_mul_of_one_le_left w296309 w888057) w854914
  have w116903 : 0 ≤ o := le_trans w809025 w929984
  have w787560 : 0 ≤ o₁ := by rw [ho₁]; positivity
  have hh : ∀ v, Real.log (1 + NumberField.house (Q.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    w929060.w408000 w879478 (NumberField.house_nonneg _) (Q.D.w671160 v)
  have w114994 : ∀ v v', Q.E.w696289.τ • Q.D.ul v ≠ (Q.E.cur.cN v' : 𝓞 L) := by
    intro v v'
    have := Q.E.off v v'
    rwa [Q.w691220] at this
  have w221785 : ∀ v, Q.E.w248530 v = Q.D.w248530 v := fun v => by
    unfold w196957.w248530
    rw [Q.X_eq, Q.w691220, Q.w800080]
  have w831200 : ∀ v, Q.E.w664428 (fun o => (Q.E.w248530 v o, Q.E.w696289.T₀ o)) =
      Q.D.w664428 (fun o => (Q.D.w248530 v o, Q.D.w696289.T₀ o)) := fun v => by
    show S.w664428 _ = S.w664428 _
    rw [w221785, Q.w826658]
  have w727232 : Q.E.w664428 Q.E.Y = Q.D.w664428 Q.D.Y := by
    show S.w664428 _ = S.w664428 _
    rw [Q.w800080]
  obtain ⟨B, hB, w339905, w046396⟩ := w288303.w124728 Q.D
  have hB' : B.Is fun o => (Q.E.w696289.X o, Q.E.w696289.T₀ o, Q.E.Y o) := by
    rw [Q.X_eq, Q.w826658, Q.w800080]; exact hB
  choose w743629 w401429 using Q.w937824
  have hinj : Function.Injective fun v => ((w743629 v : w637941 p.1.P) : OnePoint (w637941 p.1.P)) := by
    intro a a' h
    have h1 : Q.D.v749107 a = Q.D.v749107 a' := by rw [← (w401429 a).1, ← (w401429 a').1]; exact congrArg _ h
    exact Q.D.inj (OnePoint.coe_injective h1)
  obtain ⟨w586492, hleft⟩ : ∃ w586492 : OnePoint (w637941 p.1.P) → C,
      ∀ v, w586492 ((w743629 v : w637941 p.1.P) : OnePoint (w637941 p.1.P)) = v :=
    ⟨Function.invFun _, Function.leftInverse_invFun hinj⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (OnePoint (w637941 p.1.P)),
      V = Finset.univ.image fun v => ((w743629 v : w637941 p.1.P) : OnePoint (w637941 p.1.P)) := ⟨_, rfl⟩
  have w628649 : (OnePoint.infty : OnePoint (w637941 p.1.P)) ∉ V := by
    rw [hV]; simp
  have hcard : V.card = Fintype.card C := by
    rw [hV, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have w636060 : (HI : ℝ) ≤ V.card * w174256 / 2 := by
    rw [w309376, w047199, hcard]; linarith
  obtain ⟨Fs, w550253⟩ : ∃ Fs : OnePoint (w637941 p.1.P) → S.R.F,
      Fs = fun z => Q.D.w664428 (fun o => (Q.D.w248530 (w586492 z) o, Q.D.w696289.T₀ o)) := ⟨_, rfl⟩
  obtain ⟨Φ, w868421⟩ : ∃ Φ : OnePoint (w637941 p.1.P) → S.R.F, Φ = fun z => S.v040221 (Q.xs (w586492 z)) := ⟨_, rfl⟩
  obtain ⟨w916375, w859779⟩ : ∃ w916375 : OnePoint (w637941 p.1.P) → S.R.F, w916375 = fun z => S.v040221 (Q.us (w586492 z)) := ⟨_, rfl⟩
  have hFs : ∀ z ∈ V, Q.D.w664428 Q.D.Y ⊞₂ Fs z = S.v040221 (B.top w.W) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [w550253, hleft]
    exact w046396 v
  have hΦ : ∀ z ∈ V, w225675 (Φ z) ^ 2 = w314287 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [w868421, hleft, w595136, Q.w632920 v]
  have hu : ∀ z ∈ V, w225675 (w916375 z) ^ 2 = w647341 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [w859779, hleft, w416294, Q.w977304 v]
  have he : ∀ z ∈ V, w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 (Q.us Q.D.c₀)) ≤ w530770 (Φ z) (w916375 z) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [w868421, w859779, hleft]
    exact le_of_eq (Q.w360990 v).symm
  have w270489 : w225675 Q.w079477 ^ 2 ≤ w314287 + o₁ := by
    obtain ⟨V₀, w846249, hpr, w592256⟩ := Q.w265822 Q.D.c₀
    have h := Q.D.w075954 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) (hh Q.D.c₀) V₀ w846249 hpr _ w592256
    rw [(Q.w793004 (S.v040221 (Q.xs Q.D.c₀))).1, w595136, ho₁]
    rw [w795835] at h
    have h2 : (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.w048350 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) w418287
    linarith
  have w428883 : w225675 Q.w186325 ^ 2 ≤ w647341 + o₁ := by
    obtain ⟨V₀, w846249, hpr, w592256⟩ := Q.w713545 Q.D.c₀
    have h := Q.E.w075954 (Q.D.ul Q.D.c₀) (w114994 Q.D.c₀) (hh Q.D.c₀) V₀ w846249 hpr _ w592256
    rw [(Q.w793004 (S.v040221 (Q.us Q.D.c₀))).2.1, w416294, ho₁]
    rw [w795835] at h
    have h2 : (w225675 (S.v040221 (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.w048350 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) w418287
    linarith
  have w577667 : (HI : ℝ) * Q.D.w117776 - o ≤ w628217.v748064 OnePoint.infty (HI • Q.D.w664428 Q.D.Y) Q.w079477 - Q.w079477.v201174 := by
    have ht := hcoe HI
    rw [w309376] at ht
    have w803791 : 1 ≤ Q.D.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) w803791).trans w197356
    have h2 : Q.D.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact w585883.trans (le_mul_of_one_le_right (by positivity) hA1)
    have hc := Q.D.w946472 _ h1 h2 h3
    have hl := w929060.w863825 _ hnpos _ w898410 (s := OnePoint.infty) (w883580.Field.w993584.w671948 (p.1.P : ℕ) Q.b)
      (Q.D.w664428 Q.D.Y) HI Q.D.w117776 (Q.D.o - Q.D.v932159.v201174) (by linarith)
    rw [w970366] at hl
    have w375690 : Q.w079477.v201174 = A * Q.D.v932159.v201174 := by rw [hA]; exact Q.w032411.1
    rw [w375690]
    linarith
  have w265527 : (HI : ℝ) * Q.E.w117776 - o ≤ w628217.v748064 OnePoint.infty (HI • Q.D.w664428 Q.D.Y) Q.w186325 - Q.w186325.v201174 := by
    have ht := w388024 HI
    rw [w309376] at ht
    have w658685 : 1 ≤ Q.E.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) w658685).trans w151834
    have h2 : Q.E.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact w585883.trans (le_mul_of_one_le_right (by positivity) w888057)
    have hc := Q.E.w946472 _ h1 h2 h3
    rw [w727232] at hc
    have hl := w929060.w863825 _ w305445 _ w878459 (s := OnePoint.infty) (w883580.Field.w993584.w671948 (p.1.P : ℕ) Q.b')
      (Q.D.w664428 Q.D.Y) HI Q.E.w117776 (Q.E.o - Q.E.v932159.v201174) (by linarith)
    rw [w179122] at hl
    have w375690 : Q.w186325.v201174 = A' * Q.E.v932159.v201174 := by rw [hA']; exact Q.w032411.2
    rw [w375690]
    linarith
  have w978833 : ∀ z ∈ V, (w174256 : ℝ) * Q.D.w125775 - o ≤ w628217.v748064 z (w174256 • Fs z) Q.w079477 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [w550253, hleft]
    have ht := hcoe w174256
    rw [w047199] at ht
    have h1 : ((w174256 / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.D.w255323 v _ h1
    have hl := w929060.w863825 _ hnpos _ w898410 (w401429 v).1 _ w174256 Q.D.w125775 Q.D.o hc
    rw [w970366] at hl
    linarith
  have w999319 : ∀ z ∈ V, (w174256 : ℝ) * Q.E.w125775 - o ≤ w628217.v748064 z (w174256 • Fs z) Q.w186325 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [w550253, hleft]
    have ht := w388024 w174256
    rw [w047199] at ht
    have h1 : ((w174256 / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.w255323 v _ h1
    rw [w831200 v] at hc
    have hl := w929060.w863825 _ w305445 _ w878459 (w401429 v).2 _ w174256 Q.E.w125775 Q.E.o hc
    rw [w179122] at hl
    linarith
  have w852373 : ∀ z ∈ V, ((δ * a₀ : ℝ≥0) : ℝ) * w314287 - o ≤ w628217.v748064 z ((δ * a₀) • Φ z) Q.w079477 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [w868421, hleft]
    obtain ⟨V₀, w846249, hpr, w592256⟩ := Q.w265822 v
    have ht := hcoe (δ * a₀)
    have w630299 : ((δ * a₀ : ℝ≥0) : ℝ) = x ^ 2 * w429232 := by rw [NNReal.coe_mul, w943137, w234631]
    rw [w630299] at ht
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have h1 : ((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.w696289.w056814 := by
      rw [ht, Q.w309587, div_le_iff₀ (by linarith)]
      exact (mul_le_of_le_one_left w926587.le hx2).trans w314618
    have hc := Q.D.w573146 (Q.D.ul v) (Q.D.off v) (hh v) v rfl V₀ w846249 hpr (Q.xs v) w592256 _ h1
    rw [Q.w632920 v, w795835, ← w595136] at hc
    have hl := w929060.w863825 _ hnpos _ w898410 (w401429 v).1 _ (δ * a₀) w314287
      (((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [w970366, ht, w630299] at hl
    rw [w630299]
    have hE : A * (x ^ 2 * w429232 / A * (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * x ^ 8) =
        x ^ 2 * w429232 * (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : x ^ 2 * w429232 * (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ w429232 * (Q.w048350 + 1) * x ^ 8 := by
      have h5 : x ^ 2 * (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) ≤ Q.w048350 + 1 :=
        (mul_le_of_le_one_left (by linarith) hx2).trans (by linarith)
      have w911673 := mul_le_mul_of_nonneg_left h5 (mul_nonneg w926587.le w418287)
      linarith
    have ho' : w429232 * (Q.w048350 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.w048350 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have w194434 : ∀ z ∈ V, (a₀ : ℝ) * w647341 - o ≤ w628217.v748064 z (a₀ • w916375 z) Q.w186325 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [w859779, hleft]
    obtain ⟨V₀, w846249, hpr, w592256⟩ := Q.w713545 v
    have ht := w388024 a₀
    rw [w234631] at ht
    have h1 : ((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.w696289.w056814 := by
      rw [ht, Q.w165807, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.w573146 (Q.D.ul v) (w114994 v) (hh v) v (by rw [Q.w691220]) V₀ w846249 hpr (Q.us v) w592256 _ h1
    rw [Q.w977304 v, w795835, ← w416294] at hc
    have hl := w929060.w863825 _ w305445 _ w878459 (w401429 v).2 _ a₀ w647341
      (((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (w225675 (S.v040221 (Q.us Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [w179122, ht] at hl
    have hE : A' * (w429232 / A' * (w225675 (S.v040221 (Q.us Q.D.c₀)) + 1) * x ^ 8) =
        w429232 * (w225675 (S.v040221 (Q.us Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : w429232 * (w225675 (S.v040221 (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ w429232 * (Q.w048350 + 1) * x ^ 8 := by
      have h5 : w225675 (S.v040221 (Q.us Q.D.c₀)) + 1 ≤ Q.w048350 + 1 := by linarith
      have w911673 := mul_le_mul_of_nonneg_left h5 (mul_nonneg w926587.le w418287)
      linarith
    have ho' : w429232 * (Q.w048350 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.w048350 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have w360569 : ∀ m : ℝ, 0 ≤ m → w268687 * (m / (g.β * sc.T ^ 2)) ≤ m := fun m hm => by
    rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ (by positivity) hm (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left w585883 hm)
  have w752458 : -(HI : ℝ) * (Q.D.w125775 + Q.D.w117776) - o ≤
      (HI : ℝ) * w530770 Q.w079477 (w628217.w220534 (w035765 p.1.P) (S.v040221 (B.v480196 w.W))) := by
    have hneg := Q.D.w578267 B hB
    rw [← (Q.w793004 (S.v040221 (B.v480196 w.W))).2.2.1] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg w775400.le
    have h2 := w360569 _ w809025
    rw [w309376]
    linarith
  have w773094 : -(HI : ℝ) * (Q.E.w125775 + Q.E.w117776) - o ≤
      (HI : ℝ) * w530770 Q.w186325 (w628217.w220534 (w035765 p.1.P) (S.v040221 (B.v480196 w.W))) := by
    have hneg := Q.E.w578267 B hB'
    rw [← (Q.w793004 (S.v040221 (B.v480196 w.W))).2.2.2] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg w775400.le
    have h2 := w360569 _ w296309
    rw [w309376]
    linarith
  have w106041 : 0 < w174256 := by rw [← NNReal.coe_pos, w047199]; exact w801633
  have w350280 : 0 < HI := by rw [← NNReal.coe_pos, w309376]; exact w775400
  have w082940 : 0 < δ := by rw [← NNReal.coe_pos, w943137]; positivity
  have hδ1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe, w943137, NNReal.coe_one]; exact pow_le_one₀ hx0.le hx1
  have w755442 : 0 < a₀ := by rw [← NNReal.coe_pos, w234631]; exact w926587
  have w886135 : a₀ ≤ w174256 := by rw [← NNReal.coe_le_coe, w234631, w047199]; exact w285593
  have key := w419993 (K := w637941 p.1.P) (M := S.R) (p.1.P : ℕ) V w628649 hq w174256 HI δ a₀ w106041 w350280 w636060
    w082940 hδ1 w755442 w886135 w116903 w787560 w339905 Fs Φ w916375 hFs Q.D.w125775 Q.D.w117776 Q.E.w125775 Q.E.w117776 w314287 w647341
    (w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 (Q.us Q.D.c₀))) hΦ hu he Q.w077527.1 Q.w077527.2 w270489 w428883
    w577667 w265527 w978833 w999319 w852373 w194434 w752458 w773094
  rw [w943137, w234631] at key
  rw [ho, ho₁] at key
  rw [← hx]
  have hfin := w929060.v524025 hx0 hx1 w081952 (by rw [w595136]; positivity) (by rw [w416294]; positivity) w701523 w597570 w814361
    w318080 Q.w960454
  refine le_trans key ?_
  rw [add_assoc, add_assoc]
  exact add_le_add (le_of_eq rfl) (by linarith [hfin])

end w920300.v705012
