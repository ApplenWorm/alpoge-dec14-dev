import P.M20025
import P.M24186

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w873567.A
open MvPolynomial Classical
open W (v426578)
open w209888 (w212964 w816164 w518530)

theorem w455305 (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hp hq
    refine ⟨a + b + 1, fun X h => ?_⟩
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_right a b)
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_left b a)
    rw [map_add, pow_succ]
    nlinarith [ha X h, hb X h, pow_nonneg (zero_le_two.trans h) (a + b)]
  | monomial n a =>
    refine ⟨a + n, fun X h => ?_⟩
    rw [Polynomial.aeval_monomial, pow_add]
    exact mul_le_mul_of_nonneg_right ((show (a : ℝ) ≤ 2 ^ a by exact_mod_cast a.lt_two_pow_self.le).trans
      (pow_le_pow_left₀ zero_le_two h a)) (pow_nonneg (zero_le_two.trans h) n)
variable {S : w911996} {D : w063846} {Γ : Subgroup (w473129 D.n)} {M w k : ℕ} {y : w295602 D.n ℝ} {f g h : w295602 D.n ℝ → ℂ} {s : w295602 D.n ℝ → w771072 D → ℂ}
  {β : Fin (v426578 D) → w295602 D.n ℂ} {x : w771072 D → w682062 D M w} {δ : w771072 D → Derivation ℂ (w682062 D M w) (w682062 D M w)}
theorem w221502 (D : w063846) : v426578 D ≤ D.n := (Nat.div_le_self _ _).trans (Matrix.rank_le_width _)
theorem v037707 {γ : w473129 D.n} (g : γ ∈ D.w499190 M) (u : v089970 γ y ∈ D.X) : y ∈ D.X := by
  have mul : ∀ (a b : w473129 D.n) y, v089970 (a * b) y = v089970 a (v089970 b y) := fun a b y => by
    rw [v089970, v089970, v089970, Matrix.mulVec_mulVec]; exact congrArg (Matrix.mulVec · y) (Matrix.map_mul (f := Int.castRingHom ℝ))
  have one : ∀ y : w295602 D.n ℝ, v089970 1 y = y := fun y => by simp [v089970]
  have k : ∀ y, v089970 γ y ∈ D.X ↔ y ∈ D.X := by
    clear u
    induction g using Subgroup.closure_induction with
    | mem γ a => exact fun y => ⟨fun u => (a.1.2.ge u).elim fun z e => by
        rw [← one y, ← inv_mul_cancel γ, mul, ← e.2, ← mul, inv_mul_cancel, one]; exact e.1, fun u => a.1.2.le ⟨y, u, rfl⟩⟩
    | one => exact fun y => by rw [one]
    | mul a b _ _ p q => exact fun y => by rw [mul, p, q]
    | inv a _ p => exact fun y => by rw [← p, ← mul, mul_inv_cancel, one]
  exact (k y).1 u
theorem w735686 (m : y ∈ D.X) (r : w682062 D M w) : v688623 r y = w133477 ⟨y, m⟩ 1 r := dif_pos m
theorem w284150 (d : w407988 s β h x δ) (y : D.X) : w133477 y 1 ∘ x = s y := funext fun i => (congrFun (d i).1 _).trans (by simp [hat])
theorem w035681 (d : w407988 s β h x δ) (y : D.X) (P : MvPolynomial (w771072 D) ℂ) : w133477 y 1 (aeval x P) = eval (s y) P :=
  (comp_aeval_apply _ _ _).trans (congrArg (aeval · P) (w284150 d y))
theorem w956631 (e : Set.EqOn f g D.X) (o : w692049.v166931 D f y k) : w692049.v166931 D g y k :=
  o.congr' (eventually_mem_nhdsWithin.mono e) Filter.EventuallyEq.rfl
theorem mk (l : w816164 D Γ M) (m : w212964 D Γ (w * k) f) : ∃ r ∈ w541248 M w Γ k, ∀ y : D.X, w133477 y 1 r = f y :=
  ⟨⟨_, Algebra.subset_adjoin ⟨k, f, ⟨m.1, fun γ a => m.2 γ (l.2.2.1 a)⟩, rfl⟩⟩, Submodule.subset_span ⟨f, m, rfl⟩,
    fun y => (congrArg (· * f y) (one_pow k)).trans (one_mul _)⟩
theorem v115716 {Ξ Y 𝔇} (c : w151962 S D Γ M w Ξ Y s 𝔇 β h) : 0 < w ∧ w ≤ Y ∧ ((𝔇.totalDegree - 1 : ℕ) : ℝ) ≤ Y ∧
    (∀ μ, W.w134706 Y (𝔇.coeff μ)) ∧ ∀ b ∈ Ξ, eval (s b) 𝔇 ≠ 0 := by
  obtain ⟨r, Δ, z, a, e, -, c⟩ := c.emb
  exact ⟨e.pos.2.2.2.1, (Nat.cast_le.2 ((Nat.le_add_right _ _).trans e.pos.2.2.2.2)).trans a,
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩

theorem v146156 (w312980 : w155607) (w264027 : w343185) (w162415 : w290664 S) (w902406 : w079843) (w289077 : w928133 S) (tan : w856818 S) : w064892 S := fun n => by
  obtain ⟨⟨_, w289077⟩, _, tan⟩ := And.intro (w289077 n) (tan n)
  refine ⟨2 * n, fun D Γ M w Ξ Y s 𝔇 β h w807418 c w962642 sub d ⟨m, U, x₀, d', sd, w384715, w511153⟩ k j => ?_⟩
  obtain ⟨x, δ, dl, w057762⟩ := w162415 D Γ M w Ξ Y s 𝔇 β h c
  obtain ⟨w636601, w875373⟩ := w289077 D Γ M w Ξ Y s 𝔇 β h x δ w807418 c dl w057762
  obtain ⟨_, w312980⟩ := w312980 (v426578 D)
  obtain ⟨-, w247127, d1, -, nz⟩ := v115716 c
  obtain ⟨lv, -, y2, w986635, -⟩ := c.w499190
  have w357546 := fun k r => ((w264027 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have t1 : (1 : ℝ) ≤ k + j + 1 := le_add_of_nonneg_left (by positivity)
  have w223984 : 1 ≤ Y ^ 2 := by nlinarith
  have one : ∀ i, ∃ (ρ : ℕ) (Λ : w682062 D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d' i * ((k + j + 1) * Y ^ 2) ^ v426578 D ∧ ∀ r ∈ w541248 M w Γ k,
      Λ r = 0 → ∀ y ∈ D.v460018 (U i) (x₀ i), v688623 (aeval x 𝔇) y ≠ 0 → w692049.v166931 D (v688623 r) y j := fun i => by
    by_cases e : ∃ y ∈ D.v460018 (U i) (x₀ i), v688623 (aeval x 𝔇) y ≠ 0
    swap
    · exact ⟨0, 0, by rw [Nat.cast_zero]; positivity, fun _ _ _ y a b => absurd ⟨y, a, b⟩ e⟩
    obtain ⟨J, w630743, w367541⟩ := tan D Γ M w Ξ Y s 𝔇 β h x δ w807418 c dl w057762 _ _ (w384715 i).1 e
    obtain ⟨𝔭, hp⟩ : ∃ 𝔭 : Ideal (w682062 D M w), ∀ r, r ∈ 𝔭 ↔ ∀ y ∈ D.v460018 (U i) (x₀ i), v688623 r y = 0 :=
      ⟨⨅ y : D.v460018 (U i) (x₀ i), RingHom.ker (w133477 ⟨y.1, y.2.1⟩ 1), fun r => Ideal.mem_iInf.trans
        ⟨fun a y b => (w735686 b.1 r).trans (a ⟨y, b⟩), fun a y => (w735686 y.2.1 r).symm.trans (a y y.2)⟩⟩
    obtain ⟨Λ, hΛ⟩ := w312980 _ _ x δ 𝔇 _ w057762 𝔭 J (fun k => d' i * (w * k + 1) ^ D.w457948 (U i) (x₀ i)) (fun a b l => by dsimp only; gcongr)
      (fun k g a b c l => (hp _).2 (w367541 k g a (fun y u => ⟨(hp _).1 b y u, fun l v => (hp _).1 (c l v) y u⟩) l))
      (fun k f a => ((w384715 i).2.2 (w * k) (fun l => v688623 (f l)) fun l => (w357546 _ _ (a l)).1).imp fun a b => ⟨b.1, (hp _).2 fun y u => by
        simpa only [w735686 u.1, map_sum, map_smul, smul_eq_mul] using b.2 y u⟩) k j
    refine ⟨_, Λ, ?_, fun r a b y u v => (w875373 r ⟨y, u.1⟩ j).1 ((((w537204 _).choose_spec _ _ x δ 𝔇 _ w057762).2.2.2 _ _ _ w636601 _ k j r a).2
      (w735686 u.1 _ ▸ v) fun l e => (w735686 u.1 _).symm.trans ((hp _).1 (hΛ r a b l e) y u))⟩
    generalize 𝔇.totalDegree - 1 = e at d1
    have w450000 : (0 : ℝ) ≤ k := k.cast_nonneg
    have w271445 : (0 : ℝ) ≤ j := j.cast_nonneg
    have a1 : (j : ℝ) ≤ (k + j + 1) * Y ^ 2 := by nlinarith
    have a2 : (w : ℝ) * (k + j * e) + 1 ≤ (k + j + 1) * Y ^ 2 := by
      nlinarith [mul_le_mul w247127 (show (k : ℝ) + j * e ≤ (k + j) * Y by nlinarith) (by positivity) (by linarith)]
    push_cast
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le t1 w223984) w630743)) (by positivity)
    rw [pow_add]; gcongr
  choose ρ Λ l1 w079641 using one
  refine ⟨∑ i, ρ i, .pi fun t => .proj (finSigmaFinEquiv.symm t).2 ∘ₗ Λ (finSigmaFinEquiv.symm t).1, ?_, fun r a z b hb => ?_⟩
  · rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => l1 i).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, mul_pow, ← mul_assoc, pow_mul]
    have := (w221502 D).trans w807418
    gcongr
  obtain ⟨i, γ, g, y, u, rfl⟩ := w511153 b hb
  refine ((w902406 D).2.2 Γ lv.2.2.2 _ _ (w357546 _ _ a).1 γ g y u.1 j).2 (w079641 i r a (funext fun t => ?_) y u fun e => nz _ (sub hb) ?_)
  · exact (finSigmaFinEquiv.symm.surjective.forall (p := fun u => Λ u.1 r u.2 = 0)).2 (congrFun z) ⟨i, t⟩
  · rw [← w035681 dl ⟨_, w986635 (sub hb)⟩, ← w735686, (w357546 _ _ (w675248 w057762 w057762.w396367.1)).1.2 γ g y u.1, e, mul_zero]

set_option maxHeartbeats 1000000 in
theorem v107087 : w619531 S := fun _ w900494 w469152 w979631 w075181 w705265 w264027 w162415 w902406 w289077 w884758 span abs w705449 n => by
  choose c₂ w469152 using w469152
  obtain ⟨C₂, hC⟩ := ((Set.finite_le_nat n).image c₂).bddAbove
  obtain ⟨⟨_, w289077⟩, ⟨c₁, w884758⟩, ⟨_, span⟩, ⟨c₃, abs⟩, c₄, w705449⟩ := And.intro (w289077 n) (And.intro (w884758 n) (And.intro (span n)
    (And.intro (abs n) (w705449 n))))
  obtain ⟨c, hc⟩ := w455305 ((2 * (2 * .X + 2 * .X ^ c₁ + n ^ 2 * .X) ^ C₂ + 2 + (.X + 1) * .X) + .X * (.X * (2 * .X ^ c₄)) ^ n * .X ^ c₃ +
    .X * ((n + 1) * (.X ^ c₁ * .X ^ n ^ 2)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h w807418 ch w962642 sub w801444 d Z R m k₀ hp w085426 lt => ?_⟩
  obtain ⟨x, δ, dl, w057762⟩ := w162415 D Γ M w Ξ Y s 𝔇 β h ch
  obtain ⟨w636601, w875373⟩ := w289077 D Γ M w Ξ Y s 𝔇 β h x δ w807418 ch dl w057762
  obtain ⟨Δ, w528165, cl⟩ := w884758 D Γ M w Ξ Y s 𝔇 β h x δ w807418 ch dl w057762
  obtain ⟨q, q0, span⟩ := span D Γ M w Ξ Y s 𝔇 β h x δ w807418 ch dl w057762
  replace abs := abs D Γ M w Ξ Y s 𝔇 β h w807418 ch w962642 sub d w085426
  obtain ⟨w579066, w247127, d1, hz, nz⟩ := v115716 ch
  obtain ⟨lv, w234606, y2, w986635, al⟩ := ch.w499190
  obtain ⟨x', δ', w525242, w359966⟩ := w162415 D _ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.w325679, ⟨lv.1, lv.2.1, lv.2.2.1.trans lv.2.2.2, le_rfl⟩, w234606, y2, w986635, al⟩
  obtain rfl : x = x' := funext fun i => Subtype.ext ((dl i).1.trans (w525242 i).1.symm)
  generalize 𝔇.totalDegree - 1 = e at d1 w057762
  have w357546 := fun k r => ((w264027 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have en := (w221502 D).trans w807418
  have w253539 : 0 ≤ Y := by linarith
  have w223984 : 1 ≤ Y := by linarith
  have w064955 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 lv.1
  have w846338 : ∀ b : D.X, b.1 ∈ Ξ → w133477 b 1 (aeval x 𝔇) ≠ 0 := fun b a => w035681 dl b 𝔇 ▸ nz _ a
  obtain ⟨Y₁, hY⟩ : ∃ Y₁, Y₁ = 2 * Y + 2 * Y ^ c₁ + n ^ 2 * Y := ⟨_, rfl⟩
  have w590009 : Y ≤ Y₁ := by rw [hY, two_mul, add_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m', φ, κ, N, C, K, op⟩ := w469152 (v426578 D) _ _ x δ 𝔇 e w057762 Δ _ Y₁ cl (fun μ => ⟨(hz μ).1, fun τ => ((hz μ).2 τ).trans
    (Real.exp_le_exp.2 w590009)⟩) (by
      have : Real.log (Δ * M ^ D.n ^ 2 : ℕ) ≤ Δ + n ^ 2 * Y := by
        obtain rfl | z := eq_or_ne Δ 0
        · simp; positivity
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (Nat.cast_ne_zero.2 z) (by positivity), Real.log_pow, Nat.cast_pow]
        exact add_le_add (Real.log_le_self Δ.cast_nonneg) (mul_le_mul (by gcongr) w234606 (Real.log_nonneg w064955) (by positivity))
      linarith)
  have w047994 : Y₁ ^ c₂ (v426578 D) ≤ Y₁ ^ C₂ := pow_le_pow_right₀ (w223984.trans w590009) (hC ⟨_, en, rfl⟩)
  have P0 : 0 ≤ Y₁ ^ c₂ (v426578 D) := pow_nonneg (w253539.trans w590009) _
  generalize Y₁ ^ c₂ (v426578 D) = P at op P0 w047994
  have w747348 : 2 * P + 2 + (Y + 1) * Y ≤ Y ^ c := by
    refine le_trans ?_ (hc Y y2)
    rw [← hY, add_assoc (_ + _ + _)]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  obtain ⟨𝒯, w228200⟩ : ∃ 𝒯 : Finset (Finset (w295602 D.n ℝ)), ∀ T, T ∈ 𝒯 ↔ T ⊆ w801444 ∧ ∃ w264715 : Finset _, R ≤ w264715.card ∧ w518530 D Γ Z w264715 ∧
      ∀ b ∈ w264715, ∃ γ ∈ Γ, ∃ a ∈ T, a ∈ D.X ∧ b = v089970 γ a :=
    ⟨w801444.powerset.filter _, fun T => Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)⟩
  obtain ⟨C', w979631⟩ := (w979631 (v426578 D)).choose_spec _ _ x δ 𝔇 e w057762 m' φ κ N P C K _ _ _ (w962642.subtype (· ∈ D.X)) Y 𝒯.card op w636601 P0 w253539
    fun b a => ⟨w846338 b (sub (Finset.mem_subtype.1 a)), w284150 dl b ▸ hp _ (Finset.mem_subtype.1 a)⟩
  obtain ⟨C'', w075181⟩ := (w075181 (v426578 D)).choose_spec _ _ x δ 𝔇 e w057762 Ξ.card
  obtain ⟨t, ht⟩ := exists_nat_ge (C'' + C')
  obtain ⟨j₀, hj⟩ : ∃ j₀, j₀ = q * (t + k₀ + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (Z + 2) ^ c₄ * j₀ := ⟨_, rfl⟩
  have w630743 : t + k₀ + 1 ≤ j₀ := hj ▸ Nat.le_mul_of_pos_left _ q0
  have w367541 : j₀ ≤ k := hk ▸ Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ρ, Λ, w288486, hΛ⟩ := abs k (m * k)
  have w361913 : (m + 1 + 1) * ρ < R * j₀ ^ v426578 D := by
    have w780697 : 2 ≤ Y + Z + m := by linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have w991243 : Y ≤ Y + Z + m ∧ (m + 1 + 1 : ℝ) ≤ Y + Z + m ∧ (Z + 2 : ℝ) ≤ Y + Z + m := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have u4 := hc _ w780697
    generalize Y + Z + m = U at w780697 w991243 u4 lt
    have u0 : 0 < U := by linarith
    have w456038 : (k + (m * k : ℕ) + 1 : ℝ) ≤ U * (2 * U ^ c₄) * j₀ :=
      calc _ ≤ (m + 1 + 1) * (k : ℝ) := by push_cast; linarith [(Nat.one_le_cast.2 (by omega) : (1 : ℝ) ≤ k)]
        _ = (m + 1 + 1) * (2 * (Z + 2) ^ c₄) * (j₀ : ℝ) := by rw [hk]; push_cast; ring
        _ ≤ _ := by gcongr; exacts [w991243.2.1, w991243.2.2]
    have w475049 : (U * (2 * U ^ c₄)) ^ v426578 D ≤ (U * (2 * U ^ c₄)) ^ n := pow_le_pow_right₀ (by
      nlinarith [one_le_pow₀ (show 1 ≤ U by linarith) (n := c₄)]) en
    have w271445 : (0 : ℝ) < j₀ := Nat.cast_pos.2 (by omega)
    refine Nat.cast_lt (α := ℝ).1 ?_
    push_cast
    calc _ ≤ U * (d * (U * (2 * U ^ c₄) * j₀) ^ v426578 D * U ^ c₃) := mul_le_mul w991243.2.1 (w288486.trans (by gcongr; exact w991243.1))
          ρ.cast_nonneg u0.le
      _ = d * (U * (U * (2 * U ^ c₄)) ^ v426578 D * U ^ c₃) * j₀ ^ v426578 D := by ring
      _ ≤ d * U ^ c * j₀ ^ v426578 D := by
        gcongr
        exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (by gcongr)) (by positivity)) u4
      _ < _ := by gcongr
  obtain ⟨E, hE⟩ : ∃ E : Finset (w295602 D.n ℝ) → Submodule ℂ (w682062 D M w), ∀ T r, r ∈ E T ↔ ∀ b : D.X, b.1 ∈ T → r ∈ w363707 b (w * k) :=
    ⟨fun T => ⨅ (b : D.X) (_ : b.1 ∈ T), (w363707 b (w * k)).restrictScalars ℂ, fun T r => by simp [Submodule.mem_iInf]⟩
  obtain ⟨F, f1, f2, w207706⟩ := w979631 k (m * k) (m + 1) ρ Λ (fun i => E (𝒯.equivFin.symm i)) m.succ_pos
    (span k (hk ▸ (hj ▸ dvd_mul_right q _).mul_left _)) (fun r a z b u => (w875373 r b _).2 (hΛ r a z _ (Finset.mem_subtype.1 u))) fun i => by
      obtain ⟨-, w264715, a1, a2, a3⟩ := (w228200 _).1 (𝒯.equivFin.symm i).2
      obtain ⟨f, p1, p2⟩ := w705449 D Γ M Z w264715 w807418 lv a2 j₀ (w * k) (le_trans (by
        rw [hk, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left k w579066))
      choose r r1 r2 using fun i => mk lv (p1 i)
      have li : LinearIndependent ℂ ((E (𝒯.equivFin.symm i)).mkQ ∘ r) := Fintype.linearIndependent_iff.2 fun a z =>
        congrFun (p2 a fun b hb => by
          obtain ⟨γ, g, b, u, v, rfl⟩ := a3 b hb
          have m := sum_mem fun i (_ : i ∈ Finset.univ) => (w541248 M w Γ k).smul_mem (a i) (r1 i)
          refine w956631 (fun y u => ?_) (((w902406 D).2.2 Γ lv.2.2.2 _ _ (w357546 _ _ m).1 γ g b v _).2 ((w875373 _ ⟨b, v⟩ _).1
            ((hE _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 (.trans ?_ z)) _ u)))
          · simp only [w735686 u, map_sum, map_smul, smul_eq_mul, r2]
          · exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
      have le := Nat.succ_le_of_lt (w361913.trans_le (Nat.mul_le_mul_right _ a1))
      refine ⟨r ∘ Fin.castLE le, fun i => r1 _, fun a z => funext (Fintype.linearIndependent_iff.1
        (li.comp _ (Fin.castLE_injective le)) a (.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 z)))⟩
      exact ((map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).symm
  refine ⟨k, by omega, v688623 F, (w357546 _ _ f1.1).1, fun b a => (w875373 F ⟨b, w986635 (sub a)⟩ _).1 (f2 _ (Finset.mem_subtype.2 a)),
    fun w264715 a1 a2 a3 => ?_, fun j T a1 a2 => ?_, fun ⟨y, u, v⟩ => ?_⟩
  · by_contra! o
    have w601501 : ∀ γ ∈ Γ, ∀ a, v089970 γ a ∈ D.X → a ∈ D.X := fun γ g a u => v037707 (lv.2.2.2 g) u
    refine (𝒯.equivFin.symm.surjective.forall (p := fun T => F ∉ E T)).2 w207706 ⟨w801444.filter fun a => ∃ γ ∈ Γ, v089970 γ a ∈ w264715, (w228200 _).2 ⟨Finset.filter_subset _ _,
      w264715, a2, a3, fun b hb => ?_⟩⟩ ((hE _ _).2 fun b hb => ?_)
    · obtain ⟨γ, g, a, u, rfl⟩ := a1 hb
      exact ⟨γ, g, a, Finset.mem_filter.2 ⟨u, γ, g, hb⟩, w601501 γ g a (a3 _ hb).1, rfl⟩
    · obtain ⟨γ, g, u⟩ := (Finset.mem_filter.1 hb).2
      exact (w875373 F b _).2 (((w902406 D).2.2 Γ lv.2.2.2 _ _ (w357546 _ _ f1.1).1 γ g b b.2 _).1 (o _ u))
  · obtain ⟨G, g1, g2, w731638, w969539, w120277⟩ := w075181 _ _ _ (T.subtype (· ∈ D.X)) N P _ k F j w636601 ((Finset.card_subtype _ _).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card a1))) op.pos.1 P0 f1 fun b a =>
        ⟨w846338 b (a1 (Finset.mem_subtype.1 a)), mt (w875373 F b j).1 (a2 _ (Finset.mem_subtype.1 a))⟩
    have w450000 : (0 : ℝ) ≤ k := k.cast_nonneg
    have w271445 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨_, v688623 G, by push_cast; nlinarith, (w357546 _ _ g1).1, ((w900494 (v426578 D)).choose_spec _ _ x δ 𝔇 e w057762).1 _ _ G g2 (fun τ χ a =>
      (w731638 τ χ a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity))) _ _ _ _ fun y u =>
      ⟨w133477 ⟨y, u⟩ 1, (w735686 u G).symm, w284150 dl _⟩, fun b a => w735686 (w986635 (a1 a)) G ▸ w969539 _ (Finset.mem_subtype.2 a),
      fun y u i o => (w875373 G ⟨y, u⟩ i).1 (w120277 _ i ((w875373 F ⟨y, u⟩ _).2 o))⟩
    rw [show ((k : ℝ) + (m * k : ℕ)) * (P + (e + 1) * Y) / (m + 1 : ℕ) = k * (P + (e + 1) * Y) by push_cast; field_simp; ring]
    have w420966 : (t : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left w747348 (add_nonneg w450000 w271445), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d1 w253539) w450000,
      mul_nonneg w271445 P0, mul_nonneg w271445 (mul_nonneg w253539 w253539), mul_nonneg w271445 w253539]
  obtain ⟨j, a1, Ψ, a2, a3, w560602⟩ := (w705265 (v426578 D)).choose_spec _ _ x δ 𝔇 e w057762 _ _ _
    ((Ξ.filter (w692049.v166931 D (v688623 F) · k)).subtype (· ∈ D.X)) _ k F f1.1 w636601 cl.1 (by omega) (fun z => v (by rw [w735686 u, z, map_zero]))
    fun b a => (Finset.mem_filter.1 (Finset.mem_subtype.1 a)).imp (w846338 b) (w875373 F b k).2
  obtain ⟨g1, g2⟩ := ((w264027 D M w).2.2.2.2 _ le_rfl j _).1 (w675248 w359966 a3)
  refine ⟨w * j, _, ?_, g1, by_contra fun z => a2 (v255836 w057762 (Subtype.ext (g2.trans (funext fun p => ?_)) |>.trans (map_zero _).symm)),
    fun b a o => (w735686 (w986635 a) _).trans (w560602 _ (Finset.mem_subtype.2 (Finset.mem_filter.2 ⟨a, o⟩)))⟩
  · have v1 : Y ≤ Y * M := le_mul_of_one_le_right w253539 w064955
    have v2 : M ≤ Y * M := le_mul_of_one_le_left (by linarith) w223984
    refine le_trans (le_add_of_nonneg_of_le (by positivity) ?_) (hc _ (y2.trans v1))
    push_cast
    refine mul_le_mul (w247127.trans v1) ((Nat.cast_le.2 a1).trans ?_) j.cast_nonneg (by positivity)
    push_cast
    exact mul_le_mul (by gcongr) (mul_le_mul (w528165.trans (by gcongr)) ((pow_le_pow_left₀ (by positivity) v2 _).trans
      (pow_le_pow_right₀ (w223984.trans v1) (by gcongr))) (by positivity) (by positivity)) (by positivity) (by positivity)
  · exact mul_eq_zero_of_right _ (not_not.1 fun a => z ⟨_, p.1.2, a⟩)

end w581521.w873567.A
