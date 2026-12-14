import P.M26966
import P.M60031
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open w810138.w527224.R (w671177 w770949 w643466 w521342 w324987 w003121 w424345 w587188 w841299 w145105)

theorem w045148 {a b : v460876 (g + r) ℤ} (ha : ∀ j, a *ᵥ low ℤ g j = low ℤ g j)
    (hb : ∀ j, b (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) : w769232 (a * b) = w769232 a * w769232 b := by
  have cn : ∀ (i : Fin g) (k : Fin r), Fin.castAdd r i ≠ Fin.natAdd g k := fun i k e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  ext i j
  have h1 : ∀ k, a (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (.inl (Fin.natAdd g k)) = 0 := fun k => by
    have := congrFun (ha k) (Sum.map (Fin.castAdd r) (Fin.castAdd r) i)
    rw [low, mulVec_single_one, Pi.single_eq_of_ne (by rcases i with i | i <;> simp [cn])] at this
    exact this
  have h2 : ∀ k, b (.inr (Fin.natAdd g k)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j) = 0 := fun k => by
    rw [hb, Pi.single_eq_of_ne (by rcases j with j | j <;> simp [cn])]
  simp only [w769232, submatrix_apply, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Sum.map_inl, Sum.map_inr]
theorem w318221 (hA : w360912) (lw : Lw g M) {γ : w467740 (g + r)} (h : v568754 M γ) (L : ℕ) : v139598 L γ.1 :=
  (hA g r M lw (fun _ => ⟨0, w651982 lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
theorem w997346 (l : w326116) (hA : w360912) (lw : Lw g M) {γ δ : w467740 (g + r)} (h : v568754 M γ) (h' : v568754 M δ) : v568754 M (γ * δ) :=
  ⟨mul_mem h.1 h'.1, w994896.w545402.2 (by
    rw [Submonoid.coe_mul, w045148 (w822929 l h.1) fun j => ((w318221 hA lw h' 1).2.2 j).1, map_mul, w994896.w545402.1 h.2,
      w994896.w545402.1 h'.2, ← map_mul, mul_one])⟩
theorem w793887 (hA : w360912) (lw : Lw g M) (c₀ : w529675 g M) {γ : w467740 (g + r)} (h : v568754 M γ) {L : ℕ} (hL : 0 < L) : ∃ k : ℕ,
    ∀ T ∈ w982834 g r, w228282.co M T (none, c₀) ≠ 0 → ∀ a, w204465 L c₀ T a = w642562.w882505 M ^ k * w204465 L c₀ (v089970 γ.1 T) (γ.1 *ᵥ a) :=
  let ⟨_, _, k, hk⟩ := hA g r M lw c₀ γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)
  ⟨k, fun T h1 h2 => (hk T h1 h2 L hL).1⟩
theorem w003292 (w747348 : w971503) {β : ℂ → w300491 (g + r)} {b : w300491 (g + r)} (h : w113782 β b) {c₀ : w529675 g M}
    (h0 : w228282.co M b (none, c₀) ≠ 0) (L : ℕ) (a : v574918 (g + r)) :
    Tendsto (fun t : ℝ => w204465 L c₀ (β (t * I)) a) atTop (𝓝 (w204465 L c₀ b a)) :=
  (w879945 w747348 h _).div (w879945 w747348 h _) h0

set_option maxHeartbeats 600000 in
theorem w006482 (w266215 : w468798.w490032) (l : w326116) (w747348 : w971503) (hM : w701186) (w374419 : w810138.w527224.w840114) (hA : w360912) (H : w055004) (w187008 : w085977)
    (hi : w481271) : w357213 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y w275744 𝒮 Γ ρ s y k β w443008 R i γ κ u₀ O p n₀ 𝓗 D C P o w569478 w059037 lp w805183
    w583730 q
  have w222759 := l.w055765
  have M0 := w651982 lw
  have w532151 := Nat.le_of_dvd M0 lw.1
  have w856118 : Odd (p ^ n₀) := (lp.odd_of_ne_two (by omega)).pow
  have w073250 : ∀ x : ℤ, 0 < x → x < p → IsCoprime x (p ^ n₀ : ℕ) := fun x h1 h2 => by
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 lp).coprime_iff_not_dvd.2 fun d => absurd (Int.le_of_dvd h1 d)
      (not_le.2 h2)).symm.pow_right
  generalize p ^ n₀ = L at *
  have w763331 := w856118.pos
  have B := P.w059037 i
  have B' : v782116 𝒮 s y fun u => w468274 γ.1 (β i u) := ⟨fun u hu => (AnalyticAt.comp (g := w177209 γ.1)
      (f := fun u => (β i u).1) ((w266215 _ _).2 _ ((C.w321856.w511153.mem _ (B.2 u hu)).2 _ γ.2)).1
      (analyticAt_fst.comp (B.1 u hu))).prod (analyticAt_snd.comp (B.1 u hu)),
    fun u hu => C.w321856.w511153.w050415 _ γ.2 _ (B.2 u hu)⟩
  obtain ⟨e₀, he₀⟩ := w725043 hi lw D C
  have w080424 : Differentiable ℂ fun u => (s : ℂ) * ex u := by unfold ex; fun_prop
  have w753777 : ∀ {β : ℂ → v996760 (w354531 g r) (Fin m)}, v782116 𝒮 s y β → ∀ j a E, w720778 L a → (t.isLeft ∨ e₀ r ≤ E) →
      w849500 s y fun u => (s * ex u) ^ E * w204465 L c₀ (w210497 j (β u).1) a := fun {β} B j a E h1 h2 =>
    w671177.2 ⟨fun u hu => ((w080424.analyticAt u).pow E).mul (AnalyticAt.comp (g := fun v => w204465 L c₀ (w210497 j v) a)
      (f := fun u => (β u).1) (w264425 w747348 j (w418002 C j (B.2 u hu)).1 (w418002 C j (B.2 u hu)).2.1 L a)
      (analyticAt_fst.comp (B.1 u hu))), fun u hu => he₀ _ (B.2 u hu) j L r E a w763331 (w906692 h1) h2⟩
  have hq : (w617739 s y u₀, q) ∈ 𝒮 := B'.2 _ o.1
  have h₀ := B.2 _ o.1
  obtain ⟨ty, -, w269440⟩ := w764637 D C hq
  have le : ∀ i, O.valuation (q.2 i) ≤ 1 := fun i => by have := w424345 w374419 o (w602113 D C B' i); exact this
  obtain ⟨t1, t2, w823203⟩ := w418002 C true hq
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨w525533, b, l1, w079641⟩ := w059037
    obtain ⟨c', 𝒯, w113447, -⟩ := lw.2.1 g (.inl rfl)
    obtain ⟨_, -, lc⟩ := w684834 w747348 w374419 (hM g r M c' 𝒯 w113447) D C B
    have w112077 : q.2 I.ζ = w642562.w882505 M := (C.w715738 _ hq).1.2.2.2.2.1
    have w337208 : O.valuation (w642562.w882505 M) = 1 := w810138.w557246.w725485 _ (by positivity) (w145105 M0)
    have w235148 : ∀ k : ℕ, w849500 s y fun _ => w642562.w882505 M ^ k := fun k =>
      w324987 (w770949 (w602113 D C B I.ζ) fun u hu => (C.w715738 _ (B.2 u hu)).1.2.2.2.2.1) k
    have w160042 : ∀ j a, w720778 L a → w849500 s y fun u => w204465 L c₀ (w210497 j (β i u).1) a := fun j a h =>
      w770949 (w753777 B j a 0 h (.inl rfl)) fun u _ => by rw [pow_zero, one_mul]
    have w233073 : v568754 M (ρ false γ)⁻¹ := map_inv (ρ false) γ ▸ C.st false γ⁻¹
    have w537118 : v568754 M (ρ true γ * κ * (ρ false γ)⁻¹) := w997346 l hA lw (w997346 l hA lw (C.st _ _) w525533) w233073
    obtain ⟨k₁, w630743⟩ := w793887 hA lw c₀ w233073 w763331
    obtain ⟨k₂, w367541⟩ := w793887 hA lw c₀ w525533 w763331
    obtain ⟨k₃, w030712⟩ := w793887 hA lw c₀ (C.st true γ) w763331
    have back : v089970 (ρ false γ)⁻¹.1 (w210497 false q.1) = w210497 false (β i u₀).1 := by
      have a1 := w023782 w266215 w222759 C γ⁻¹ hq false
      have a2 := w014189 w266215 C γ⁻¹ γ h₀
      rw [inv_mul_cancel] at a2
      rw [← map_inv, ← a1]
      exact congrArg (w210497 false) ((congrArg Prod.fst a2).symm.trans (w266215 _ _).1)
    have rel : ∀ x, w720778 L x → O.valuation (w204465 L c₀ (w210497 false q.1) x - w642562.w882505 M ^ (k₁ + k₂ + k₃) *
        w204465 L c₀ (w210497 true q.1) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x hx => by
      rw [w630743 _ (w418002 C false hq).1 (w418002 C false hq).2.1, back, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec,
        ← mulVec_mulVec, pow_add, mul_assoc, show w210497 true q.1 = _ from w023782 w266215 w222759 C γ h₀ true,
        ← w030712 _ (w418002 C true h₀).1 (w418002 C true h₀).2.1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, w337208, one_pow,
        one_mul]
      have ha := (w934496 hA lw w233073).2 hx
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a at ha
      have t0 := (w003292 w747348 l1 (lc _ _ l1).1 L a).sub
        ((w003292 w747348 w079641 (lc _ _ w079641).1 L (κ.1 *ᵥ a)).const_mul (w642562.w882505 M ^ k₂))
      rw [← w367541 _ l1.1 (lc _ _ l1).1, sub_self] at t0
      have := w587188 w374419 o (w521342 (w160042 false a ha) (w643466 (w235148 k₂) (w160042 true _ ((w934496 hA lw w525533).2 ha)))) t0
      exact this
    rw [w112077]
    refine ⟨?_, fun h => ⟨_, w537118, ⟨_, rel⟩, h⟩⟩
    rintro ⟨γ', s', ⟨k', w638117⟩, h⟩
    have h0 : w642562.w882505 M ^ (k₁ + k₂ + k₃) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hML : (M * L : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 w763331.ne')
    refine w583730 _ _ ⟨1, isCoprime_one_left, fun _ => rfl, ?_⟩ h
    rw [one_smul]
    refine (w187008 g r M L c₀ lw.1 w856118 _ t1 (w642562.w882505 M ^ k' / w642562.w882505 M ^ (k₁ + k₂ + k₃)) O _ _
      (w841299 (by have := w424345 w374419 o (w003121 (M * L)); push_cast at this; exact this)
        (by have := w424345 w374419 o (w003121 (M * L)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ hML))
      (by rw [map_div₀, map_pow, map_pow, w337208]; simp)
      ⟨fun c => w823203 c ▸ (O.valuation_le_one_iff _).1 (le _), U, ty.1, fun c hc =>
        w823203 c ▸ w190973 (le _) (fun _ => le _) ty.2.2.1 hc⟩ (w318221 hA lw w537118 L) (w318221 hA lw s' L) fun x hx => ?_).1
    have := O.valuation.map_sub_lt (w638117 x hx) (rel x hx)
    rwa [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (w642562.w882505 M ^ k') h0, mul_assoc (w642562.w882505 M ^ (k₁ + k₂ + k₃)), ← mul_sub,
      map_mul, map_pow, w337208,
      one_pow, one_mul] at this
  · obtain ⟨Q, -, hQ⟩ := D.div
    have w784294 : (s : ℂ) * ex u₀ = q.2 I.z * MvPolynomial.aeval q.2 Q := w269440 Q hQ
    have w579066 : (s : ℂ) * ex u₀ ≠ 0 := w825271 C hq
    have z0 : q.2 I.z ≠ 0 := left_ne_zero_of_mul (w784294 ▸ w579066)
    have w661122 : w849500 s y fun u => (s : ℂ) * ex u := w671177.2 ⟨fun u _ => w080424.analyticAt u, fun u _ => w250134.w113124 (w617739 s y u) none⟩
    have w169351 : w383030 (fun u => (s : ℂ) * ex u) 1 := ⟨s, ofReal_ne_zero.2 P.pos.ne', tendsto_const_nhds.congr fun u => by
      rw [Rat.cast_one, one_mul, mul_div_cancel_right₀ _ (w292825.w714227 u)]⟩
    have wz : O.valuation (s * ex u₀) ≤ O.valuation (q.2 I.z) := by
      rw [w784294, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
        (w250134.w713358 O (fun i => (O.valuation_le_one_iff _).1 (le i)) Q))
    have w586492 : 0 < O.valuation (s * ex u₀) := zero_lt_iff.2 ((map_ne_zero _).2 w579066)
    have g1 : O.valuation (s * ex u₀) ≠ 1 := (lt_of_le_of_lt wz w569478).ne
    have az := w602113 D C B I.z
    obtain ⟨s₀, s0, sz⟩ := w374419 _ s y _ az ⟨u₀, o.1, z0⟩
    have w209650 : w626960 (O.valuation (s * ex u₀)) (O.valuation (q.2 I.z)) s₀ := w620292 o w661122 w169351 az s0 sz
    have s1 : s₀ ≤ 1 := (o.2.2 _ _ _ _ w661122 az w169351 sz).1 wz
    have s2 : 0 < s₀ := not_le.1 fun h => absurd w569478 (not_lt.2 (by
      simpa using (o.2.2 _ _ _ _ (w810138.w527224.w377019 s y).1 az (w810138.w527224.w377019 s y).2 sz).2 h))
    obtain ⟨e0, e1, e2⟩ := P.w443008 i
    obtain ⟨μ, hμ⟩ := w292825.w967314 (w := 0) (T := w443008 i) sz fun u a => by
      rw [e2 u a, ← Int.cast_zero, Rat.cast_intCast, w292825.w158689, one_mul]; rfl
    rw [add_zero] at hμ
    have w679729 : w443008 i ≤ Y := by exact_mod_cast e1
    have w310890 : 0 < μ := by
      have : (0 : ℚ) < μ := hμ ▸ mul_pos s2 (by exact_mod_cast e0)
      exact_mod_cast this
    have μ1 : μ ≤ w443008 i := by
      have : (μ : ℚ) ≤ w443008 i := hμ ▸ mul_le_of_le_one_left (by positivity) s1
      exact_mod_cast this
    have c2 := w073250 2 two_pos (by omega)
    have w125023 : IsCoprime (-2 * μ) L := c2.neg_left.mul_left (w073250 μ w310890 (by omega))
    have w316332 : ρ true (γ * R i * γ⁻¹) = ρ true γ * ρ true (R i) * (ρ true γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨w915672, w905775⟩ := w810138.w527224.R.w340430 (ρ true γ) _ (P.w317477 i true).1 (P.w317477 i true).2
    rw [← w316332] at w915672 w905775
    have ord : ∀ a η, w433119 L a → w204465 L c₀ (w210497 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η) ≠ 0 → ∃ σ : ℚ, ∀ (D : ℕ) (k : ℤ),
        (O.valuation (w204465 L c₀ (w210497 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η)) ^ D = O.valuation (q.2 I.z) ^ k ↔
          D * σ = k * s₀) ∧ (D * σ = k * s₀ → w993658 L ((ρ true (γ * R i * γ⁻¹)).1 - 1) (-2 * μ) a D k) := fun a η ha h0 => by
      have w465623 := w753777 B' true _ _ (w950994 ha (2 * L) η) (.inr le_rfl)
      obtain ⟨σ, w118748, w537118⟩ := w374419 _ s y _ w465623 ⟨u₀, o.1, mul_ne_zero (pow_ne_zero _ w579066) h0⟩
      have v : w626960 (O.valuation (s * ex u₀)) (O.valuation (s * ex u₀) ^ e₀ r *
          O.valuation (w204465 L c₀ (w210497 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η))) σ := by
        rw [← map_pow, ← map_mul]; exact w620292 o w661122 w169351 w465623 w118748 w537118
      refine ⟨_, fun D k => ⟨w363233 w586492 g1 (w761289 w586492 v) w209650 D k, w487766 hA H lw (e := w443008 i)
        (τ := fun u => w210497 true (w468274 γ.1 (β i u)).1) (C.st true _) w915672 w763331 (c2.mul_left (w073250 M (by omega) (by omega)))
        (fun u hu => ⟨(w418002 C true (B'.2 u hu)).1, (w418002 C true (B'.2 u hu)).2.1, ?_⟩) hμ (w497554 P.pos w537118)⟩⟩
      have a1 := w014189 w266215 C γ (R i) (B.2 u hu)
      have a2 := w014189 w266215 C (γ * R i * γ⁻¹) γ (B.2 u hu)
      rw [inv_mul_cancel_right, a1] at a2
      refine Eq.trans ?_ (w023782 w266215 w222759 C (γ * R i * γ⁻¹) (B'.2 u hu) true)
      rw [e2 u hu]
      exact congrArg (fun x : v996760 (w354531 g r) (Fin m) => w210497 true x.1) a2
    constructor
    · rintro ⟨N', s', h1, h2, h3, h4⟩
      have w269440 := w519318 (A := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1) - (-2 * μ) • N') w763331 c2 (fun a b => by
        generalize (ρ true (γ * R i * γ⁻¹)).1 - 1 = ν at w905775
        rw [show (s' • ν - (-2 * μ) • N')ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * (s' • ν - (-2 * μ) • N') =
          s' • (νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν) +
            (2 * μ) • (N'ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N') by
            simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
          show νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν = 0 from w905775, smul_zero, zero_add]
        exact (h2.1 a b).mul_left _) fun a ha => by
        obtain ⟨η, D', k', ⟨d0, d1⟩, d2⟩ := h4 a ha
        obtain ⟨σ, hσ⟩ := ord a η ha fun e => by
          rw [e, map_zero, zero_pow d0.ne'] at d1
          exact zpow_ne_zero k' ((map_ne_zero _).2 z0) d1.symm
        exact w403263 d0 ((hσ D' k').2 ((hσ D' k').1.1 d1)) d2
      exact w583730 ((ρ true (γ * R i * γ⁻¹)).1 - 1) _ (w196882 (y := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1))
        (w910106 ⟨s', h1, by simp, w994896.w545402.2 rfl⟩) ⟨_, w125023, by simp, w269440⟩) h3
    · refine fun h => ⟨(ρ true (γ * R i * γ⁻¹)).1 - 1, _, w125023, ⟨fun a b => ?_, fun j a => ?_⟩, h, fun a ha => ?_⟩
      · exact Dvd.intro 0 ((mul_zero _).trans (congrFun (congrFun w905775 a) b).symm)
      · rw [sub_mulVec, one_mulVec, (C.w321856.grp _).2.2 true j, sub_self]; exact dvd_zero _
      · obtain ⟨η, hη⟩ := (w228282.w557246.w962776 H w763331.ne' t1 t2).2 ((4 : ℤ) • a)
        obtain ⟨σ, hσ⟩ := ord a η ha hη
        have e : ((σ / s₀).den : ℚ) * σ = (σ / s₀).num * s₀ := by
          rw [← Rat.den_mul_eq_num, mul_assoc, div_mul_cancel₀ _ s2.ne']
        exact ⟨η, _, _, ⟨(σ / s₀).pos, (hσ _ _).1.2 e⟩, (hσ _ _).2 e⟩
end w228282.w642562.w172155
