import P.M78672
import P.M26930
import P.M07053
import P.M65830

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Filter Topology w581521.L w581521.E w581521.E.w590302 MeasureTheory RealInnerProductSpace
open W (w997872 w093127 w039537 w056596 w739545)
open w810138.w250134.w036596 (w497977)
open H.w068517 (w831684)

theorem w019375 {D : w063846} {r : ℕ} [hr : Fact r.Prime] [gp : Fact v508713] (tau : w646979) (w283685 : v692238) (w110666 : w416950) (sp : W.v699051 D) (w256766 : 16 ≤ r) {Z}
    (T : w561525 D Z) {ν : w427199 D.n ℚ_[r] → ℝ → Prop} {b : ℝ} (n1 : ν 1 1) (w570428 : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b))
    (w074350 : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (w959722 D (t • Z i j)) b) (hu : ∀ α ∈ w265173 D r 3, w093127 α ∈ w997872 D) {y} (hy : y ∈ D.X)
    (h : w744754 D) {c c' V R E W : ℕ} (w223984 : w770535 D y y ≤ c') (E2 : 16 * c' * W + 2 ≤ E)
    (op : ∀ g : w744754 D, v974390 D y (g.1 *ᵥ y) ≤ c ^ 2 → v522024 (D.w569409 y) R g.1 ∧ v522024 (D.w569409 y) R g⁻¹.1)
    (w398810 : ∀ x, x = y ∨ x = h.1 *ᵥ y → ∀ γ ∈ D.w499190 3, γ ≠ 1 → 1 ≤ W * v974390 D x (v089970 γ x)) {p : ℕ → w295602 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∃ i, 0 < m i ∧ w056596 D 1 (v089970 γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, w056596 D 1 y (p i) → m i ≤ {γ ∈ D.w499190 3 | w056596 D c (v089970 γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) {j : ℕ}
    (hj : 2 * ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n * V < 2 ^ j) :
    ∃ α ∈ w265173 D r 3, ∃ g, ν g ((b ^ 4) ^ (j + 1)) ∧ ‖v083616 ℚ_[r] α‖ ≤ ‖g‖ + 1 ∧
      ∀ v, w770535 D (h.1 *ᵥ y) ((w093127 α - h.1) *ᵥ v) ≤ (4 / E) ^ 2 * w770535 D y v := by
  letI : MeasurableSpace (w744754 D) := borel _
  haveI : BorelSpace (w744754 D) := ⟨rfl⟩
  obtain ⟨N, hN⟩ := w460546 (w915505 hy).2
  have w209888 : (16 * c' * W + 2 : ℝ) ≤ E := by exact_mod_cast E2
  have w926895 : (2 : ℝ) ≤ E := le_trans (by simp; positivity) w209888
  have w465394 : (0 : ℝ) < E := by linarith
  have nn : ∀ v, 0 ≤ w770535 D y v := fun v => (w915505 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  have om : ∀ (A) (a : ℝ) v, N A ≤ a → w770535 D y (A *ᵥ v) ≤ a ^ 2 * w770535 D y v := fun A a v l =>
    (hN.op A v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN.nn A) l 2) (nn v))
  obtain ⟨κ, hκ⟩ : ∃ κ : w744754 D → ℝ, ∀ g, κ g = max 0 (1 - E * N (g.1 - 1)) := ⟨_, fun _ => rfl⟩
  have w456038 : Continuous κ := funext hκ ▸ continuous_const.max (continuous_const.sub (continuous_const.mul
    (hN.w130284.comp (continuous_subtype_val.sub continuous_const))))
  have w475049 : ∀ g, κ g ≠ 0 → N (g.1 - 1) < 1 / E := fun g n => (lt_div_iff₀' w465394).2 (by_contra fun l =>
    n ((hκ g).trans (max_eq_left (by linarith))))
  have w303567 : ∀ g, 0 ≤ κ g ∧ κ g ≤ 1 := fun g => hκ g ▸ ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hN.nn (g.1 - 1)])⟩
  have w450000 : κ 1 ≠ 0 := by rw [hκ, show (1 : w744754 D).1 - 1 = 0 from sub_self _, hN.z]; simp
  have w824431 : HasCompactSupport κ := .intro ((gp.out D).1.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((gp.out D).2.2.2.2 y hy).1 ((1 / E) ^ 2 * w770535 D y y))) fun g n => by_contra fun z => n ⟨g.2, by
      simpa only [sub_mulVec, one_mulVec, v974390] using om _ _ y (w475049 g z).le⟩
  have w353047 : ∀ (g w x : w744754 D) v, κ x ≠ 0 → κ (g⁻¹ * w * x) ≠ 0 → w770535 D (g.1 *ᵥ y) ((w.1 - g.1) *ᵥ v) ≤ (4 / E) ^ 2 * w770535 D y v :=
    fun g w x v a b => by
    rw [show w.1 - g.1 = g.1 * ((g⁻¹ * w).1 - 1) by
      rw [mul_sub, mul_one]; exact congrArg (·.1 - g.1) (mul_inv_cancel_left g w).symm, ← mulVec_mulVec, w610732, div_eq_mul_one_div]
    exact om _ _ v (hN.w305471 (one_div_le_one_div_of_le two_pos w926895) (w475049 x a) (w475049 _ b))
  have fr : ∀ g : w744754 D, g = 1 ∨ g = h → ∀ γ ∈ w828627 D 3, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1 := by
    rintro g e w ⟨γ, m, hw⟩ x a b
    by_contra n
    have l := w398810 (g.1 *ᵥ y) (by rcases e with rfl | rfl; exacts [.inl (one_mulVec y), .inr rfl]) γ m fun e =>
      n (Subtype.ext (hw.trans ((congrArg (w656176 ℝ) e).trans w533388)))
    rw [mul_assoc g⁻¹] at b
    have u := w353047 g (w * g) x y a b
    rw [sub_mulVec, show (w * g).1 *ᵥ y = v089970 γ (g.1 *ᵥ y) from (mulVec_mulVec y w.1 g.1).symm.trans (congrArg (· *ᵥ g.1 *ᵥ y) hw)] at u
    replace l := l.trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left w223984 (sq_nonneg _))) (Nat.cast_nonneg W))
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at l
    nlinarith
  have : DiscreteTopology (w828627 D 3) := discreteTopology_of_isOpen_singleton_one (by
    rw [show ({1} : Set (w828627 D 3)) = {γ | κ γ.1 ≠ 0} from Set.ext fun γ => ⟨fun e : γ = 1 => e ▸ w450000, fun e =>
      Subtype.ext (fr 1 (.inl rfl) γ γ.2 1 w450000 (by simpa using e))⟩]
    exact isOpen_ne_fun (w456038.comp continuous_subtype_val) continuous_const)
  obtain ⟨F, fd, w704305⟩ := w115434 Measure.haar hu hy v1 v2 v3
  replace w704305 := w704305.trans (mul_le_mul_left (v205952 Measure.haar hN (U := {g | 1 / 2 ≤ κ g}) (M := 2 * D.n ^ 4 * R * E + 1) (Nat.succ_pos _) op
    fun g l => (hκ g).ge.trans' (le_max_of_le_right (by
      rw [← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ (by positivity)] at l
      push_cast at l
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * D.n ^ 4 * R * E + 1 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left l w465394.le]))) _)
  generalize ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n = K at hj w704305
  have fin : K * Measure.haar {g | 1 / 2 ≤ κ g} * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ((measure_mono fun g (a : _ ≤ _) =>
    subset_tsupport κ (one_half_pos.trans_le a).ne').trans_lt w824431.isCompact.measure_lt_top).ne) (by simp)
  obtain ⟨Q, k, e, w087246, w105579, w358612, w862949⟩ := rep _ Measure.haar (w828627 D 3) (w811365 D r) (fun j => w828627 D (3 * r ^ j)) F κ (w502688 dvd_rfl) rfl
    (fun i j l g m => m.imp fun γ => And.imp_left fun a => w912113 (mul_dvd_mul_left 3 (pow_dvd_pow r l)) a) (w882680 (by omega) hu) fd
    (w704305.trans_lt fin.lt_top) w456038 w824431 w303567
  have := w361913 (w828627 D 3)
  have w042989 : 0 < Measure.haar.real F := ENNReal.toReal_pos (fd.measure_ne_zero (NeZero.ne _)) (w704305.trans_lt fin.lt_top).ne
  have s1 : 1 ≤ 2 * K * V * ⟪k 1, e⟫ := le_of_mul_le_mul_right (by
    have a := ENNReal.toReal_mono fin w704305
    have b := mul_meas_ge_le_integral_of_nonneg (μ := Measure.haar) (.of_forall fun g => (w303567 g).1)
      (w456038.integrable_of_hasCompactSupport w824431) (1 / 2)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at a
    rw [mul_assoc, (w862949 1).2.1]
    nlinarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ K * V by positivity)]) w042989
  obtain ⟨a, a1, a2, a3⟩ := w206802 hu
  obtain ⟨δ, g, d1, d2⟩ := w392675 tau w283685 w110666 sp w256766 T n1 w570428 w074350 a a2 Q (by simpa only [a3] using w087246) w105579 w358612 (u := k 1) (v := k h) (j := j)
    (fun w j f d => ((w862949 1).2.2.2 h).2 w j (by simpa only [a3] using f) (Subtype.dense_iff.2 (d.trans (closure_mono (by
      rintro _ ⟨_, ⟨δ, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨δ, m, rfl⟩, (a1 δ).symm⟩))))) (by
      have w747348 := (w862949 1).2.2.1 (fr 1 (.inl rfl))
      have w583709 := (w862949 h).2.2.1 (fr h (.inr rfl))
      rw [mul_right_cancel₀ w042989.ne' ((w862949 h).2.1.trans (w862949 1).2.1.symm)] at w583709
      have w462446 : (2 * K * V : ℝ) < 2 ^ j := by exact_mod_cast hj
      have w810668 : 0 < ⟪k 1, e⟫ := pos_of_mul_pos_right (one_pos.trans_le s1) (by positivity)
      nlinarith [sq_nonneg (‖k 1‖ - ‖k h‖), mul_lt_mul_of_pos_right w462446 (mul_pos w810668 w810668), mul_le_mul_of_nonneg_right s1 w810668.le])
  obtain ⟨γ, m, γ', m', x, x1, w838305⟩ := ((w862949 1).2.2.2 h).1 δ d1
  have z : ∀ ε : w811365 D r, ε.1 ∈ w828627 D 3 → ‖v083616 ℚ_[r] (a ε)‖ ≤ 1 := fun ε m => ((a3 3 ε).1 m).elim fun γ e => by
    rw [← e.2, show v083616 ℚ_[r] (w277309 γ) = v930430 ℚ_[r] γ.1 from w743660 _]; exact nz _
  obtain ⟨ε, rfl⟩ : ∃ ε : w811365 D r, ε.1 = γ := ⟨⟨γ, w502688 dvd_rfl m⟩, rfl⟩
  obtain ⟨ε', rfl⟩ : ∃ ε : w811365 D r, ε.1 = γ' := ⟨⟨γ', w502688 dvd_rfl m'⟩, rfl⟩
  refine ⟨a (ε' * δ * ε), (a2 _).2 ⟨_, rfl⟩, g, d2.1, ?_, fun v => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact (w962180 (z ε m) _).trans ((w110838 (z ε' m') _).trans ((norm_le_insert' _ g).trans (add_le_add_right d2.2.le _)))
  rw [show w093127 (a (ε' * δ * ε)) = _ from a1 _]
  exact w353047 h _ x v x1 (by rwa [mul_one] at w838305)

theorem w552296 (w595371 : w738794) (gp : v508713) (num : w181703) (w991054 : w264673) (w857745 : w569026.w260610) (tr : w975152) (w357546 : w584338) (w293067 : w810138.w883958) (w079641 : w810138.v972529) (w283685 : v692238)
    (w110666 : w416950) (w907786 : w329354) : w158966 := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, w524655, w253539⟩ := cut.w996675
  obtain ⟨r, hr, w256766, Z₀, T₀⟩ := w184938 w524655
  obtain ⟨w915672, w910061⟩ := w804682 T₀
  obtain ⟨d, w456816⟩ := w717044 num tr w357546 s₀ w253539 n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, w991054⟩ := w991054 n
  obtain ⟨w905775, w907786⟩ := w907786 n
  have := Fact.mk gp
  have k := w810138.w250134.w036596.w497977.const
  have i := w810138.w250134.w036596.w497977.v011996
  have pE := (((k (16 * c1)).mul (w831684 c2 (i.add ((k 2).mul (w831684 2 ((k d).mul i)))))).add (k 2)).add ((k 16).mul i)
  obtain ⟨c, hc⟩ := (((w831684 (w915672 * 4) ((k 4).mul (((k 2).mul (w831684 n (w831684 n (((k 2).mul ((((k (2 * n ^ 4 * (1 + w905775) ^ c1)).mul pE).add
    (k 1)).mul (k ((1 + w905775) ^ c1)))).add (k 1))))).mul (w831684 w905775 i)))).mul (w831684 w915672 i)).add (k 1)).mul (k r)
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh w420966 => ?_⟩
  obtain ⟨Z', ν, T, n1, w570428, w074350, w809400⟩ := w910061 D ι X b
  replace w456816 := w456816 D ι X sp le b
  replace w991054 := w991054 D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := w907786 D X le sp b.2.2.2.2.1
  have hu := fun α => w326063 (r := r) (α := α) (by omega) fun α q => w857745 D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize w039537 ι y₀ = y at w456816 w420966 ⊢
  have hy := w456816.1
  have nn : ∀ v, 0 ≤ w770535 D y v := fun v => (w915505 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  dsimp only at hc
  generalize hW : (X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + w905775) ^ c1 * E + 1) * (1 + w905775) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ w905775 = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, v974390 D x' x ≤ w905775 ^ 2 → ∀ v, 0 ≤ w770535 D x' v → w770535 D x v ≤ ((1 + w905775) ^ c1 : ℕ) ^ 2 * w770535 D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg w905775, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have w398810 : ∀ (Z' : ℕ) x, w739545 D Z' x → X + Z' + 2 ≤ X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2 → ∀ γ ∈ D.w499190 3, γ ≠ 1 →
      1 ≤ W * v974390 D x (v089970 γ x) := fun Z' x a l γ m n => (((w991054 Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((w915505 a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, w560602⟩ := w019375 (w232697 w293067 w079641) w283685 w110666 sp w256766 T n1 w570428 w074350 hu hy ⟨h, hh⟩ (c := w905775) (V := (X + Z + 2) ^ w905775)
    (R := (1 + w905775) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (v905798 g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((w595371 D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [w610732] at this
        exact this (nn v)
      exact (w399875.w497977.w366369 (v905798 g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ w398810 _ y w456816 (by
      have : 2 * (d * X) ^ 2 ≤ 2 * (d * (X + Z + 2)) ^ 2 := by gcongr; omega
      omega)) fun e => e ▸ w398810 Z _ w420966 (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨w998394 a1, hu α a1, (w142815 a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ w915672) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ w915672 ≤ (4 * Y) ^ (w915672 * 4) * (X + Z + 2) ^ w915672 := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((w809400 g _ a2).trans (by exact_mod_cast this)) 1
  have w926895 : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have w752523 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (w560602 v) w752523).trans (mul_assoc _ _ (w770535 D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith

end w581521.w926680.M
