module

public import P.M05019
import P.M80471
import P.M71475
import P.M64312
import P.M34049
import P.M46911
import P.M10057
import P.M26407
import P.M70893
import P.M17797
import P.M68071
import P.M44795
import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w114285

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

section w626514

theorem w388231 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {L : ℝ}
    (hL : ∀ i, Real.log (Q i) ≤ L) :
    Real.log (Fintype.card (w231710 (κ := κ) Q)) ≤ (κ * (m + 1) : ℕ) * L := by
  have hpos : ∀ α : w536022 κ m, (Q α.2 : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α.2)
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod fun α _ => hpos α]
  calc ∑ α : w536022 κ m, Real.log (Q α.2) ≤ ∑ _α : w536022 κ m, L := Finset.sum_le_sum fun α _ => hL α.2
    _ = (κ * (m + 1) : ℕ) * L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [w536022, Fintype.card_prod, Fintype.card_fin]

theorem w227359 (sc : w816080) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 270 / sc.T ≤ w648824.v670591 sc 3 := by
  have w102513 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w102513
  clear hT
  set u := sc.T ^ ((1 : ℝ) / 27) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos w404670 _
  have w111190 : u ^ 27 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w032394 : w648824.v670591 sc 3 = u⁻¹ := by
    unfold w648824.v670591
    rw [hu, ← Real.rpow_neg w404670.le]
    norm_num
  have hu2 : 2 ≤ u := by
    by_contra h
    push_neg at h
    have h1 : u ^ 27 < 2 ^ 27 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    have h2 : (2 : ℝ) ^ 27 < 10 ^ 9 := by norm_num
    linarith
  have w492433 : (2 : ℝ) ^ 26 ≤ u ^ 26 := pow_le_pow_left₀ (by norm_num) hu2 26
  have hk : u⁻¹ * u ^ 27 = u ^ 26 := by
    field_simp
  rw [w032394, ← w111190, div_le_iff₀ (by positivity), hk]
  linarith

theorem w531273 {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (hQ : w518834 K Q) :
    w518834 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hQ i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem w764315 {T θ : ℝ} (hT : 100 ≤ T) (w965683 : 0 ≤ θ) (w437934 : θ ≤ 5 * T) :
    0 < 1 / T ^ 2 ∧ 1 / T ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / T ^ 2 ≤ 1 / T ∧ θ * (1 / T ^ 2) ≤ 5 / T ∧
      θ * (20 * T * (1 + Real.log (T / (1 / T ^ 2)))) ≤ 400 * T ^ 3 ∧
      0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ∧ θ * (2000 * (T + 1)) ≤ 20000 * T ^ 2 := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w944431 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have w694113 : T / (1 / T ^ 2) = T ^ 3 := by field_simp
  have w154330 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos w404670).trans (by linarith)
  have w565757 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hRs : 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ≤ 80 * T ^ 2 := by
    rw [w694113, Real.log_pow]
    push_cast
    nlinarith
  have w406622 : 0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) := by
    rw [w694113, Real.log_pow]
    push_cast
    positivity
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) w944431,
    one_div_le_one_div_of_le w404670 (by nlinarith), ?_, ?_, w406622, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) w404670]
    nlinarith
  · have := mul_le_mul w437934 hRs w406622 (by linarith)
    nlinarith
  · have := mul_le_mul w437934 (show 2000 * (T + 1) ≤ 4000 * T by linarith) (by positivity) (by linarith)
    nlinarith

theorem w217996 {T G w466090 w069716 : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (w656272 : w466090 ≤ 400 * T ^ 3) (w136996 : 0 ≤ w466090)
    (w793849 : w069716 ≤ 20000 * T ^ 2) :
    100 ≤ G ^ 30 ∧ 1 / G ^ 30 ≤ 1 / T ^ 2 ∧ G ^ 10 ≤ G ^ 30 ∧ w466090 ≤ G ^ 30 ∧ w069716 ≤ G ^ 30 ∧
      G ^ 10 + w466090 + 1 / T ^ 2 ≤ G ^ 30 ∧
      G ^ 10 + w069716 + 10 ^ 4 * (G ^ 10 + w466090 + 1) * Real.log (G ^ 30) ≤ G ^ 30 ∧
      0 < ⌈G ^ 26⌉₊ ∧ (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 ∧
      2 * (G ^ 10 + w466090 + 1 / T ^ 2) / Real.sqrt (⌈G ^ 26⌉₊ : ℝ) ≤ 4 / T ∧
      2 * (G ^ 10 + w466090 + 1 / T ^ 2) / Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) ≤ 4 / T := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w736210 : (0 : ℝ) < G := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w005050 : (100 : ℝ) ≤ G := by linarith
  have w828013 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ w404670.le w743664 3
  have w914280 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
  have w626430 : (10 : ℝ) ^ 6 ≤ G ^ 3 :=
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) w005050 3
  have w688451 : (10 : ℝ) ^ 4 ≤ G ^ 2 :=
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) w005050 2
  have w833019 : 10 ^ 6 * G ^ 3 ≤ G ^ 10 :=
    calc 10 ^ 6 * G ^ 3 ≤ G ^ 7 * G ^ 3 :=
          mul_le_mul_of_nonneg_right (w626430.trans (pow_le_pow_right₀ w417284 (by norm_num))) (by positivity)
      _ = G ^ 10 := by ring
  have w415896 : G ^ 10 ≤ G ^ 30 := pow_le_pow_right₀ w417284 (by norm_num)
  have w782448 : G ^ 15 ≤ G ^ 30 := pow_le_pow_right₀ w417284 (by norm_num)
  have hδ : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have w286941 : G ^ 10 + w466090 + 1 / T ^ 2 ≤ 2 * G ^ 10 := by nlinarith
  have w119071 : 2 * G ^ 10 ≤ G ^ 30 :=
    calc 2 * G ^ 10 ≤ G ^ 20 * G ^ 10 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w005050 20))
            (by positivity)
      _ = G ^ 30 := by ring
  have w129078 : w069716 ≤ G ^ 10 := by
    have : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ w417284 (by norm_num)
    nlinarith
  have w702144 : Real.log (G ^ 30) ≤ 30 * G := by
    rw [Real.log_pow]; push_cast
    nlinarith [Real.log_le_sub_one_of_pos w736210]
  have w060092 : 0 ≤ Real.log (G ^ 30) := Real.log_nonneg (one_le_pow₀ w417284)
  have w955620 : G ^ 10 + w069716 + 10 ^ 4 * (G ^ 10 + w466090 + 1) * Real.log (G ^ 30) ≤ G ^ 30 := by
    have h1 : G ^ 10 + w466090 + 1 ≤ 2 * G ^ 10 := by nlinarith
    have h2 : 10 ^ 4 * (G ^ 10 + w466090 + 1) * Real.log (G ^ 30) ≤ 10 ^ 4 * (2 * G ^ 10) * (30 * G) :=
      mul_le_mul (by linarith) w702144 w060092 (by positivity)
    have h3 : 10 ^ 4 * (2 * G ^ 10) * (30 * G) ≤ G ^ 14 :=
      calc 10 ^ 4 * (2 * G ^ 10) * (30 * G) = 6 * 10 ^ 5 * (G * G ^ 10) := by ring
        _ ≤ G ^ 3 * (G * G ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 14 := by ring
    have h5 : 2 * G ^ 10 ≤ G ^ 14 :=
      calc 2 * G ^ 10 ≤ G ^ 4 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w005050 4))
              (by positivity)
        _ = G ^ 14 := by ring
    have w911673 : 2 * G ^ 14 ≤ G ^ 15 :=
      calc 2 * G ^ 14 ≤ G * G ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 15 := by ring
    linarith
  have w657673 : G ^ 26 ≤ (⌈G ^ 26⌉₊ : ℝ) := Nat.le_ceil _
  have w595136 : 0 < ⌈G ^ 26⌉₊ := by
    have : (0 : ℝ) < ⌈G ^ 26⌉₊ := lt_of_lt_of_le (by positivity) w657673
    exact_mod_cast this
  have w790653 : (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 26 by positivity)
    have h2 : G ^ 26 + 1 ≤ G ^ 30 :=
      calc G ^ 26 + 1 ≤ G ^ 26 + G ^ 26 := by linarith [one_le_pow₀ (n := 26) w417284]
        _ = 2 * G ^ 26 := by ring
        _ ≤ G ^ 4 * G ^ 26 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w005050 4))
            (by positivity)
        _ = G ^ 30 := by ring
    linarith
  have w032856 : (G ^ 12) ^ 2 ≤ (⌈G ^ 26⌉₊ : ℝ) * (1 / 32) := by
    have e : G ^ 26 * (1 / 32) = G ^ 2 / 32 * (G ^ 12) ^ 2 := by ring
    have h1 : (G ^ 12) ^ 2 ≤ G ^ 26 * (1 / 32) := by
      rw [e]
      have : (1 : ℝ) ≤ G ^ 2 / 32 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos w736210 12]
    nlinarith
  have w886000 : G ^ 12 ≤ Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) := by
    rw [← Real.sqrt_sq (pow_pos w736210 12).le]; exact Real.sqrt_le_sqrt w032856
  have w896916 : G ^ 12 ≤ Real.sqrt (⌈G ^ 26⌉₊ : ℝ) :=
    w886000.trans (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌈G ^ 26⌉₊]))
  have hq : ∀ q : ℝ, G ^ 12 ≤ q → 2 * (G ^ 10 + w466090 + 1 / T ^ 2) / q ≤ 4 / T := by
    intro q hq
    have w190203 : 0 < q := lt_of_lt_of_le (by positivity) hq
    rw [div_le_div_iff₀ w190203 w404670]
    have h1 : T * G ^ 10 ≤ G ^ 12 :=
      calc T * G ^ 10 ≤ G ^ 2 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = G ^ 12 := by ring
    have h2 : 2 * (G ^ 10 + w466090 + 1 / T ^ 2) * T ≤ 4 * G ^ 12 := by nlinarith
    nlinarith
  exact ⟨by nlinarith, one_div_le_one_div_of_le (by positivity) (w914280.trans (pow_le_pow_right₀ w417284 (by norm_num))),
    w415896, by nlinarith, by linarith, w286941.trans w119071, w955620, w595136, w790653, hq _ w896916, hq _ w886000⟩

end w626514

section w153203

variable {K : Type} [Field K] {W : w058570 K} (c : Core W)

theorem w180428 {Γ : Type} {X : w131897 → Γ} {w760178 : w036615} (hB : w760178.Is X) (θ : ℝ≥0) {q : w142571 v642603} (hq : q.v818032)
    (hneg : w760178.v480196 c.W' = c.W'.F q) {a μ μ' ρ σ : W.M.F} (ha : v050344 X a) {δ₁ e δ δ₂ : ℝ}
    (h1 : dist μ (ρ ⊞₂ θ • σ) ≤ δ₁) (h2 : dist ρ a ≤ e) (h3 : dist σ (W.F q) ≤ δ)
    (h4 : ∀ z : c.W'.M.F, dist μ' (c.v133105 (w831599 X z)) ≤ dist μ (c.v133105 z) + δ₂)
    (y : c.W'.M.F) (hy : w406324 y) :
    dist μ' (c.v133105 (v036057 c.W' θ y)) ≤ 3 * dist a (c.v133105 y) + (δ₁ + e + θ * δ + δ₂) := by
  have hloc : Loc X := hB.v807956
  set y' := w831599 X y with hy'
  have w774790 : v050344 X y' := w565168.w348128 X y
  have w461181 : c.v133105 y' = w831599 X (c.v133105 y) := w883580.w857538 c hloc y
  have hda : dist a (c.v133105 y') ≤ dist a (c.v133105 y) := by
    have hl := (v767560.w576907 ((w140289 X).1.w014900 (w140289 X).2)).dist_le_mul a (c.v133105 y)
    have hpa : w831599 X a = a := w565168.w606451 ha
    rw [w461181]
    calc dist a (w831599 X (c.v133105 y)) = dist (w831599 X a) (w831599 X (c.v133105 y)) := by rw [hpa]
      _ ≤ dist a (c.v133105 y) := by simpa [w831599] using hl
  have w315725 : dist y' y ≤ 2 * dist a (c.v133105 y) := by
    rw [← c.w188693.dist_eq]
    have := dist_triangle (c.v133105 y') a (c.v133105 y)
    rw [dist_comm (c.v133105 y') a] at this
    linarith
  have w889936 : v036057 c.W' θ y' = w831599 X (y' ⊞₂ θ • c.W'.F q) := by
    rw [w705388 hB w774790 θ, hneg]
  have hz : c.v133105 (y' ⊞₂ θ • c.W'.F q) = c.v133105 y' ⊞₂ θ • W.F q := by
    rw [c.w046540, c.w460046]
    congr 2
    exact c.F q hq
  have hμ : dist μ (c.v133105 (y' ⊞₂ θ • c.W'.F q)) ≤ δ₁ + (e + dist a (c.v133105 y) + θ * δ) := by
    rw [hz]
    have hb := w903466.w933315 ρ (θ • σ) (c.v133105 y') (θ • W.F q)
    rw [w903466.v039638] at hb
    have hρ := dist_triangle ρ a (c.v133105 y')
    have hθ := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg θ)
    linarith [dist_triangle μ (ρ ⊞₂ θ • σ) (c.v133105 y' ⊞₂ θ • W.F q)]
  have w424931 := h4 (y' ⊞₂ θ • c.W'.F q)
  rw [← w889936] at w424931
  have hlip : dist (v036057 c.W' θ y') (v036057 c.W' θ y) ≤ dist y' y := w538842 (v050344.w982659 w774790 hloc) hy θ
  rw [← c.w188693.dist_eq] at hlip
  have w579870 : 0 ≤ dist a (c.v133105 y) := dist_nonneg
  linarith [dist_triangle μ' (c.v133105 (v036057 c.W' θ y')) (c.v133105 (v036057 c.W' θ y))]

end w153203

section w178017

set_option maxHeartbeats 800000 in
theorem w280358 (w : w883580.w178017) (ω : v052466) {Γ : Type} [Fintype Γ] {X : w131897 → Γ} (hX : w369767 X)
    {x : w.A.M.F} (hx : v050344 X x) {T G : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (hΛ : G ^ 4200 ≤ ω.Λ)
    (hcard : Real.log (Fintype.card Γ) ≤ T ^ 2) {r₀ : w.A.M.F} (hr₀ : IsRat w.d r₀ (G ^ 10) (G ^ 10))
    (w119705 : dist r₀ x ≤ 100 / T) (θ : ℝ≥0) (w437934 : (θ : ℝ) ≤ 5 * T) :
    ω.w953472 (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, w406324 y →
      dist (w.A.w420401 P (v036057 w.A.tow058570 θ x)) ((w.core P).v133105 (v036057 (w.core P).W' θ y)) ≤
        3 * dist (w.A.w420401 P x) ((w.core P).v133105 y) + 270 / T := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w736210 : (0 : ℝ) < G := by linarith
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w965683 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hind : w080701.Indep X (fun _ : w131897 => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [w063112.w147101 (A := fun ω => (fun _ : w131897 => ()) ω = z) (fun _ => Subsingleton.elim _ _),
      mul_one]
    exact w063112.w262259 (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨w760178, w421561, -⟩ := w369767.w503276 hX hind
  have w243587 : ((w142571.w747705 ⊤ w760178.I).move w760178.g.1).v818032 := (w497121 w760178.I).move w760178.g.2
  have w554136 : ∀ {K' : Type} [Field K'] (W : w058570 K'),
      w760178.v480196 W = W.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1) := by
    intro K' _ W
    rw [w036615.v480196, w457746]
    exact w515599 w760178.g (w497121 w760178.I)
  have w469651 : v036057 w.A.tow058570 θ x =
      w831599 X (x ⊞₂ θ • w.A.tow058570.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1)) := by
    rw [w705388 w421561 hx θ, w554136]
  have w484146 : w225675 (w851296 w.A.tow058570 X) ≤ T := by
    have h2 : w225675 (w851296 w.A.tow058570 X) ^ 2 ≤ T ^ 2 := by
      rw [w761826 hX.1, w369767.H hX]; exact hcard
    nlinarith [w603083 (w851296 w.A.tow058570 X)]
  have hnN : w225675 (w760178.v480196 w.A.tow058570) = w225675 (w851296 w.A.tow058570 X) := by
    have ho : w760178.top w.A.tow058570 ⊞₂ w760178.v480196 w.A.tow058570 = 0 := w036615.w224517 (W := w.A.tow058570) w760178
    have e := w809199 (w760178.top w.A.tow058570) (w760178.v480196 w.A.tow058570)
    rw [ho] at e
    have e2 := w809199 (0 : w.A.M.F) (w760178.top w.A.tow058570)
    rw [w305512] at e2
    rw [← e, dist_comm, e2, w036615.Is.top w421561]
  obtain ⟨w522544, hδ1, w903400, w801081, w656272, w406622, w793849⟩ := w764315 hT w965683 w437934
  obtain ⟨s, hs, w361782, hsP⟩ := w525120 w.w727006 w243587 (σ := T) (by linarith) w522544 (by linarith)
    (by rw [← w554136, hnN]; exact w484146)
  have hθs := IsRat.smul w.w727006 hs θ
  obtain ⟨w088852, w749463, w415896, w349509, w150611, w906009, w955620, w595136, w790653, w094685, w423175⟩ :=
    w217996 hT w743664 w656272 (mul_nonneg w965683 w406622) w793849
  have w142391 : (G ^ 30) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ w417284 (by norm_num)).trans hΛ
  have w716856 : (G ^ 30) ^ 140 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ w417284 (by norm_num)).trans hΛ
  obtain ⟨u, hu, hud, w450696⟩ := w429240 w.w727006 ω w088852 w749463 (by linarith) w415896 w349509 w415896 w150611 w142391 hr₀ hθs
  obtain ⟨u', hu', w173378, w284684⟩ := w.w260139 ω w088852 w749463 (by linarith) w906009 w955620 hX.1 hu
    w595136 w790653 (σ := 1 / 32) (by norm_num) (by norm_num) w716856
  refine v052466.w953472.mono ω (v052466.w953472.v873474 ω w450696 w284684) (by linarith) fun P _ hP => ?_
  obtain ⟨⟨hb1, -⟩, w800729⟩ := hP
  intro y hy
  have hw : dist (v036057 w.A.tow058570 θ x) u' ≤ 100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := by
    rw [w469651]
    have hl := (v767560.w576907 ((w140289 X).1.w014900 (w140289 X).2)).dist_le_mul
      (x ⊞₂ θ • w.A.tow058570.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1)) u
    have hl' : dist (w831599 X (x ⊞₂ θ • w.A.tow058570.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1))) (w831599 X u) ≤
        dist (x ⊞₂ θ • w.A.tow058570.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1)) u := by simpa [w831599] using hl
    have hb := w903466.w933315 x (θ • w.A.tow058570.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1)) r₀ (θ • s)
    rw [w903466.v039638] at hb
    have hs' : dist (w.A.tow058570.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1)) s ≤ (1 / T ^ 2) := by
      rw [dist_comm]; exact w361782
    have w726896 := mul_le_mul_of_nonneg_left hs' w965683
    have t1 := dist_triangle (x ⊞₂ θ • w.A.tow058570.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1)) (r₀ ⊞₂ θ • s) u
    have t2 := dist_triangle (w831599 X (x ⊞₂ θ • w.A.tow058570.F ((w142571.w747705 ⊤ w760178.I).move w760178.g.1))) (w831599 X u) u'
    rw [dist_comm r₀ x] at w119705
    rw [dist_comm (r₀ ⊞₂ θ • s) u, dist_comm (w831599 X u) u'] at *
    linarith
  have w418967 : dist (w.A.w420401 P (v036057 w.A.tow058570 θ x)) (w.A.w420401 P u') ≤
      100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := (w586893 P _ _).trans hw
  have ha : v050344 X (w.A.w420401 P x) := by
    intro g hg
    rw [← w484024, hx g hg]
  have h1 : dist (w.A.w420401 P u) (w.A.w420401 P r₀ ⊞₂ θ • w.A.w420401 P s) ≤ (1 / T ^ 2) := by
    rw [← v746865.w817772]; exact hb1
  have h2 : dist (w.A.w420401 P r₀) (w.A.w420401 P x) ≤ 100 / T := (w586893 P r₀ x).trans w119705
  have hc := w180428 (w.core P) w421561 θ w243587 (w554136 _) ha h1 h2 (hsP P) w800729 y hy
  have hTi : 0 ≤ 1 / T := by positivity
  have w632190 : 100 / T = 100 * (1 / T) := by ring
  have w819740 : 270 / T = 270 * (1 / T) := by ring
  have w662539 : 4 / T = 4 * (1 / T) := by ring
  have w003771 : 5 / T = 5 * (1 / T) := by ring
  linarith [dist_triangle (w.A.w420401 P (v036057 w.A.tow058570 θ x)) (w.A.w420401 P u')
    ((w.core P).v133105 (v036057 (w.core P).W' θ y))]

end w178017

theorem w033258 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : w816080, w579524 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], w518834 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : w131897 → w231710 (κ := κ) Q', w369767 B →
      sc.ω.w953472 (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, w406324 y →
        dist (w.A.w420401 P ((w453656 (κ := κ) ϖ R' K).Y B)) ((w.core P).v133105 (v036057 (w.core P).W' (5 * m) y)) ≤
          3 * dist (w.A.w420401 P ((w966174 ϖ R' fun v => w117314 (κ := κ) K v).Y B)) ((w.core P).v133105 y) + w648824.v670591 sc 3 := by
  obtain ⟨c₁, hc₁⟩ := w920300.Filter.w658928.w715412
  refine ⟨0, c₁ + 4300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS R' hR1 w043364 sc' w745764 hω hT hG hn Q' _ hQ w119461 K B hB
  have w244091 : 270 / sc.T ≤ w648824.v670591 sc 3 := w227359 sc hE.w350050.1
  have hΛ : sc.G ^ (c₁ + 4300) ≤ sc.ω.Λ := hE.w659948
  have hΘ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w394628 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.w340158).trans hS.r_le
  have w731313 : ∀ k, k ≤ c₁ + 4300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ w650868 hk).trans hS.w241964
  obtain ⟨⟨⟨-, -⟩, -, w491383, w874779, -⟩, -, -, -⟩ := id hE
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w236722 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 4300) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := w236722.trans w874779
  have w185869 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) w491383
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ w202795).trans hS.w242219
    exact mul_le_mul_of_nonneg_right this g.w890138.le
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138.le; positivity)
  have w070453 : sc'.T ≤ ϖ := by
    rw [hT, hS.w631386]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have w263270 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.w631386]
    have w814361 : 0 ≤ g.β := g.w751549.le
    nlinarith
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w134156 : Θ ^ 3 ≤ sc.T := w731313 3 (by omega)
  have w459353 : (m : ℝ) ≤ sc.T := by nlinarith [pow_le_pow_right₀ w650868 (show 1 ≤ 3 by omega)]
  have hx := (hc₁ w sc' g (w745764.mono (by omega)) Θ hΘ (by rw [hT]; exact w731313 c₁ (by omega)) κ m hS.w562341
    w394628 hS.w823281 ϖ R' w070453 w263270 (by rw [hG]; exact hR1) (by rw [hG]; exact w043364) Q'
    (by rw [hT]; exact w531273 (pow_le_pow_right₀ w320978 (by omega)) hQ) (by rw [hT]; exact w119461)
    _ K B hB).1
  clear hc₁
  rw [hG, hT] at hx
  obtain ⟨r₀, hr₀, w119705⟩ := hx
  have hfix := (w966174 ϖ R' fun v => w117314 (κ := κ) K v).fix B hB
  have hcard : Real.log (Fintype.card (w231710 (κ := κ) Q')) ≤ sc.T ^ 2 := by
    refine (w388231 (κ := κ) (L := sc.T) Q' fun i => (w119461 i).trans ?_).trans ?_
    · exact (half_le_self (by positivity)).trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
    · push_cast
      have hκ : (κ : ℝ) ≤ Θ := hS.w823281
      have : (κ : ℝ) * (m + 1) ≤ sc.T := by
        have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
        have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 :=
          calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
            _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
            _ = Θ ^ 3 := by ring
        linarith
      nlinarith
  have w827815 : sc.G ^ 4200 ≤ sc.ω.Λ := (pow_le_pow_right₀ w417284 (by omega)).trans hΛ
  have w437934 : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ 5 * sc.T := by push_cast; linarith
  have w359813 := w280358 w sc.ω hB hfix w879478 w743664 w827815 hcard hr₀ w119705 (5 * (m : ℝ≥0)) w437934
  refine v052466.w953472.mono _ w359813 le_rfl fun P _ hP y hy => ?_
  have h := hP y hy
  have hxi : (w453656 (κ := κ) ϖ R' K).Y B =
      v036057 w.A.tow058570 (5 * (m : ℝ≥0)) ((w966174 ϖ R' fun v => w117314 (κ := κ) K v).Y B) := rfl
  rw [hxi]
  linarith

end w920300.Filter.w114285
