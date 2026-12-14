module

public import P.M82466
import P.M50206

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w362699
open w919496 w775528
variable {K : Type} [Field K] {Λ : w143928 K} {M : w322504.{0} K}

theorem w920938 (Λ : w143928 K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [w143928.Q, pow_succ']

theorem w430032 (Λ : w143928 K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.w955518 f

theorem v121621 (s : OnePoint K) : (w004295 s).det ≠ 0 := by rw [w554659]; exact one_ne_zero

theorem w032411 (𝔟 : w657597 M) (f : ℕ) : (𝔟.pull Λ).v201174 / Λ.Q (f + 1) = 𝔟.v201174 / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.w101167 Λ).2.2, w920938, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem w735274 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).w407179 Λ (f + 1) s z = 𝔟.w407179 Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [w657597.w407179, w657597.w407179, w920938, mul_smul, w657597.w932965, w143928.w887152, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem v768555 {f g : ℕ} {𝔟 : w657597 M} (h : 𝔟.w015542) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.v201174 / Λ.Q g = 𝔟.v201174 / Λ.Q f ∧ ∀ s z, 𝔠.w407179 Λ g s z = 𝔟.w407179 Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (w927745 _ hc).trans e, (w032411 𝔠 _).trans deg,
      fun s z => (w735274 𝔠 _ s z).trans (con s z)⟩

theorem w752718 {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} (h : 𝔟.w015542) {ε : ℝ} :
    w623087 Λ x.1 f 𝔟 ε ↔ v560712 x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (w898529 x (gen Λ f 𝔟 h) ε).symm

theorem w082076 (S : M.Sub Unit) : w220534 Λ S = gen Λ 0 (w657597.const S) (w657597.w079396 S).1 :=
  w775528.ext fun _ => (w657597.w166962 S _).symm

def w140377 (x : w775528 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : w657597 M) (_ : w623087 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.v201174 / Λ.Q f)

omit [Infinite K] in
theorem w620601 (x : w775528 Λ M) : v201174 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), w140377 x ε := rfl

theorem w904994 {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} {h : 𝔟.w015542} {ε : ℝ} (w305471 : v560712 x (gen Λ f 𝔟 h) ≤ ε) :
    w140377 x ε ≤ ENNReal.ofReal (𝔟.v201174 / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((w752718 h).2 w305471) le_rfl))

theorem w107534 (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : v201174 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.v201174 / Λ.Q f) :=
  iSup₂_le fun _ hε => w904994 (h := h) ((w445792 _).trans_le hε.le)

theorem w409602 (x : w775528 Λ M) (hx : v201174 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, v560712 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.v201174 / Λ.Q g ≤ (v201174 x).toReal + ε := by
  have lt : w140377 x ε < ENNReal.ofReal ((v201174 x).toReal + ε) :=
    calc w140377 x ε ≤ v201174 x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (v201174 x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [w140377, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, w305471, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, w985445, -⟩ := v768555 (Λ := Λ) w305471.1 hg
  exact ⟨𝔠, hc, e ▸ (w752718 w305471.1).1 w305471,
    w985445 ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem w501968 {x : w775528 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, v560712 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.v201174 / Λ.Q f ≤ c + ε) : v201174 x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, w305471, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc w140377 x ε ≤ ENNReal.ofReal (𝔟.v201174 / Λ.Q f) := w904994 (w305471.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem w930467 (x : ℕ → w775528 Λ M) (y : w775528 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => v560712 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, v201174 (x i) ≤ c) : v201174 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (w501968 fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, w305471, deg⟩ := (w409602 (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [w654087 y (x i) (gen Λ f 𝔟 hb), w640794 y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem w534377 {u v : w775528 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, v560712 u (gen Λ f 𝔞 ha) ≤ ε ∧ v560712 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.v201174 / Λ.Q f + 𝔟.v201174 / Λ.Q f + r ≤ c + ε) : v201174 u + v201174 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [w620601, w620601, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, w733006, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have w197232 := div_nonneg 𝔞.w609642 (w430032 Λ f).le
  have w028456 := div_nonneg 𝔟.w609642 (w430032 Λ f).le
  calc w140377 v ε' + (w140377 u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.v201174 / Λ.Q f) + (ENNReal.ofReal (𝔞.v201174 / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (w904994 (w733006.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (w904994 (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.v201174 / Λ.Q f + (𝔞.v201174 / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add w028456 (add_nonneg w197232 hr), ENNReal.ofReal_add w197232 hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem w928978 {x y : w775528 Λ M} {f : ℕ} {𝔞 𝔟 : w657597 M} {ha : 𝔞.w015542} {hb : 𝔟.w015542} {η : ℝ}
    (w733626 : v560712 x (gen Λ f 𝔞 ha) ≤ η) (ny : v560712 y (gen Λ f 𝔟 hb) ≤ η) :
    v560712 (x ⊔ y) (gen Λ f _ (ha.v769418 hb)) ≤ 2 * η ∧ v560712 (x ⊓ y) (gen Λ f _ (ha.v467638 hb)) ≤ 2 * η := by
  have := w452387 x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← w537346, ← w044243] at this
  constructor <;> linarith [w678893 (x ⊔ y) (gen Λ f _ (ha.v769418 hb)), w678893 (x ⊓ y) (gen Λ f _ (ha.v467638 hb))]

omit [Infinite K] in
private theorem w433613 {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem w315555 (x y : w775528 Λ M) : v201174 (x ⊔ y) + v201174 (x ⊓ y) ≤ v201174 x + v201174 y := by
  rcases eq_or_ne (v201174 x + v201174 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← w433613 hx hy, ← add_zero (v201174 (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine w534377 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, w733626, w287158⟩, 𝔟, hb, ny, w738747⟩ :=
    ((w409602 x hx (half_pos hε)).and (w409602 y hy (half_pos hε))).exists
  obtain ⟨w887069, w706241⟩ := w928978 w733626 ny
  have drop := div_le_div_of_nonneg_right (w657597.drop ha hb ∅) (w430032 Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem w103737 (x y : w775528 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (w415611 s _).ge.trans (w472769 ((ev s).monotone.map_inf_le x y))

theorem drop (x y : w775528 (w143928.v122109 K) M) (T : Finset (OnePoint K)) :
    v201174 (x ⊔ y) + v201174 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ v201174 x + v201174 y := by
  rcases eq_or_ne (v201174 x + v201174 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (w103737 x y s)
  rw [← w433613 hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine w534377 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, w733626, w287158⟩, 𝔟, hb, ny, w738747⟩ := ((w409602 x hx hη).and (w409602 y hy hη)).exists
  obtain ⟨w887069, w706241⟩ := w928978 w733626 ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (w322504.w553964 (M := M) (𝔞.v892529 (v749107 s) ⊓ 𝔟.v892529 (v749107 s)) - (𝔞.v467638 𝔟).v857391) + 4 * η := fun s _ => by
    have h₁ := (w898529 ..).1 w733626 s
    have h₂ := (w898529 ..).1 ny s
    simp only [gen, w657597.at, w143928.w523187] at h₁ h₂
    have h₃ := w452387 (x.1 s) (𝔞.v892529 (v749107 s)) (y.1 s) (𝔟.v892529 (v749107 s))
    have h₄ := (abs_le.1 (w318761 (x.1 s ⊓ y.1 s) (𝔞.v892529 (v749107 s) ⊓ 𝔟.v892529 (v749107 s)))).2
    have h₅ := (abs_le.1 ((w318761 _ _).trans w706241)).1
    rw [w297597] at h₅
    rw [← w322504.w230914]
    linarith [w678893 (x.1 s ⊔ y.1 s) (𝔞.v892529 (v749107 s) ⊔ 𝔟.v892529 (v749107 s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, w887069.trans (by linarith), w706241.trans (by linarith), ?_⟩
  simp only [w143928.w942178, NNReal.coe_one, div_one] at w287158 w738747 ⊢
  linarith [w657597.drop ha hb T]

end w362699
end w904492
end w357961
