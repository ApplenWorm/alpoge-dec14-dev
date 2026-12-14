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
  rw [w143928.Q, w143928.Q, pow_succ', Nat.cast_mul]

theorem w430032 (Λ : w143928 K) (f : ℕ) : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.w955518 f)

theorem v121621 (s : OnePoint K) : (w004295 s).det ≠ 0 := by
  rw [w554659]; exact one_ne_zero

theorem w032411 (𝔟 : w657597 M) (f : ℕ) : (𝔟.pull Λ).v201174 / Λ.Q (f + 1) = 𝔟.v201174 / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [(𝔟.w101167 Λ).2.2, w920938, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem w735274 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).w407179 Λ (f + 1) s z = 𝔟.w407179 Λ f s z := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [w657597.w407179, w657597.w407179, w920938, mul_smul, w657597.w932965, Λ.w887152, NNReal.coe_mul,
    NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

variable [Infinite K]

omit [Infinite K] in
private theorem w433613 {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

theorem v768555 {f g : ℕ} {𝔟 : w657597 M} (h : 𝔟.w015542) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.v201174 / Λ.Q g = 𝔟.v201174 / Λ.Q f ∧ ∀ s z, 𝔠.w407179 Λ g s z = 𝔟.w407179 Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.w101167 Λ).2.1.2 hc, (w927745 g hc).trans e, (w032411 𝔠 g).trans d,
      fun s z => (w735274 𝔠 g s z).trans (c s z)⟩

theorem w752718 {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} (h : 𝔟.w015542) {ε : ℝ} :
    w623087 Λ x.1 f 𝔟 ε ↔ v560712 x (gen Λ f 𝔟 h) ≤ ε := by
  rw [w775528.w898529]; exact and_iff_right h

theorem w082076 (S : M.Sub Unit) : w220534 Λ S = gen Λ 0 (w657597.const S) (w657597.w079396 S).1 :=
    w775528.ext fun _ => (w657597.w166962 S _).symm

def w140377 (x : w775528 Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : w657597 M) (_ : w623087 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.v201174 / Λ.Q f)

omit [Infinite K] in
theorem w620601 (x : w775528 Λ M) : v201174 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), w140377 x ε := rfl

theorem w904994 {x : w775528 Λ M} {f : ℕ} {𝔟 : w657597 M} {h : 𝔟.w015542} {ε : ℝ} (w305471 : v560712 x (gen Λ f 𝔟 h) ≤ ε) :
    w140377 x ε ≤ ENNReal.ofReal (𝔟.v201174 / Λ.Q f) := by
  unfold w140377; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((w752718 h).2 w305471) le_rfl)

theorem w107534 (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : v201174 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.v201174 / Λ.Q f) := by
  rw [w620601]; exact iSup₂_le fun ε hε => w904994 ((w445792 _).le.trans (le_of_lt hε))

theorem w409602 (x : w775528 Λ M) (hx : v201174 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, v560712 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.v201174 / Λ.Q g ≤ (v201174 x).toReal + ε := by
  have le : w140377 x ε ≤ v201174 x := by rw [w620601]; exact le_iSup₂_of_le ε hε le_rfl
  have lt : w140377 x ε < ENNReal.ofReal ((v201174 x).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hx]
    exact le.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.2 hε).ne')
  simp only [w140377, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := v768555 n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (w752718 n.1).1 n
  · rw [d]
    exact ((ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).1 lt).le

theorem w501968 {x : w775528 Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, v560712 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.v201174 / Λ.Q f ≤ c + ε) : v201174 x ≤ ENNReal.ofReal c := by
  rw [w620601]
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, n, d⟩ := h (min ε δ) (lt_min hε (NNReal.coe_pos.2 hδ))
  calc w140377 x ε ≤ ENNReal.ofReal (𝔟.v201174 / Λ.Q f) := w904994 (n.trans (min_le_left _ _))
  _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ : ℝ)])
  _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem w930467 (x : ℕ → w775528 Λ M) (y : w775528 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => v560712 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, v201174 (x i) ≤ c) : v201174 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hc']
  refine w501968 fun ε hε => ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ :=
    (w409602 (x i) (ne_top_of_le_ne_top hc' (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, d.trans ?_⟩
  · linarith [w654087 y (x i) (gen Λ f 𝔟 hb), w640794 y (x i)]
  · linarith [ENNReal.toReal_mono hc' (hc i)]

theorem w534377 {u v : w775528 Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, v560712 u (gen Λ f 𝔞 ha) ≤ ε ∧ v560712 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.v201174 / Λ.Q f + 𝔟.v201174 / Λ.Q f + r ≤ c + ε) : v201174 u + v201174 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  have key : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ δ ∈ Set.Ioi (0 : ℝ),
      w140377 u ε + ENNReal.ofReal r + w140377 v δ ≤ ENNReal.ofReal c := by
    intro ε hε δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, w733006, d⟩ := h _ (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
    have a0 := div_nonneg 𝔞.w609642 (w430032 Λ f).le
    have w277002 := div_nonneg 𝔟.w609642 (w430032 Λ f).le
    calc _ ≤ ENNReal.ofReal (𝔞.v201174 / Λ.Q f) + ENNReal.ofReal r +
            ENNReal.ofReal (𝔟.v201174 / Λ.Q f) := by
          gcongr
          exacts [w904994 (nu.trans ((min_le_left _ _).trans (min_le_left _ _))),
            w904994 (w733006.trans ((min_le_left _ _).trans (min_le_right _ _)))]
    _ = ENNReal.ofReal (𝔞.v201174 / Λ.Q f + 𝔟.v201174 / Λ.Q f + r) := by
          rw [← ENNReal.ofReal_add a0 hr, ← ENNReal.ofReal_add (add_nonneg a0 hr) w277002,
            add_right_comm]
    _ ≤ ENNReal.ofReal (c + η) :=
        ENNReal.ofReal_le_ofReal (d.trans (by linarith [min_le_right (min ε δ) (η : ℝ)]))
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  rw [w620601, w620601, add_right_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  exact ENNReal.biSup_add_biSup_le Set.nonempty_Ioi Set.nonempty_Ioi key

theorem w928978 {x y : w775528 Λ M} {f : ℕ} {𝔞 𝔟 : w657597 M} {ha : 𝔞.w015542} {hb : 𝔟.w015542} {η : ℝ}
    (w733626 : v560712 x (gen Λ f 𝔞 ha) ≤ η) (ny : v560712 y (gen Λ f 𝔟 hb) ≤ η) :
    v560712 (x ⊔ y) (gen Λ f _ (ha.v769418 hb)) ≤ 2 * η ∧ v560712 (x ⊓ y) (gen Λ f _ (ha.v467638 hb)) ≤ 2 * η := by
  rw [w537346 f ha hb, w044243 f ha hb]
  have h1 : v560712 (x ⊔ y) (gen Λ f 𝔞 ha ⊔ gen Λ f 𝔟 hb) + v560712 (x ⊓ y) (gen Λ f 𝔞 ha ⊓ gen Λ f 𝔟 hb) ≤
      v560712 x (gen Λ f 𝔞 ha) + v560712 y (gen Λ f 𝔟 hb) := w452387 _ _ _ _
  have h2 : v560712 x (gen Λ f 𝔞 ha) + v560712 y (gen Λ f 𝔟 hb) ≤ 2 * η := by
    rw [two_mul]; exact add_le_add w733626 ny
  exact ⟨(le_add_of_nonneg_right (w678893 _ _)).trans (h1.trans h2),
    (le_add_of_nonneg_left (w678893 _ _)).trans (h1.trans h2)⟩

theorem w315555 (x y : w775528 Λ M) : v201174 (x ⊔ y) + v201174 (x ⊓ y) ≤ v201174 x + v201174 y := by
  rcases eq_or_ne (v201174 x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (v201174 y) ∞ with hy | hy; · simp [hy]
  suffices H : v201174 (x ⊔ y) + v201174 (x ⊓ y) + ENNReal.ofReal 0 ≤
      ENNReal.ofReal ((v201174 x).toReal + (v201174 y).toReal) by
    rwa [ENNReal.ofReal_zero, add_zero, w433613 hx hy] at H
  refine w534377 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, w173738, w015032⟩, 𝔟, hb, nb, w271599⟩ :=
    ((w409602 x hx (half_pos hε)).and (w409602 y hy (half_pos hε))).exists
  have hd : (𝔞.v769418 𝔟).v201174 + (𝔞.v467638 𝔟).v201174 ≤ 𝔞.v201174 + 𝔟.v201174 := by simpa using w657597.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (w430032 Λ f).le
  rw [add_div, add_div] at h1
  refine ⟨f, _, _, ha.v769418 hb, ha.v467638 hb, ?_, ?_, by linarith⟩
  · linarith [(w928978 w173738 nb).1]
  · linarith [(w928978 w173738 nb).2]

theorem w103737 (x y : w775528 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) := by
  rw [← w415611 s (x ⊓ y)]
  exact w472769 (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))

theorem drop (x y : w775528 (w143928.v122109 K) M) (T : Finset (OnePoint K)) :
    v201174 (x ⊔ y) + v201174 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ v201174 x + v201174 y := by
  rcases eq_or_ne (v201174 x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (v201174 y) ∞ with hy | hy; · simp [hy]
  have w575353 : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) :=
    fun s _ => sub_nonneg.2 (w103737 x y s)
  rw [← ENNReal.ofReal_sum_of_nonneg w575353, ← w433613 hx hy]
  refine w534377 (Finset.sum_nonneg w575353) fun ε hε => ?_
  have hε' : (4 * (T.card : ℝ) + 2) * (ε / (4 * T.card + 2)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  set δ := ε / (4 * (T.card : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have h2 : 2 * δ ≤ ε := by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  obtain ⟨f, ⟨𝔞, ha, w173738, w015032⟩, 𝔟, hb, nb, w271599⟩ :=
    ((w409602 x hx hδ).and (w409602 y hy hδ)).exists
  have hj := w928978 w173738 nb
  have hs : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (w322504.w553964 (𝔞.v892529 (v749107 s) ⊓ 𝔟.v892529 (v749107 s)) - (𝔞.v467638 𝔟).v857391) + 4 * δ := by
    intro s _
    have e1 := (w775528.w898529 _ _ _).1 w173738 s
    have e2 := (w775528.w898529 _ _ _).1 nb s
    change v560712 (x.1 s) (𝔞.v892529 (v749107 ((w143928.v122109 K).v485831 f s))) ≤ δ at e1
    change v560712 (y.1 s) (𝔟.v892529 (v749107 ((w143928.v122109 K).v485831 f s))) ≤ δ at e2
    rw [w143928.w523187] at e1 e2
    have w694113 := w452387 (x.1 s) (𝔞.v892529 (v749107 s)) (y.1 s) (𝔟.v892529 (v749107 s))
    have w033666 := abs_le.1 (w318761 (x.1 s ⊓ y.1 s) (𝔞.v892529 (v749107 s) ⊓ 𝔟.v892529 (v749107 s)))
    have w574061 := abs_le.1 (w318761 (x ⊓ y) (gen (w143928.v122109 K) f _ (ha.v467638 hb)))
    have w727708 := w678893 (x.1 s ⊔ y.1 s) (𝔞.v892529 (v749107 s) ⊔ 𝔟.v892529 (v749107 s))
    rw [w297597] at w574061
    change _ ≤ val (𝔞.v892529 (v749107 s) ⊓ 𝔟.v892529 (v749107 s)) - _ + _
    linarith [hj.2]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hd := w657597.drop ha hb T
  simp only [w143928.w942178, NNReal.coe_one, div_one] at w015032 w271599 ⊢
  exact ⟨f, _, _, ha.v769418 hb, ha.v467638 hb, hj.1.trans h2, hj.2.trans h2, by linarith⟩

end w362699
end w904492
end w357961
