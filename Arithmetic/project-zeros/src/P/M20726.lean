module
public import P.M69234
public import P.M98476
public import P.M91050
public import P.M80470
public import P.M88933
public import P.M01722
public import P.M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]
  {w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002} {F : Finset (𝓞 L)} {cp : v916385 w.toExt} {p : v921748 L}

private theorem w188895 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ w857782
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos w404670
  push_cast at h3
  nlinarith

private theorem w041472 {T β e : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) :
    (1 + T) * ((5 + 3 * T) * e) ≤ β ^ 2 * T ^ 40 := by
  have w404670 : (0 : ℝ) ≤ T := by linarith
  have h1 : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    have w376869 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
    nlinarith
  have hβ : 0 ≤ β ^ 2 * T ^ 30 := by positivity
  calc (1 + T) * ((5 + 3 * T) * e) = ((1 + T) * (5 + 3 * T)) * e := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul h1 he he0 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

private theorem w253211 (w250134 : w124944 w696289 F) (hc : 1000 ≤ c) (w080981 : w.w451918 c sc g) (S : w379801 w.tov166225 cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (w696289.τ • ul v)) (w705782 : ∀ v v', w696289.τ • ul v ≠ ((w250134.cN v' : ℤ) : 𝓞 L))
    (w328393 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (w069565 : ∀ v, v780494 (fun o => w.w623945 1 (w.w425505 1 w696289.X (fun o => ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o)) o ≠
      w.w623945 1 w696289.X o + ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (w691213 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (w054873 : w696289.w875043 lo hi)
    (w502249 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) :
    ∃ (T₀ w284486 F₁ : w.W.M.F) (F₂ : C → w.W.M.F) (y : w.W.M.F) (x : C → w.W.M.F) (α₁ α₂ b : ℝ),
      S.res.w420401 T₀ ⊞₂ S.res.w420401 w284486 = 0 ∧
      (∀ v, S.res.w420401 F₁ ⊞₂ S.res.w420401 (F₂ v) = S.res.w420401 T₀) ∧
      w327685 y (w346046 sc g) ∧ (∀ v, w327685 (x v) (w346046 sc g)) ∧
      dist y (hi.toNNReal • F₁) ≤ 3 ∧ (∀ v, dist (x v) (lo.toNNReal • F₂ v) ≤ 3) ∧
      α₁ ≤ w250134.D.v565840.w625229 (w004295 OnePoint.infty) y (w346046 sc g) - w250134.D.v565840.v201174 ∧
      (∀ v, α₂ ≤ w250134.D.v565840.w625229 (toF !![(1 : 𝓞 L), -(w696289.τ • ul v); 0, 1]) (x v) (w346046 sc g)) ∧
      -b ≤ ∑ w', w530770 (w250134.D.z w') w284486 ∧
      hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (w250134.err / 3) ≤ (5 + 3 * sc.T) * w250134.err := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have w404670 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, w874779, -⟩ := w080981.1.2
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
  have w814361 : (0 : ℝ) < g.β := by linarith
  have w206306 : 1 ≤ lo := le_trans w195375 w691213
  have w971163 : 0 < lo := by linarith
  have w076323 : 1 ≤ hi := le_trans w206306 hlh
  have w384177 : lo ≤ g.β * sc.T ^ 2 := le_trans hlh hhi
  have w032394 := w250134.w354834
  obtain ⟨hX, w463705, -⟩ := w250976.1 w696289.w405995
  obtain ⟨-, w292444, -⟩ := w250976.1 w463705
  have w141772 : w704569 (w.w623945 1 (w696289.U (.inr w696289.j))) w696289.T₁ := fun o o' h => by
    simp only [w178017.w623945]; rw [w696289.w380393 w696289.j o o' h]
  obtain ⟨w760178, w109975, w618193, w842139⟩ := w372675 w S w696289.X w696289.T₀ w696289.T₁ w696289.w405995 w696289.w868008.2 w696289.w630560 w696289.w590745
    (w.w623945 1 (w696289.U (.inr w696289.j))) w141772
  have w354342 : Real.exp sc.T ≤ Real.exp (2 * sc.T) := Real.exp_le_exp.2 (by linarith)
  let f : w700772 → 𝓞 L := fun t => if h : ∃ o, w696289.T₁ o = t then w.w623945 1 (w696289.U (.inr w696289.j)) h.choose else 0
  have hf : ∀ o, f (w696289.T₁ o) = w.w623945 1 (w696289.U (.inr w696289.j)) o := by
    intro o
    have h : ∃ o', w696289.T₁ o' = w696289.T₁ o := ⟨o, rfl⟩
    simp only [f, h, dite_true]
    exact w141772 _ _ h.choose_spec
  have hκ₁ : v780494 (fun o => f (w696289.T₁ o) ≠ w696289.V (some (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [v724198.w206529 (fun o h => h (hf o))]
    positivity
  set A₁ : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase w696289.j).map Function.Embedding.inr with hA₁
  set A₂ : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl with hA₂
  have w409634 : Sum.inr w696289.j ∉ A₁ := by simp [hA₁]
  have w349056 : Sum.inr w696289.j ∉ A₂ := by simp [hA₂]
  have w074997 : ∀ γ ∈ A₁, w704569 (w696289.U γ) w696289.T₁ := by
    intro γ hγ
    simp only [hA₁, Finset.mem_map, Function.Embedding.inr_apply] at hγ
    obtain ⟨b', -, rfl⟩ := hγ
    exact w696289.w380393 b'
  obtain ⟨y, hyI, w590547, hyc⟩ := w250134.w899619 hi w076323 hhi w700772 (w696289.w590745.trans w354342) w696289.T₁ w292444 f hκ₁ A₁ w409634 w074997
  let w719592 : C → w131897 → w778835 w.D N × w743383 := fun v o =>
    (w.w425505 1 w696289.X (fun o => ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o) o, w696289.T₀ o)
  have hcard : (Fintype.card (w778835 w.D N × w743383) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have w070265 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos w595136 _), Real.log_pow]
      exact Real.exp_le_exp.2 w696289.w868008.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul w070265 w696289.w630560 (by positivity) (Real.exp_pos _).le
  have w169087 : ∀ v, ∃ w139685 : w.W.M.F, w327685 w139685 (w346046 sc g) ∧
      dist w139685 (lo.toNNReal • w851296 w.W (w719592 v)) ≤ 3 ∧
      w250134.k * w696289.w915440 lo A₂ - 2 * w250134.err ≤
        w250134.D.v565840.w625229 (toF (w025540 (w696289.τ • ul v))) w139685 (w346046 sc g) := by
    intro v
    have w336062 : w369767 (w719592 v) := ((w842139 (ul v)).1)
    have w463900 : Real.log (1 + NumberField.house (ul v : L)) ≤ sc.T ^ 2 :=
      w188895 hT (NumberField.house_nonneg _) (w328393 v)
    have hκ₂ : v780494 (fun o => (fun z : w778835 w.D N × w743383 => w136914 (w.v072991 1) z.1) (w719592 v o) ≠
        w696289.V none o + ul v * w696289.V (some (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ := w069565 v
    have w274401 : ∀ γ ∈ A₂, w704569 (w696289.U γ) (w719592 v) := by
      intro γ hγ
      simp only [hA₂, Finset.mem_map, Function.Embedding.inl_apply] at hγ
      obtain ⟨a', -, rfl⟩ := hγ
      intro o o' h
      exact w696289.w459856 a' o o' (congrArg Prod.snd h)
    exact w250134.w685399 (ul v) (fun v' => w705782 v v') w463900 lo w206306 w384177 (w778835 w.D N × w743383) hcard (w719592 v) w336062
      (fun z : w778835 w.D N × w743383 => w136914 (w.v072991 1) z.1) hκ₂ A₂
      w349056 w274401
  choose x hxI hxd hxc using w169087
  have hneg := w250134.neg w760178 w109975
  have w749115 := w044571.w172024 w696289 (lt_of_lt_of_le w814361 w696289.w163821) w971163 hlh w054873
  have w375690 := w250134.w350803
  have w401770 : 0 ≤ hi / lo := div_nonneg (by linarith) w971163.le
  have w313956 : hi / lo ≤ sc.T := by
    have h1 : (1 : ℝ) - 1 / sc.T ≤ 1 := by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ Fintype.card C := by positivity
    calc hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := w502249
      _ ≤ (Fintype.card C : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := by rw [mul_one]; exact hC
  have w532320 : (0 : ℝ) ≤ w250134.k := by positivity
  have w108647 : hi * (w250134.err / (g.β * sc.T ^ 2)) ≤ w250134.err := by
    have hpos : 0 < g.β * sc.T ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right hhi w032394 |>.trans_eq (by ring)
  refine ⟨w760178.top w.W, w760178.v480196 w.W, w851296 w.W w696289.T₁, fun v => w851296 w.W (w719592 v), y, x,
    w250134.k * w696289.w915440 hi A₁ - 2 * w250134.err - (w250134.k * w696289.D₁ + w250134.err), w250134.k * w696289.w915440 lo A₂ - 2 * w250134.err,
    w250134.k * w501510 sc.n w696289.b + w250134.err / (g.β * sc.T ^ 2), w618193, fun v => (w842139 (ul v)).2, hyI, hxI, ?_, hxd,
    ?_, ?_, ?_, ?_⟩
  · simpa using w590547
  · linarith
  · intro v
    have := hxc v
    simpa [w025540] using this
  · linarith
  · have hk : w250134.k * (hi * w501510 sc.n w696289.b) ≤
        w250134.k * (w696289.w915440 hi A₁ - w696289.D₁ + hi / lo * w696289.w915440 lo A₂) := mul_le_mul_of_nonneg_left w749115 w532320
    have w694113 : (1 + hi / lo) * 3 * (w250134.err / 3) = (1 + hi / lo) * w250134.err := by ring
    rw [w694113]
    have w194284 : hi / lo * w250134.err ≤ sc.T * w250134.err := mul_le_mul_of_nonneg_right w313956 w032394
    nlinarith [hk, w108647, w194284]

theorem w222234 (w250134 : w124944 w696289 F) (hc : 1000 ≤ c) (w080981 : w.w451918 c sc g) (S : w379801 w.tov166225 cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (w696289.τ • ul v)) (w705782 : ∀ v v', w696289.τ • ul v ≠ ((w250134.cN v' : ℤ) : 𝓞 L))
    (w328393 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (w069565 : ∀ v, v780494 (fun o => w.w623945 1 (w.w425505 1 w696289.X (fun o => ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o)) o ≠
      w.w623945 1 w696289.X o + ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (w691213 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (w054873 : w696289.w875043 lo hi)
    (w502249 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (v : C) (q : ℕ) :
    S.res.v166931 w250134.D.v565840 (p.1.ι (w696289.τ • ul v) : OnePoint (w637941 p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, w874779, -⟩ := w080981.1.2
  have w814361 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos w404670 _) w874779
  have w971163 : 0 < lo := lt_of_lt_of_le w814361 w691213
  obtain ⟨T₀, w284486, F₁, F₂, y, x, α₁, α₂, b, w414016, hF, hy, hx, w590547, hxd, h₁, h₂, hb, hE⟩ :=
    w253211 w250134 hc w080981 S hC ul hul w705782 w328393 w069565 w691213 hlh hhi w054873 w502249
  have w888618 : 0 < lo.toNNReal := Real.toNNReal_pos.2 w971163
  have w477470 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have w663229 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
  have w535563 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have w669983 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ w971163.le
  have w759996 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [w535563, w669983]; exact w502249
  have hr : w225675 (w250134.D.v565840.v892529 (0, 1)) ≤ w250134.err / 3 := by linarith [w250134.w658930]
  set q₁ := max q (2 * w346046 sc g) with hq₁
  have hq : 2 * w346046 sc g ≤ q₁ := le_max_right _ _
  have key := w507421.w282706 S.res w250134.D w888618 w477470 hθ w663229 (fun v => w696289.τ • ul v) hul w759996 F₂ w414016 hF hq
    x hy hx w590547 hxd h₁ h₂ hb hr v
  rw [w535563, w669983] at key
  have hmono := w507421.w275926 S.res w250134.D.v565840 (p.1.ι (w696289.τ • ul v) : OnePoint (w637941 p.1.P))
    (le_max_left q (2 * w346046 sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (w250134.err / 3)) 0 ≤ (5 + 3 * sc.T) * w250134.err :=
    max_le hE (by have := w250134.w354834; positivity)
  have w952356 : 1 + 1 / (1 / sc.T) = 1 + sc.T := by rw [one_div_one_div]
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * w250134.err) := by
      rw [w952356]; exact mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ g.β ^ 2 * sc.T ^ 40 := w041472 hT w250134.w354834 w250134.w595755

theorem w825102 (w250134 : w124944 w696289 F) (hc : 1000 ≤ c) (w080981 : w.w451918 c sc g) (S : w379801 w.tov166225 cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (w696289.τ • ul v)) (w705782 : ∀ v v', w696289.τ • ul v ≠ ((w250134.cN v' : ℤ) : 𝓞 L))
    (w328393 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (w069565 : ∀ v, v780494 (fun o => w.w623945 1 (w.w425505 1 w696289.X (fun o => ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o)) o ≠
      w.w623945 1 w696289.X o + ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (w691213 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (w054873 : w696289.w875043 lo hi)
    (w502249 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (q : ℕ) :
    ∑ v, S.res.v166931 w250134.D.v565840 (p.1.ι (w696289.τ • ul v) : OnePoint (w637941 p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, w874779, -⟩ := w080981.1.2
  have w814361 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos w404670 _) w874779
  have w971163 : 0 < lo := lt_of_lt_of_le w814361 w691213
  obtain ⟨T₀, w284486, F₁, F₂, y, x, α₁, α₂, b, w414016, hF, hy, hx, w590547, hxd, h₁, h₂, hb, hE⟩ :=
    w253211 w250134 hc w080981 S hC ul hul w705782 w328393 w069565 w691213 hlh hhi w054873 w502249
  have w888618 : 0 < lo.toNNReal := Real.toNNReal_pos.2 w971163
  have w477470 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have w663229 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
  have w535563 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have w669983 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ w971163.le
  have w759996 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [w535563, w669983]; exact w502249
  have hr : w225675 (w250134.D.v565840.v892529 (0, 1)) ≤ w250134.err / 3 := by linarith [w250134.w658930]
  set q₁ := max q (2 * w346046 sc g) with hq₁
  have hq : 2 * w346046 sc g ≤ q₁ := le_max_right _ _
  have key := w507421.w167312 S.res w250134.D w888618 w477470 hθ w663229 (fun v => w696289.τ • ul v) hul w759996 F₂ w414016 hF
    hq x hy hx w590547 hxd h₁ h₂ hb hr
  rw [w535563, w669983] at key
  have hmono : ∑ v, S.res.v166931 w250134.D.v565840 (p.1.ι (w696289.τ • ul v) : OnePoint (w637941 p.1.P)) q ≤
      ∑ v, S.res.v166931 w250134.D.v565840 (p.1.ι (w696289.τ • ul v) : OnePoint (w637941 p.1.P)) q₁ :=
    Finset.sum_le_sum fun v _ => w507421.w275926 S.res w250134.D.v565840 _ (le_max_left q (2 * w346046 sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (w250134.err / 3)) 0 ≤ (5 + 3 * sc.T) * w250134.err :=
    max_le hE (by have := w250134.w354834; positivity)
  have w952356 : 1 / (1 / sc.T) = sc.T := one_div_one_div _
  have hnum := w041472 hT w250134.w354834 w250134.w595755
  have hpos : 0 ≤ (5 + 3 * sc.T) * w250134.err := by have := w250134.w354834; positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ sc.T * ((5 + 3 * sc.T) * w250134.err) := by
      rw [w952356]; exact mul_le_mul_of_nonneg_left hmax w404670.le
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * w250134.err) := by nlinarith
    _ ≤ g.β ^ 2 * sc.T ^ 40 := hnum

end w920300.v705012
