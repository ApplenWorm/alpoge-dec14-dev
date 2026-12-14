module

public import P.M38286
public import P.M45441
public import P.M34102
public import P.M60125

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w243668
open v746865
variable {A : v746865} {σ : w584766} {d : v622112 A} (R : (v956908 d σ).Real)
  {𝔏 : Type} [w694147 𝔏] (𝔘 : w694147.v821677 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem w120621 (A : v746865) (_J : ℕ) : v296260 (A.M.Sub Unit) ≤ 1 := A.mass.le
def v500975 (lam : ℕ → ℕ) (y : ℕ → A.M.F) : w560912 𝔏 :=
  (𝔘.w501296 1 (w120621 A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure w077896 (σ : w584766) (lam : ℕ → ℕ) : Prop where
  w578772 : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem w077896.v915263 (hl : w077896 σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.w578772.eventually_ne_atTop 0

private theorem w589191 (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) :
    w530770 (v500975 𝔘 lam y) (v500975 𝔘 lam z) = w973788 σ.𝒰 (fun J => w530770 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.w501296 1 (w120621 A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        v500975 𝔘 lam y ⊞₂ v500975 𝔘 lam z ∧
      ∀ a, (v500975 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.w501296 1 (w120621 A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [w560912.v804745.w630759 (hy.w694196 J), w560912.v804745.w630759 (hz.w694196 J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem w794308 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (β : ℝ) :
    (v500975 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(w589191 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.w987675 (hl.v915263.mono fun J w513829 => w560912.w177046 w513829 _ _)
theorem w239747 (hl : w077896 σ lam) (hy : A.w493815 lam c y) {b β : ℝ} (h : b < β) :
    (v500975 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (w794308 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem w654270 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (v500975 𝔘 lam y).step β := by
  rw [w794308 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem w460384 (hl : w077896 σ lam) (hy : A.w493815 lam c y) : (v500975 𝔘 lam y).v804745 c where
  low a ha := by
    refine top_le_iff.1 (𝔘.w263658.ge.trans (le_trans (𝔘.w987675 ?_).le (w654270 𝔘 hl hy a)))
    filter_upwards [hl.v915263] with J w513829
    rw [← w560912.w177046 w513829, (hy.w694196 J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((w239747 𝔘 hl hy h₂).trans ((𝔘.w987675 ?_).trans 𝔘.w971601).le)
    filter_upwards [hl.v915263] with J w513829
    rw [← w560912.w177046 w513829, (hy.w694196 J).high b h₁, Pi.bot_apply]
theorem w814368 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) :
    Tendsto (fun J => w530770 (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (w530770 (v500975 𝔘 lam y) (v500975 𝔘 lam z))) := by
  have bound : ∀ J, |w530770 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (w248048 _ _).trans (mul_le_mul ((hy.w694196 J).w847700 c.cast_nonneg (w120621 A J))
      ((hz.w694196 J).w847700 c.cast_nonneg (w120621 A J)) (w603083 _) c.cast_nonneg)
  rw [(w589191 𝔘 hy hz).1]
  refine (w329950 σ.𝒰 (.of_forall bound)).congr' (hl.v915263.mono fun J _ => ?_)
  simp only [w335579, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem w461293 (hl : w077896 σ lam) : (v500975 𝔘 lam fun J => (w560912.const (lam J) : A.M.F)) = w560912.const 1 := by
  have hy := w493815.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [w560912.w747297 h]
    refine top_le_iff.1 (𝔘.w263658.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (w654270 𝔘 hl hy β)))
    exact w560912.w747297 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [w560912.w185575 h, (w460384 𝔘 hl hy).high β (by simpa using h)]
theorem w597634 (hl : w077896 σ lam) (hy : A.w493815 lam c y) :
    Tendsto (fun J => (y J).v463997 / lam J) σ.𝒰 (𝓝 (v500975 𝔘 lam y).v463997) := by
  have lim := w814368 𝔘 hl ((w493815.const A lam).v558824 (Nat.le_add_left 1 c)) (hy.v558824 (Nat.le_add_right c 1))
  rw [w461293 𝔘 hl, w560912.w120078, one_mul] at lim
  refine lim.congr' (hl.v915263.mono fun J w513829 => ?_)
  simp only [w560912.w120078]
  field_simp
theorem w815810 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) :
    v500975 𝔘 lam (fun J => y J ⊞₂ z J) = v500975 𝔘 lam y ⊞₂ v500975 𝔘 lam z := by
  have _ := hl
  rw [← (w589191 𝔘 hy hz).2.1, v500975]
  simp only [w658576]
theorem w723690 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • v500975 𝔘 lam y) (v500975 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [w694147 L] (a b : w560912 L), dist (ξ • a) b ^ 2 = ξ ^ 2 * w530770 a a + w530770 b b - 2 * ξ * w530770 a b :=
    fun a b => by rw [v758105, w889675, w126598, w206583, w206583]; ring
  have lim := ((((w814368 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (w814368 𝔘 hl hz hz)).sub
    ((w814368 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem w705082 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (g : ℕ → w354531 v642603) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (v500975 𝔘 lam fun J => A.tow058570.v481252 (g J) (y J)).step β = γ₀ ((v500975 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, w994276⟩ := 𝔘.w364122 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [w322504.w230914, A.w610832, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [w794308 𝔘 hl hy, w794308 𝔘 hl (hy.v481252 g), iInf_subtype', iInf_subtype',
    w694147.w195941 γ.mono w994276 anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem w821245 {r : ℕ → ℕ} (hy : ∀ J, A.w152852 (y J) ∧ w904492.w327685 (y J) (r J) ∧ r J ≤ c * lam J) :
    A.w493815 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.v558824 (hy J).2.2⟩
theorem w347295 (hl : w077896 σ lam) (hz : A.w493815 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).v463997 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • v500975 𝔘 lam z).v463997) := by
  rw [w560912.w064075]
  refine (hx.mul (w597634 𝔘 hl hz)).congr' (hl.v915263.mono fun J w513829 => ?_)
  field_simp

theorem w003493 (hl : w077896 σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.w152852 (z J) ∧ w904492.w327685 (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : w243668 A σ, l.w909248 ∧ R.U l = ((v485645 R 𝔘).w893878 (ξ • v500975 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.v968609 U →
        d.w592511 (l.S J) (l.t J) U = d.w592511 (w258429 (z J) (r J)) (w872344 (x J) (r J)) U := by
  have T : w999881 σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.w493815 lam c z := w821245 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.v079104, T.w853486, ?_, fun _ _ _ => rfl⟩
  have mem := (T.w853486.U R).1
  have w008088 := fun S => ((v485645 R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.w857491 (-(ξ * b')) ((v485645 R 𝔘).w199037 ((v500975 𝔘 lam z).step b)) ≤ R.U T.v079104 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((v556251.w369498 _ (w008088 _) (w008088 _)).2 ((v485645 R 𝔘).w199037.mono (w239747 𝔘 hl hs hb))).trans ?_
    rw [w475808 R 𝔘 _ word]
    exact (R.w565971 _ _).ge.trans (R.mono (T.w236275 b' word fun _ => le_rfl))
  have le : ((v485645 R 𝔘).w893878 (ξ • v500975 𝔘 lam z)).pt.1 ≤ R.U T.v079104 := by
    refine (v485645 R 𝔘).w148507 ((w460384 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [w903466.v720974, w560912.w767154]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(w460384 𝔘 hl hs).low _ le_rfl] at this
        exact (v556251.w884251 (by simpa using hβ) (w008088 _)).trans this
      · rw [w877358.w422231, v556251.w831405]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine v556251.w604725 mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [w560912.w927538 hξ, show -β = -ε + -(β - ε) by ring, v556251.w571527 _ _ (w008088 _)]
      exact (v556251.w369498 _ (R.C.w647272 _ _ (w008088 _)) (R.mem _)).2 this
  refine (v556251.w083358 ((v485645 R 𝔘).w893878 _).pt.2 mem le ?_).symm
  exact (T.w204477 R (w347295 𝔘 hl hs hx)).trans ((v485645 R 𝔘).w023221 _).ge
theorem w029848 {l : w243668 A σ} (h : l.w909248) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.v968609 (U J)) :
    Tendsto (fun J => d.w592511 (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.w605439 (R.U (v121055 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, w907786⟩ := h.U R
  obtain ⟨pure, rk⟩ := v816865 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (v556251.w388845 pure mem φ).2
  rw [← v556251.w519197 pure mem (v556251.v992012.mono hφ₀ h₁).2, v556251.w972527, mul_comm] at value
  have lim := (w907786.sub (w885672 R h hU φ)).add (rk.mul (σ.w456953 φ))
  have err := (((w584766.v718277.v305283 l.rank 2).add σ.w879936).w342038).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.w812854, σ.v543941] with J w513829 top hu
  have norm : w027489 (l.t J) (w990057 (σ.u J) φ) := fun k i => (w513829 k i).trans <| by
    rw [w990057, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have w287146 := d.w760739 (l.word J) top (hU J) (w997806 (σ.u J) φ) norm
  rw [Fintype.card_fin] at w287146
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : w877358 𝔏} {n : v.T.tow738040.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.v968609 (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.w605439 (v.w199037 (𝔘.cls U)) n.pt.1)))
include lim

theorem w708377 (hy : ∀ J, A.w152852 (y J)) (hb : v.T.v992012 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have w941062 : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, w757149⟩ := h 0 0 le_rfl
    exact w757149.not_ge (h a b hab).1
  choose a b hab w941062 using w941062
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.w466224 fun J => (y J).step (a J)).sub
    (𝔘.w466224 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.w228073 hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J w513829 => w941062 J w513829.le

theorem w356731 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hφ : 0 ≤ φ) (hb : v.T.v992012 n.pt.1 φ)
    (h0 : v.w907786 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (v500975 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n v887503.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have w155310 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, w418186⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [w418186, mul_one]; exact hK') w155310
  rw [← w418186, mul_assoc, mul_div_cancel_left₀ _ w155310.ne'] at small
  have w305471 := v.w493107 (w460384 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => w239747 𝔘 hl hy (by push_cast; linarith)) (fun i => w654270 𝔘 hl hy _) (K := K) (by linarith)
  have w903181 := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 w903181 (ε / 3) (by positivity), hl.v915263,
    w708377 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne w994276
  have h₂ := (hy.w694196 J).w786063 ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) w994276 (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← w418186]; field_simp
  have m : v296260 (A.M.Sub Unit) = 1 := A.mass
  simp only [w560912.w177046 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ w305471
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, w305471.1, w305471.2]
end Sum

theorem w182064 (hl : w077896 σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), w322504.w553964 ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.v915263] with J w513829
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), w322504.w553964 ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (w694147.w021539 _).trans (w120621 A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => w322504.w847496 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem w753055 (hl : w077896 σ lam) {l : w243668 A σ} (h : l.w909248) {r : ℕ → ℕ}
    (hy : ∀ J, A.w152852 (y J) ∧ w904492.w327685 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.w857491 (R.C.tow738040.w907786 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.tow738040.w907786 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.w592511 (l.S J) (l.t J) ((y J).step i) -
      w322504.w553964 ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((v485645 R 𝔘).b (v500975 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, w907786⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.w592511 (l.S J) (l.t J) U - w322504.w553964 U * d.w921249 (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.w209904 (l.word J), w322504.w629957]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.w614856, show w322504.w553964 (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.v968609 (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.w605439 ((v485645 R 𝔘).w199037 (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := v816865 R U hU
    rw [w475808 R 𝔘 U hU, hn, ← neg_neg (R.C.tow738040.w907786 _), v556251.w933950 pure mem, neg_mul, mul_comm]
    exact ((w029848 R h U hU).sub (rk.mul w907786)).congr fun J => by simp only [χ]; ring
  have hb : R.C.v992012 n.pt.1 (|φ| + |R.C.tow738040.w907786 (R.U l)|) :=
    hn ▸ (v556251.v992012.mono hφ (le_abs_self φ)).w857491 (R.mem l) _
  have h0 : (v485645 R 𝔘).w907786 n = 0 := by
    change R.C.tow738040.w907786 n.pt.1 = 0
    rw [hn, v556251.w823448 _ mem]
    simp
  have main := w356731 𝔘 (v := v485645 R 𝔘) lim hl (w821245 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.w921249 (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using w907786.sub ha
  have sum := main.add (w182064 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.v915263.mono fun J w513829 => ?_)
  simp only [w560912.w177046 w513829]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.w266065 _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem w511106 (hl : w077896 σ lam) {l : w243668 A σ} (h : l.w909248) {r : ℕ → ℕ}
    (hy : ∀ J, A.w152852 (y J) ∧ w904492.w327685 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.w857491 (R.C.tow738040.w907786 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.w592511 (l.S J) (l.t J) ((y J).step i) -
      w322504.w553964 ((y J).step i) * (R.C.tow738040.w907786 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((v485645 R 𝔘).b (v500975 𝔘 lam y) n)) :=
  w753055 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.v543941.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end w243668
end w357961
