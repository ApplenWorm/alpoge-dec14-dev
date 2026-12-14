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
theorem w077896.v915263 (hl : w077896 σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 :=
  hl.w578772.eventually_ne_atTop 0
private theorem w630759 (hy : A.w493815 lam c y) (J : ℕ) :
    ((lam J : ℝ≥0)⁻¹ • y J).v311397 c = (lam J : ℝ≥0)⁻¹ • y J :=
  w560912.v804745.w630759 (by rw [NNReal.coe_natCast]; exact hy.w694196 J)
private theorem w589191 (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) :
    w530770 (v500975 𝔘 lam y) (v500975 𝔘 lam z) =
             w973788 σ.𝒰 (fun J => w530770 ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.w501296 1 (w120621 A)).choose
          (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        v500975 𝔘 lam y ⊞₂ v500975 𝔘 lam z ∧
      ∀ a, (v500975 𝔘 lam y).step a =
        ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.w501296 1 (w120621 A)).choose_spec _ _ fun ε hε =>
    ⟨c, .of_forall fun J => by simp [w630759 hy, w630759 hz, hε.le]⟩
private theorem w615437 (hy : A.w493815 lam c y) : w560912.w307669 σ.𝒰 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  .v415705 c (.of_forall (w630759 hy))
private theorem w258515 (hy : A.w493815 lam c y) :
    v500975 𝔘 lam y = 𝔘.v054060 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  w560912.ext (funext fun a => ((w589191 𝔘 hy hy).2.2 a).trans (𝔘.w269943 (w615437 hy) a).symm)
theorem w794308 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (β : ℝ) :
    (v500975 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(w589191 𝔘 hy hy).2.2]
  refine iInf_congr fun b => iInf_congr fun _ => 𝔘.w987675 ?_
  filter_upwards [hl.v915263] with J w513829 using w560912.w177046 w513829 _ _
theorem w239747 (hl : w077896 σ lam) (hy : A.w493815 lam c y) {b β : ℝ} (h : b < β) :
    (v500975 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [w794308 𝔘 hl hy]
  exact iInf₂_le b h
theorem w654270 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (v500975 𝔘 lam y).step β := by
  rw [w794308 𝔘 hl hy]
  exact le_iInf₂ fun b hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (Nat.cast_nonneg _))
theorem w460384 (hl : w077896 σ lam) (hy : A.w493815 lam c y) : (v500975 𝔘 lam y).v804745 c := by
  have w := w560912.w750666 (v500975 𝔘 lam y) c
  rw [NNReal.coe_natCast, w258515 𝔘 hy, ← 𝔘.w161453 (w615437 hy)] at w
  rw [w258515 𝔘 hy]
  simpa only [w630759 hy] using w
theorem w814368 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) :
    Tendsto (fun J => w530770 (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰
      (𝓝 (w530770 (v500975 𝔘 lam y) (v500975 𝔘 lam z))) := by
  rw [w258515 𝔘 hy, w258515 𝔘 hz]
  refine (𝔘.w826453 (w615437 hy) (w615437 hz)).congr fun J => ?_
  rw [w903466.w126598, w903466.w044525, w903466.w126598, w903466.w044525 (z J)]
  push_cast
  ring
theorem w597634 (hl : w077896 σ lam) (hy : A.w493815 lam c y) :
    Tendsto (fun J => (y J).v463997 / lam J) σ.𝒰 (𝓝 (v500975 𝔘 lam y).v463997) := by
  rw [w258515 𝔘 hy]
  refine (𝔘.w557434 (w615437 hy)).congr fun J => ?_
  rw [w560912.w064075]
  push_cast
  ring
theorem w815810 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) :
    v500975 𝔘 lam (fun J => y J ⊞₂ z J) = v500975 𝔘 lam y ⊞₂ v500975 𝔘 lam z := by
  rw [← (w589191 𝔘 hy hz).2.1]
  exact congrArg (𝔘.w501296 1 (w120621 A)).choose (funext fun J => w903466.w658576 _ _ _)
theorem w723690 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰
      (𝓝 (dist (ξ • v500975 𝔘 lam y) (v500975 𝔘 lam z))) := by
  have hξ := 𝔘.w589713 (w615437 hy) (t := fun _ => ξ) tendsto_const_nhds
  rw [w258515 𝔘 hy, w258515 𝔘 hz, ← hξ.2]
  refine (𝔘.w844922 hξ.1 (w615437 hz)).congr fun J => ?_
  rw [smul_smul, mul_comm, ← smul_smul, w903466.v039638]
  push_cast
  ring
theorem w705082 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (g : ℕ → w354531 v642603) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (v500975 𝔘 lam fun J => A.tow058570.v481252 (g J) (y J)).step β = γ₀ ((v500975 𝔘 lam y).step β) := by
  have w553964 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S) = val S :=
    fun J => A.w610832 (g J) Unit
  obtain ⟨F, hF, -⟩ := 𝔘.w364122 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [w553964, w553964, one_mul]⟩)
  have w573381 : ∀ S, val (F S) = val S := fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.w165905, w553964]
  have ht : F ⊤ = ⊤ := by
    rw [← 𝔘.w263658, hF]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).w922136)
  have e := 𝔘.w337423 𝔘 (fun J => ⟨(A.act.hom (g J)).app Unit, OrderHomClass.mono _⟩)
    (fun J => A.w610832 (g J) Unit) (fun J => (A.act.hom (g J)).w922136) F w573381 ht hF (w615437 hy)
  simp only [w560912.w903514] at e
  obtain ⟨S, hS⟩ := 𝔘.surj ((v500975 𝔘 lam y).step β)
  rw [w258515 𝔘 (hy.v481252 g), ← hS, h, ← hF, hS, w258515 𝔘 hy, ← w560912.w040377 F w573381 ht, e]
  rfl
theorem w821245 {r : ℕ → ℕ}
    (hy : ∀ J, A.w152852 (y J) ∧ w904492.w327685 (y J) (r J) ∧ r J ≤ c * lam J) : A.w493815 lam c y :=
  fun J => ⟨(hy J).1, (hy J).2.1.v558824 (hy J).2.2⟩
theorem w347295 (hl : w077896 σ lam) (hz : A.w493815 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).v463997 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰
      (𝓝 (ξ • v500975 𝔘 lam z).v463997) := by
  rw [w560912.w064075, mul_comm (ξ : ℝ)]
  refine ((w597634 𝔘 hl hz).mul hx).congr' ?_
  filter_upwards [hl.v915263] with J w513829
  rw [div_mul_div_comm, mul_left_comm, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 w513829)]
theorem w003493 (hl : w077896 σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.w152852 (z J) ∧ w904492.w327685 (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : w243668 A σ, l.w909248 ∧ R.U l = ((v485645 R 𝔘).w893878 (ξ • v500975 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.v968609 U →
        d.w592511 (l.S J) (l.t J) U = d.w592511 (w258429 (z J) (r J)) (w872344 (x J) (r J)) U := by
  have h : w999881 σ lam c z r x ξ := ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1,
    fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hy : A.w493815 lam c z := w821245 fun J => ⟨(hz J).1, (hz J).2.1, (hz J).2.2.1⟩
  have hU := (h.w853486.U R).1
  refine ⟨h.v079104, h.w853486, (v556251.w083358 ((v485645 R 𝔘).w893878 _).pt.2 hU ?_
    ((h.w204477 R (w347295 𝔘 hl hy hx)).trans ((v485645 R 𝔘).w023221 _).ge)).symm,
    fun _ _ _ => rfl⟩
  refine (v485645 R 𝔘).w148507 ((w460384 𝔘 hl hy).smul ξ) hU fun β =>
    v556251.w604725 hU fun ε hε => ?_
  by_cases hbot : ξ = 0 ∧ 0 < β
  · obtain ⟨rfl, h0⟩ := hbot
    rw [w903466.v720974, w560912.w767154, if_neg (not_le.2 h0), w877358.w422231, v556251.w831405]
    exact bot_le
  obtain ⟨b₀, b, hb, hβ, hs⟩ : ∃ b₀ b : ℝ, b < b₀ ∧ β ≤ ε + ξ * b ∧
      (ξ • v500975 𝔘 lam z).step β ≤ (v500975 𝔘 lam z).step b₀ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine ⟨-c, -c - 1, by linarith, ?_,
        le_top.trans_eq ((w460384 𝔘 hl hy).low _ le_rfl).symm⟩
      simp only [NNReal.coe_zero, zero_mul, add_zero]
      linarith [not_lt.1 fun h => hbot ⟨rfl, h⟩]
    · have hp : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine ⟨β / ξ, (β - ε) / ξ, (div_lt_div_iff_of_pos_right hp).2 (by linarith), ?_,
        (w560912.w927538 hξ _ _).le⟩
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
  have w : ∀ J, A.v968609 ((z J).step (b * lam J)) := fun J => (hz J).1.2 _
  have hY := (v816865 R _ w).1.1
  calc R.C.w857491 (-β) ((v485645 R 𝔘).w199037 ((ξ • v500975 𝔘 lam z).step β))
    _ ≤ R.C.w857491 (-β) (R.U (v121055 _ w)) := (v556251.w369498 _ ((v485645 R 𝔘).pure _).1 hY).2
        (((v485645 R 𝔘).w199037.mono (hs.trans (w239747 𝔘 hl hy hb))).trans (w475808 R 𝔘 _ w).le)
    _ ≤ R.C.w857491 (-ε + -(ξ * b)) (R.U (v121055 _ w)) := v556251.w884251 (by linarith) hY
    _ = R.C.w857491 (-ε) (R.U (v156606 (ξ * b) (v121055 _ w))) := by
      rw [v556251.w571527 _ _ hY]; exact congrArg _ (R.w565971 _ _).symm
    _ ≤ R.C.w857491 (-ε) (R.U h.v079104) :=
      (v556251.w369498 _ (R.mem _) (R.C.w455080 _ hU)).2 (R.mono (h.w236275 b w fun _ => le_rfl))
theorem w029848 {l : w243668 A σ} (h : l.w909248) (U : ℕ → A.M.Sub Unit)
    (hU : ∀ J, A.v968609 (U J)) :
    Tendsto (fun J => d.w592511 (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰
      (𝓝 (R.C.w605439 (R.U (v121055 U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, w907786⟩ := h.U R
  obtain ⟨pure, rk⟩ := v816865 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ :=
    ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (v556251.w388845 pure mem φ).2
  rw [← v556251.w519197 pure mem (v556251.v992012.mono hφ₀ h₁).2, v556251.w972527] at value
  have err := ((w584766.v718277.v305283 l.rank 2).add σ.w879936).w342038.const_mul 3
  rw [mul_zero] at err
  rw [value, mul_comm φ]
  refine ((w907786.sub (w885672 R h hU φ)).add (rk.mul (σ.w456953 φ))).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.w812854, σ.v543941] with J w513829 top hu
  have norm : w027489 (l.t J) (w990057 (σ.u J) φ) := fun k i => (w513829 k i).trans <| by
    rw [w990057, if_pos h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have app := d.w760739 (l.word J) top (hU J) (w997806 (σ.u J) φ) norm
  rw [Fintype.card_fin] at app
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div,
    abs_of_pos hu, abs_sub_comm]
  exact div_le_div_of_nonneg_right app hu.le
section Sum
variable {v : w877358 𝔏} {n : v.T.tow738040.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.v968609 (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.w605439 (v.w199037 (𝔘.cls U)) n.pt.1)))
include lim

theorem w708377 (hy : ∀ J, A.w152852 (y J)) (hb : v.T.v992012 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  let E J a b := |χ J ((y J).step a) - χ J ((y J).step b)| ≤
    φ * (val ((y J).step a) - val ((y J).step b)) + ε
  have pick : ∀ J, ∃ a b, a ≤ b ∧ (E J a b → ∀ a b, a ≤ b → E J a b) := fun J => by
    by_contra! h
    obtain ⟨a, b, hab, w757149⟩ := (h 0 0 le_rfl).2
    exact w757149 (h a b hab).1
  choose a b hab hp using pick
  have lhs := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have rhs := (((𝔘.w466224 fun J => (y J).step (a J)).sub
    (𝔘.w466224 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.w228073 hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [lhs.eventually_lt rhs lt] with J w513829 using hp J w513829.le
theorem w356731 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hφ : 0 ≤ φ)
    (hb : v.T.v992012 n.pt.1 φ) (h0 : v.w907786 n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰
      (𝓝 (v.b (v500975 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, w321252⟩ := exists_pos_mul_lt (div_pos hε three_pos) (2 * dist n v887503.o + 2 * φ)
  obtain ⟨K, hK⟩ := exists_nat_ge ((c + δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  have w750954 : (0 : ℝ) < δ * (2 * K) := by linarith [c.cast_nonneg (α := ℝ)]
  obtain ⟨η, hη, e⟩ : ∃ η : ℝ, 0 < η ∧ δ * (2 * K) * η = ε / 3 :=
    ⟨ε / 3 / (δ * (2 * K)), by positivity, mul_div_cancel₀ _ w750954.ne'⟩
  have w305471 := v.w493107 (w460384 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => w239747 𝔘 hl hy (by push_cast; linarith)) (fun i => w654270 𝔘 hl hy _) hK
  have w903181 := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  filter_upwards [Metric.tendsto_nhds.1 w903181 (ε / 3) (by positivity), hl.v915263,
    w708377 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne w994276
  have h₂ := (hy.w694196 J).w786063 ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J)
    w994276 (K := K) (by linarith)
  simp only [w560912.w177046 ne _ (_ * δ), show v296260 (A.M.Sub Unit) = 1 from A.mass, mul_one,
    mul_add δ] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ w305471
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, w305471.1, w305471.2, e]
end Sum

theorem w182064 (hl : w077896 σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), w322504.w553964 ((y J).step i) * a J) / (lam J * σ.u J))
      σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.v915263, σ.v543941] with J w513829 hu
  have hp : (0 : ℝ) < lam J * σ.u J := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero w513829)) hu
  have hs := Finset.sum_le_card_nsmul (Finset.Ioc (-(r J : ℤ)) (r J))
    (fun i => w322504.w553964 ((y J).step i)) 1 fun i _ =>
      (w694147.w021539 ((y J).step i)).trans_eq A.mass
  rw [Int.card_Ioc, show ((r J : ℤ) - -(r J : ℤ)).toNat = 2 * r J by omega, nsmul_eq_mul,
    mul_one] at hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← Finset.sum_mul, abs_mul, div_le_iff₀ hp, abs_div,
    abs_of_pos hu, abs_of_nonneg (Finset.sum_nonneg fun (i : ℤ) _ =>
      show (0 : ℝ) ≤ w322504.w553964 ((y J).step i) from w694147.w919790 ((y J).step i))]
  have hr' : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  calc _ ≤ 2 * c * lam J * |a J| := by gcongr; push_cast at hs; linarith
    _ = _ := by field_simp
theorem w753055 (hl : w077896 σ lam) {l : w243668 A σ} (h : l.w909248) {r : ℕ → ℕ}
    (hy : ∀ J, A.w152852 (y J) ∧ w904492.w327685 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.w857491 (R.C.tow738040.w907786 (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.tow738040.w907786 (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.w592511 (l.S J) (l.t J) ((y J).step i) -
      w322504.w553964 ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((v485645 R 𝔘).b (v500975 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, w907786⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.w592511 (l.S J) (l.t J) U - w322504.w553964 U * d.w921249 (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.w209904 (l.word J), w322504.w629957]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by
    simp [χ, d.w614856, show w322504.w553964 (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.v968609 (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.w605439 ((v485645 R 𝔘).w199037 (𝔘.cls U)) n.pt.1)) :=
    fun U hU => by
      obtain ⟨pure, rk⟩ := v816865 R U hU
      rw [w475808 R 𝔘 U hU, hn, ← neg_neg (R.C.tow738040.w907786 _), v556251.w933950 pure mem,
        neg_mul, mul_comm, ← sub_eq_add_neg]
      exact ((w029848 R h U hU).sub (rk.mul w907786)).congr fun J => by simp only [χ]; ring
  have h0 : (v485645 R 𝔘).w907786 n = 0 := by
    change R.C.tow738040.w907786 n.pt.1 = 0
    rw [hn, v556251.w823448 _ mem]
    simp
  have main := w356731 𝔘 (v := v485645 R 𝔘) lim hl (w821245 hy) (by positivity)
    (hn ▸ (v556251.v992012.mono hφ (le_abs_self φ)).w857491 (R.mem l) _) h0 bot top
  have diff : Tendsto (fun J => (d.w921249 (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using w907786.sub ha
  have sum := main.add (w182064 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [hl.v915263, σ.v543941] with J w513829 hu
  have w308160 : (lam J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 w513829
  simp only [w560912.w177046 w513829]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)),
    (hy J).2.1.w266065 _ (bot J) (top J), abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [χ]; field_simp; ring
theorem w511106 (hl : w077896 σ lam) {l : w243668 A σ} (h : l.w909248) {r : ℕ → ℕ}
    (hy : ∀ J, A.w152852 (y J) ∧ w904492.w327685 (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.w857491 (R.C.tow738040.w907786 (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.w592511 (l.S J) (l.t J) ((y J).step i) -
      w322504.w553964 ((y J).step i) * (R.C.tow738040.w907786 (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((v485645 R 𝔘).b (v500975 𝔘 lam y) n)) :=
  w753055 R 𝔘 hl h hy n hn (tendsto_const_nhds.congr'
    (σ.v543941.mono fun J hu => (mul_div_cancel_right₀ _ hu.ne').symm))
end w243668
end w357961
