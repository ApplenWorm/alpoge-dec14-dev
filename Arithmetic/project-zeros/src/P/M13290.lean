module
public import P.M29038
public import P.M79874
public import P.M01645
public import P.M29024
public import P.M77331
public import P.M14359
public import P.M17602
public import P.M28661
public import P.M17797
public import P.M79179

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

theorem w937429 {U : Set ℝ} (hUI : U ⊆ v383305 p) (μ : ℝ) : w868153 U μ ≤ (p : ℝ≥0) := by
  unfold w868153
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

theorem w591781 {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) : w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · show t • a m μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB m μ)
  · show t • a (m + 1) μ ≤ t • a m μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd m μ)
  · show t • a m = 0
    rw [hz m hm', _root_.smul_zero]

theorem w918498 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : w228431 n y) : w192414 n (w908345 y U) := by
  intro i
  refine ⟨fun m => (measurable_real_toNNReal.indicator hU).const_smul (y i m),
    ⟨y i 0 * p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show y i m • w868153 U μ ≤ y i 0 * p
    rw [smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.zero_le m)) (w937429 hUI μ)
  · show y i (m + 1) • w868153 U μ ≤ y i m • w868153 U μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.le_succ m)) le_rfl
  · show y i m • w868153 U = 0
    rw [hy.2 i m hm, _root_.zero_smul]

theorem w607347 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) : w192414 n (v993865 r n (w868153 U)) := by
  intro i
  have hb : w883580.w849085 n (w883580.Cone.w398937 n (w868153 U)) :=
    w883580.Cone.w447364 (measurable_real_toNNReal.indicator hU) ⟨p, w937429 hUI⟩ le_rfl
  show w883580.w849085 n ((r - (i : ℕ)) • w883580.Cone.w398937 n (w868153 U))
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  exact w591781 hb _

variable {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w875448 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (g : w328301) (v : ℤ) :
    g • w085783 S n a Z v = w085783 S n a (w205776 g Z) v := by
  unfold w085783
  rw [(w883580.Cone.w339247 S ha).eqv g _ (w137077.w954222 w512847 _)]
  rfl

theorem w341549 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (g : w328301) :
    g • w541456 S n a Z = w541456 S n a (w205776 g Z) := by
  unfold w541456
  exact (w883580.Cone.w339247 S fun i => ha (Fin.rev i)).eqv g Z w512847

theorem w334458 {a : w228079 r} (ha : w192414 n a) (w512847 : w369767 Z) (g : w328301) (v : v617641) :
    g • w497057 S n a Z v = w497057 S n a (w205776 g Z) v := by
  cases v with
  | none => exact w341549 S ha w512847 g
  | some v => exact w875448 S ha w512847 g v

theorem w194819 (g : w328301) (η : w250134 p W.M) (s : OnePoint (w702044 p)) :
    (w628217.hom (W.act.hom g) (W.w610832 g Unit) η).v892529 s = g • η.v892529 s := by
  rw [w628217.w884748]
  rfl

theorem w066973 (g : w328301) (η : w250134 p W.M) (s : OnePoint (w702044 p)) (z : W.M.F) :
    w628217.v748064 s (g • z) (w628217.hom (W.act.hom g) (W.w610832 g Unit) η) = w628217.v748064 s z η :=
  w628217.w199524 η s z (W.act.hom g) (W.w610832 g Unit)

theorem w258701 (g : w328301) (z : W.M.F) :
    w628217.hom (W.act.hom g) (W.w610832 g Unit) (w628217.w220534 _ z : w250134 p W.M) = (w628217.w220534 _ (g • z) : w250134 p W.M) :=
  w628217.w028829 _ _ fun s => by rw [w194819, w628217.w714518, w628217.w714518]

theorem w919171 (g : w328301) (η η' : w250134 p W.M) :
    w530770 (w628217.hom (W.act.hom g) (W.w610832 g Unit) η) (w628217.hom (W.act.hom g) (W.w610832 g Unit) η') = w530770 η η' := by
  unfold w628217.hom
  exact w560912.w008466 _ _ _ (w775528.w646605 _ _) η η'

theorem w433742 (g : w328301) (η : w250134 p W.M) : w225675 (w628217.hom (W.act.hom g) (W.w610832 g Unit) η) = w225675 η := by
  unfold w628217.hom
  exact (w560912.w023146 _ _ _ η η).2

theorem w020113 (g : w328301) (z : W.M.F) (η : w250134 p W.M) :
    w530770 (w628217.w220534 _ (g • z) : w250134 p W.M) (w628217.hom (W.act.hom g) (W.w610832 g Unit) η) = w530770 (w628217.w220534 _ z) η := by
  rw [← w258701, w919171]

theorem w786773 (g : w328301) (u : W.M.F) (η : w250134 p W.M) :
    w530770 (w628217.w220534 _ u : w250134 p W.M) (w628217.hom (W.act.hom g) (W.w610832 g Unit) η) = w530770 (w628217.w220534 _ (g⁻¹ • u)) η := by
  rw [← w020113 g (g⁻¹ • u) η, smul_inv_smul]

theorem w161759 (g : w328301) (η : w250134 p W.M) : (w628217.hom (W.act.hom g) (W.w610832 g Unit) η).v593690 ≤ η.v593690 := by
  unfold w628217.v593690 w628217.hom
  refine lintegral_mono fun a => ?_
  rw [w560912.w040377]
  exact w775528.w642733 _ _ _

theorem w462831 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {Z Z' : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) {g : w328301}
    (hg : w205776 g Z = Z') {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 n c) {η : w250134 p W.M}
    (hη : w769085 S n U Z v₀ c η) : w769085 S n U Z' v₀ c (w628217.hom (W.act.hom g) (W.w610832 g Unit) η) := by
  subst hg
  have w251034 : ∀ {y : Fin (r + 1) → ℕ → ℝ≥0}, w228431 n y → w192414 n (w908345 y U) := fun hy => w918498 hU hUI hy
  have hD := w161759 g η
  refine ⟨ne_top_of_le_ne_top hη.w361703 hD, fun s => ?_, fun u hu => ?_, fun B => ?_, ?_, fun y hy hgy => ?_,
    fun w328243 => ?_, fun hf => ?_, fun hf x hx => ?_, fun hf y hy hfy hgy => ?_, fun hf y hy hfy v => ?_,
    fun hi v => ?_, fun hi v y hy hgy => ?_⟩
  · rw [w194819]
    exact (hη.fix s).smul g
  · rw [w786773 g]
    obtain ⟨I, hI⟩ := hu
    exact hη.pos _ ((hI.smul g⁻¹).w982659 ((w063112.w977788 I).w205776 g⁻¹))
  · rw [w786773 g, show g⁻¹ • B.v480196 W = (B.move g⁻¹).v480196 W from (mul_smul g⁻¹ B.g _).symm]
    exact hη.neg _
  · rw [w433742]
    exact hη.w803044
  · rw [← w875448 S (w251034 hy) w512847, w066973]
    exact hη.con y hy hgy
  · rw [w194819, hη.fib w328243, w875448 S (w251034 hc) w512847]
  · exact (ENNReal.toReal_mono hη.w361703 hD).trans (hη.dg hf)
  · rw [← w341549 S (w607347 hU hUI) w512847, ← smul_comm g x, w066973]
    exact hη.w459321 hf x hx
  · rw [← w341549 S (w251034 hy) w512847, w066973]
    exact hη.w171322 hf y hy hfy hgy
  · rw [← w334458 S (w251034 hy) w512847, w020113]
    exact hη.gen hf y hy hfy v
  · rw [w194819, hη.w899386 hi v, w334458 S (w251034 hc) w512847]
  · rw [← w875448 S (w251034 hy) w512847, w066973]
    exact hη.w404222 hi v y hy hgy

end w920300.w047857.w365845
