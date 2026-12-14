module

public import P.M80661
import P.M36795
import P.M61418

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {K : Type} [Field K] (W : w058570 K) {Γ Δ Θ : Type}

open Classical in
def v036057 (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : w406324 u then w831599 (w886509 h.choose) (u ⊞₂ θ • w457746 W h.choose) else u
open Classical in
def v551651 [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (w131897 → Γ) → W.M.F) (E : w131897 → Γ) : W.M.F :=
  if h : ∃ E' : w131897 → Γ, w369767 (v908891 E E') then w831599 E (y h.choose ⊞₂ l • w851296 W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem w037871 {I : Finset v642603} {u : W.M.F} (hu : w406324 u) (hI : w964890 I u) (θ : ℝ≥0) :
    v036057 W θ u = w831599 (w886509 I) (u ⊞₂ θ • w457746 W I) := by
  rw [v036057, dite_eq_left hu]
  exact w114564.w463410 (hu.choose_spec.w658189 (w114564.w866709 _)) hI θ
omit [W.IsDense] in
private theorem w406324.g {u : W.M.F} (hu : w406324 u) (g : w328301) : w406324 (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).w982659 ((w824000 I).1.w205776 g)
omit [W.IsDense] in
private theorem w942176 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    w704569 Z Z' ∧ w704569 Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem w918049 (g : w328301) {u : W.M.F} (hu : w406324 u) (θ : ℝ≥0) : g • v036057 W θ u = v036057 W θ (g • u) := by
  obtain ⟨J, w513829⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := w513829.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.w658189 (w114564.w866709 I)).mono (Finset.subset_union_left (s₂ := J))
  have w118672 := w942176 ((w651897 g (w886509 (I ∪ J))).trans (hg.w901088.1.trans (w787874 _).symm))
  rw [w037871 hu on, w037871 (hu.g g) (on.renaming hg), w622988, w497732, smul_comm, w114564.w337849 hg,
    w542026 w118672.1 w118672.2]
theorem w705388 {B : w036615} {T : w131897 → Γ} (hB : B.Is T) {u : W.M.F} (hu : v050344 T u) (θ : ℝ≥0) :
    v036057 W θ u = w831599 T (u ⊞₂ θ • B.v480196 W) := by
  have plus := (hu.w982659 hB.v807956).g B.g⁻¹
  have w118672 := w942176 ((w651897 B.g (w886509 B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (v036057 W θ u), w918049 _ (hu.w982659 hB.v807956), w037871 plus (hu.on hB.ge), w622988, w497732,
    smul_inv_smul, smul_comm, w542026 w118672.1 w118672.2, w036615.v480196]
theorem w538842 {u u' : W.M.F} (hu : w406324 u) (hu' : w406324 u') (θ : ℝ≥0) :
    dist (v036057 W θ u) (v036057 W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, w513829⟩ := id hu'
  rw [w037871 hu ((hI.w658189 (w114564.w866709 I)).mono (Finset.subset_union_left (s₂ := J))),
    w037871 hu' ((w513829.w658189 (w114564.w866709 J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((w576907 ((w140289 _).1.w014900 (w140289 _).2)).dist_le_mul _ _).trans ?_
  simpa using w933315 u (θ • w457746 W (I ∪ J)) u' (θ • w457746 W (I ∪ J))
theorem w250583 {Z : w131897 → Γ} (w512847 : Loc Z) {u : W.M.F} (hu : v050344 Z u) (θ : ℝ≥0) : v050344 Z (v036057 W θ u) :=
  fun g hg => by rw [w918049 g (hu.w982659 w512847), hu g hg]

private theorem w911498 {B : w036615} {T₁ : w131897 → Γ} {Z : w131897 → Δ} (hB : B.Is T₁) (w512847 : B.w490609 Z) {u₁ w188269 : W.M.F}
    (h₁ : v050344 T₁ u₁) (h₂ : v050344 Z w188269) (θ : ℝ≥0) (n₁ : w521195 u₁) (n₁' : w521195 (v036057 W θ u₁)) :
    dist (v036057 W θ (u₁ ⊞₂ w188269)) (v036057 W θ u₁ ⊞₂ v036057 W θ w188269) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.v480196 W) (v036057 W θ u₁) * w225675 (w962033 (v036057 W θ w188269)) := by
  obtain ⟨A, hA⟩ := (w512847.1.w205776 B.g⁻¹).w086469
  have w511153 : v187697 B.I ≤ Setoid.ker (w205776 B.g⁻¹ Z) := by
    rw [← v973332.w529775 B.g.1, w651897, ← v973332.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact w512847.2
  have w123209 : w964890 B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have w442274 : w964890 (A \ B.I) (B.g⁻¹ • w188269) :=
    (h₂.smul B.g⁻¹).w658189 (w736670.2 ((w183232 A B.I).le.trans (sup_le hA w511153)))
  have p₁ := h₁.w982659 hB.v807956
  have p₂ := h₂.w982659 w512847.1
  have p : w406324 (u₁ ⊞₂ w188269) := v050344.w982659 ((w140289 _).1.box _ (h₁.mono (w894829.w918754 T₁ Z)) _
    (h₂.mono (w894829.w240671 T₁ Z))) (hB.v807956.v908891 w512847.1)
  have on : w964890 (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • w188269) := (w070183 _).1.box
    _ (w123209.mono Finset.subset_union_left) _ (w442274.mono Finset.subset_union_right)
  have key := w114564.w421930 Finset.disjoint_sdiff w123209 w442274 θ (n₁.g _)
    (by rw [← w037871 (p₁.g _) w123209, ← w918049 _ p₁]; exact n₁'.g _)
  have neg : θ • w457746 W B.I = B.g⁻¹ • θ • B.v480196 W := by rw [smul_comm, w036615.v480196, inv_smul_smul]
  rwa [← w037871 (w497732 B.g⁻¹ u₁ w188269 ▸ p.g B.g⁻¹) on, ← w037871 (p₁.g _) w123209, ← w037871 (p₂.g _) w442274, ← w497732,
    ← w918049 _ p, ← w918049 _ p₁, ← w918049 _ p₂, neg, ← w497732, ← w497732, _root_.dist_smul, _root_.dist_smul,
    (w406459 _ _).1] at key
theorem w610286 [Fintype Γ] {T₁ : w131897 → Γ} {Z : w131897 → Δ} (hT : w369767 T₁) (h : Indep T₁ Z) {u₁ w188269 : W.M.F}
    (h₁ : v050344 T₁ u₁) (h₂ : v050344 Z w188269) (θ : ℝ≥0) (n₁ : w521195 u₁) (n₁' : w521195 (v036057 W θ u₁)) :
    dist (v036057 W θ (u₁ ⊞₂ w188269)) (v036057 W θ u₁ ⊞₂ v036057 W θ w188269) ^ 2 ≤
      2 * (w225675 u₁ + θ * √(H T₁)) * w225675 (w962033 (v036057 W θ w188269)) := by
  obtain ⟨B, hB, w512847⟩ := hT.w503276 h
  refine (w911498 hB w512847 h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (w603083 _))
  have neg : w225675 (B.v480196 W) = √(H T₁) := by
    rw [(w098175 B.w224517).1, hB.top, ← w761826 (W := W) hT.1, Real.sqrt_sq (w603083 _)]
  have w881442 := dist_triangle_left (u₁ ⊞₂ θ • B.v480196 W) 0 u₁
  rw [w809199, w889675, neg, add_comm] at w881442
  rw [w705388 hB h₁]
  exact (w655158 ((w140289 T₁).1.w014900 (w140289 T₁).2) _ (w140289 T₁).1.zero).trans w881442
theorem w051627 [Fintype Γ] {T₁ : w131897 → Γ} {Z : w131897 → Δ} (hT : w369767 T₁) (h : Indep T₁ Z) {w188269 : W.M.F} (h₂ : v050344 Z w188269)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : v036057 W θ (ϱ • w851296 W T₁ ⊞₂ w188269) = (ϱ - θ) • w851296 W T₁ ⊞₂ v036057 W θ w188269 := by
  obtain ⟨B, hB, w512847⟩ := hT.w503276 h
  have fix : ∀ c : ℝ≥0, v050344 T₁ (c • w851296 W T₁) := fun c => (w140289 T₁).1.smul c _ (w866599 hT.1)
  have level : ϱ • w851296 W T₁ ⊞₂ θ • B.v480196 W = (ϱ - θ) • w851296 W T₁ := by
    have := ((w858241 _ _).w920465 (B.w224517 (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, w305512, w305512, hB.top] at this
  have w145985 : v036057 W θ (ϱ • w851296 W T₁) = (ϱ - θ) • w851296 W T₁ := by
    rw [w705388 hB (fix ϱ), level]
    exact w999090 ((w140289 T₁).1.w014900 (w140289 T₁).2) (fix _)
  have key := w911498 hB w512847 (fix ϱ) h₂ θ ((w386961 hT.1).smul ϱ) (w145985 ▸ (w386961 hT.1).smul _)
  rw [level, w145985, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem w738480 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : w131897 → Γ} (h : w369767 (v908891 E E'))
    (g : w328301) : g • w831599 E (y E' ⊞₂ l • w851296 W fun ω => E ω + E' ω) =
      w831599 (w205776 g E) (y (w205776 g E') ⊞₂ l • w851296 W fun ω => w205776 g E ω + w205776 g E' ω) := by
  rw [w622988, w497732, hy g E' (w250976.1 h).2.1, smul_comm,
    w700113 g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem w295944 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    v551651 W l y E = w831599 E (y E' ⊞₂ l • w851296 W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : w131897 → Γ, w369767 (v908891 E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := w250976.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := w250976.1 h
  obtain ⟨g, move, keep⟩ := w894829.w855205 u₀ u i₀.symm i.symm
  have := w738480 hy l ex.choose_spec g
  rw [move, keep] at this
  rw [v551651, dite_eq_left ex, ← this]
  exact ((w304560 (w140289 E).1 (w140289 E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem w325495 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (v551651 W l y) := fun g E hE => by
  obtain ⟨E', w745764, ind⟩ := w264918 Γ hE.1
  have h := w250976.2 ⟨hE, w745764, ind.symm⟩
  rw [w295944 hy l h, w738480 hy l h, w295944 hy l (E := w205776 g E) (E' := w205776 g E') (h.w205776 g)]

private theorem w343650 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : w131897 → Γ} (t : w894829.v810589 A D E')
    (w745764 : w369767 E') : l • w851296 W D ⊞₂ v551651 W l y A =
      w831599 (v908891 D A) (y E' ⊞₂ l • w851296 W (v908891 D fun ω => A ω + E' ω)) := by
  have sum : w704569 (fun ω => A ω + E' ω) (v908891 A E') := w894829.w733382 (fun p : Γ × Γ => p.1 + p.2) (v908891 A E')
  have n := (w386961 (W := W) t.w947007.1).smul l
  have w900527 : v050344 D (l • w851296 W D) := (w140289 D).1.smul l _ (w866599 t.w947007.1)
  have w971534 : v050344 (v908891 A E') (y E') := (hy.v062926 w745764).mono (w894829.w240671 A E')
  have w461042 : v050344 (v908891 A E') (l • w851296 W fun ω => A ω + E' ω) :=
    (w140289 _).1.smul l _ ((w866599 (t.w638548.2.1.w966344 sum)).mono sum)
  rw [w295944 hy l (w250976.2 ⟨t.w368121, w745764, t.w433327⟩),
    ← w680648 t.w638548 (w894829.w918754 A E') n w900527 ((w140289 _).1.box _ w971534 _ w461042), w661912 (y E'),
    (w408906 t.w638548 n w900527 w461042 w971534).2, ← w658576, ← (w878789 (t.w638548.mono (w894829.w656511 D) sum)).1, w661912]
theorem w050165 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Le (v551651 W l y) fun E => l • w851296 W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := w250976.1 h
  obtain ⟨E', w745764, w545244⟩ := w264918 Γ h.1
  have t : w894829.v810589 E D E' := ⟨hE, hD, (w545244.v084743 ind).2.mono (w894829.w656511 E)
    (w894829.w733382 Prod.swap (v908891 E' D)), (w894829.w067952 w545244).symm⟩
  have w381272 : ∀ A : w131897 → Γ, w704569 (v908891 D fun ω => A ω + D ω) (v908891 D A) ∧
      w704569 (v908891 D A) (v908891 D fun ω => A ω + D ω) := fun A =>
    ⟨w894829.w733382 (fun p : Γ × Γ => (p.1, p.2 + p.1)) (v908891 D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [w661912, w661912 (v551651 W l y E), w343650 hy l t w745764, w343650 hy l (t.left Prod.fst) w745764, sum,
    w542026 (w381272 E).1 (w381272 E).2, w715882 (w381272 fun ω => E ω + E' ω).1 (w381272 _).2]

end w357961.w080701
