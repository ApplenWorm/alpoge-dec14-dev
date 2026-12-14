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
  if h : ∃ E' : w131897 → Γ, w369767 (v908891 E E') then
    w831599 E (y h.choose ⊞₂ l • w851296 W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem w031823 {Γ' Δ' : Type} {Z : w131897 → Γ'} {Z' : w131897 → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : v050344 Z y ↔ v050344 Z' y :=
  ⟨fun hy => v050344.mono hy fun _ _ e => Setoid.ker_def.1 (h.ge (Setoid.ker_def.2 e)),
    fun hy => v050344.mono hy fun _ _ e => Setoid.ker_def.1 (h.le (Setoid.ker_def.2 e))⟩

private theorem w574264 {Γ' Δ' : Type} {Z : w131897 → Γ'} {Z' : w131897 → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : w831599 Z v = w831599 Z' v :=
  congrArg (v767560.proj · v) (Set.ext fun _ => w031823 h)

private theorem w780517 (g : w328301) (x : W.M.F) : w225675 (g • x) = w225675 x := by
  have h0 := w027568 W g 0 (0 : W.M.F)
  simp only [w903466.zero_smul'] at h0
  simpa [w225675, h0] using _root_.dist_smul g x (0 : W.M.F)

private theorem w821877 {I J : Finset v642603} {x y : W.M.F} (hx : v050344 (w886509 I) x)
    (hy : v050344 (w886509 J) y) : v050344 (w886509 (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [w497732, v050344.mono hx (w114564.w945478 Finset.subset_union_left) g hg,
    v050344.mono hy (w114564.w945478 Finset.subset_union_right) g hg]

private theorem w366773 {I : Finset v642603} {x : W.M.F} (hx : v050344 (w886509 I) x) : w964890 I x :=
  v050344.w658189 hx (w114564.w866709 I)

private theorem w890222 {Γ' : Type} (Z : w131897 → Γ') : w248633 {y : W.M.F | v050344 Z y} :=
  w848504.w014900 (w140289 (X := W.M.F) Z).1 (w140289 (X := W.M.F) Z).2

private theorem w217797 {Z : w131897 → Δ} {x : W.M.F} (hx : v050344 Z x) (c : ℝ≥0) : v050344 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem w196662 [Fintype Γ] {T₁ : w131897 → Γ} {Z : w131897 → Δ} (hT : w369767 T₁)
    (h : Indep T₁ Z) : ∃ (g : w328301) (I J : Finset v642603), Disjoint I J ∧
      w851296 W T₁ = g • w851296 W (w886509 I) ∧ (∀ u : W.M.F, v050344 T₁ u → v050344 (w886509 I) (g⁻¹ • u)) ∧
      ∀ u : W.M.F, v050344 Z u → v050344 (w886509 J) (g⁻¹ • u) := by
  obtain ⟨B, hB, w512847⟩ := w369767.w503276 hT h
  have hZ' : (w036615.v114596 B.I).w490609 (w205776 B.g⁻¹ Z) := by
    rw [← w063112.w965917 B]
    exact w063112.w968837 w512847 _
  obtain ⟨J, w513829⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← w036615.Is.top hB, w036615.v385934],
    fun u hu => v050344.mono (v050344.smul hu _)
      (w114564.w106474 (w063112.w963161 ?_)),
    fun u hu => v050344.mono (v050344.smul hu _) (w114564.w106474 (w736670.2 ?_))⟩
  · rw [← w063112.w965917 B]
    exact w063112.w745077 hB _
  · show w253013 (J \ B.I) ≤ _
    rw [w183232]
    exact sup_le (w736670.1 w513829) hZ'.2

private theorem w866197 [Fintype Γ] [AddCommGroup Γ] {y : (w131897 → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) (g : w328301) :
    g • w831599 E (y E' ⊞₂ l • w851296 W fun ω => E ω + E' ω) =
      w831599 (w205776 g E) (y (w205776 g E') ⊞₂ l • w851296 W fun ω => w205776 g E ω + w205776 g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [w622988, w497732, hy g E' (w250976.1 h).2.1, smul_comm g l, w700113 g hloc]
  rfl

private theorem w325399 {Δ' Γ' Γ'' : Type} {D : w131897 → Δ'} {f : w131897 → Γ'} {f' : w131897 → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    w704569 (v908891 D f) (v908891 D f') ∧ w704569 (v908891 D f') (v908891 D f) := by
  constructor <;> intro ω ω' he <;> simp only [v908891, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem w155427 {I : Finset v642603} {u : W.M.F} (hu : v050344 (w886509 I) u) (θ : ℝ≥0) :
    v036057 W θ u = w831599 (w886509 I) (u ⊞₂ θ • w457746 W I) := by
  have h : w406324 u := ⟨I, hu⟩
  simpa only [v036057, h, ↓reduceDIte] using
    w114564.w463410 (w366773 h.choose_spec) (w366773 hu) θ

theorem w918049 (g : w328301) {u : W.M.F} (hu : w406324 u) (θ : ℝ≥0) :
    g • v036057 W θ u = v036057 W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := w063112.w181075 (w063112.w977788 I₀) g
  have w564648 : Renaming (g : Equiv.Perm w131897) (I₀ ∪ I₁) := hg.mono Finset.subset_union_right
  have w556180 : v050344 (w886509 (I₀ ∪ I₁)) u := v050344.mono h₀ (w114564.w945478 Finset.subset_union_left)
  have w441061 : Setoid.ker (w205776 g (w886509 (I₀ ∪ I₁))) = Setoid.ker (w886509 (I₀ ∪ I₁)) :=
    (Renaming.w901088 w564648).1
  rw [w155427 w556180, w155427 ((w031823 w441061).1 (v050344.smul w556180 g)),
    w622988, w497732, smul_comm g θ, w114564.w337849 w564648, w574264 w441061]

theorem w705388 {B : w036615} {T : w131897 → Γ} (hB : B.Is T) {u : W.M.F} (hu : v050344 T u) (θ : ℝ≥0) :
    v036057 W θ u = w831599 T (u ⊞₂ θ • B.v480196 W) := by
  have w441061 : Setoid.ker (w205776 B.g (w886509 B.I)) = Setoid.ker T := hB.symm
  have w573381 : v050344 (w886509 B.I) (B.g⁻¹ • u) := by
    simpa [w205776, Equiv.Perm.inv_def, Function.comp_assoc] using
      v050344.smul ((w031823 w441061).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← w918049 B.g ⟨B.I, w573381⟩ θ, w155427 w573381, w622988, w497732,
    smul_comm B.g θ, w574264 w441061]
  rfl

theorem w538842 {u u' : W.M.F} (hu : w406324 u) (hu' : w406324 u') (θ : ℝ≥0) :
    dist (v036057 W θ u) (v036057 W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [w155427 (I := I ∪ I') (v050344.mono hI (w114564.w945478 Finset.subset_union_left)),
    w155427 (I := I ∪ I') (v050344.mono hI' (w114564.w945478 Finset.subset_union_right))]
  refine ((w576907 (w890222 (w886509 (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using w933315 u (θ • w457746 W (I ∪ I')) u' (θ • w457746 W (I ∪ I'))

theorem w250583 {Z : w131897 → Γ} (w512847 : Loc Z) {u : W.M.F} (hu : v050344 Z u) (θ : ℝ≥0) :
    v050344 Z (v036057 W θ u) := by
  intro g hg
  rw [w918049 g (v050344.w982659 hu w512847) θ, hu g hg]

theorem w610286 [Fintype Γ] {T₁ : w131897 → Γ} {Z : w131897 → Δ} (hT : w369767 T₁) (h : Indep T₁ Z)
    {u₁ w188269 : W.M.F} (h₁ : v050344 T₁ u₁) (h₂ : v050344 Z w188269) (θ : ℝ≥0) (n₁ : w521195 u₁)
    (n₁' : w521195 (v036057 W θ u₁)) : dist (v036057 W θ (u₁ ⊞₂ w188269)) (v036057 W θ u₁ ⊞₂ v036057 W θ w188269) ^ 2 ≤
      2 * (w225675 u₁ + θ * √(H T₁)) * w225675 (w962033 (v036057 W θ w188269)) := by
  obtain ⟨g, I, J, hd, hF, hI, w513829⟩ := w196662 (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g w188269
  have t₁ : v050344 (w886509 I) v₁ := by simpa only [inv_smul_smul] using hI _ h₁
  have t₂ : v050344 (w886509 J) v₂ := by simpa only [inv_smul_smul] using w513829 _ h₂
  have hu' : w521195 v₁ := by simpa only [inv_smul_smul] using w521195.g n₁ g⁻¹
  have hc' : w521195 (v036057 W θ v₁) := by
    simpa only [← w918049 g ⟨_, t₁⟩ θ, inv_smul_smul] using w521195.g n₁' g⁻¹
  rw [← w497732, ← w918049 g ⟨_, w821877 t₁ t₂⟩ θ, ← w918049 g ⟨_, t₁⟩ θ, ← w918049 g ⟨_, t₂⟩ θ,
    ← w497732, _root_.dist_smul, (w406459 _ _).1, w780517, w155427 (w821877 t₁ t₂),
    w155427 t₁, w155427 t₂]
  rw [w155427 t₁] at hc'
  have hn : w225675 (w457746 W I) = √(H T₁) := by
    rw [(w098175 (w616543 I)).1, ← w780517 g, ← hF, ← w761826 (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ w225675 (w851296 W T₁) from dist_nonneg)]
  have hx : dist (v₁ ⊞₂ θ • w457746 W I) (w831599 (w886509 I) (v₁ ⊞₂ θ • w457746 W I)) ≤
      w225675 v₁ + θ * √(H T₁) := by
    refine (w655158 (w890222 (w886509 I)) _ t₁).trans ?_
    rw [dist_comm, w809199, w889675, hn]
    linarith [show 0 ≤ w225675 v₁ from dist_nonneg]
  refine (w114564.w421930 hd (w366773 t₁) (w366773 t₂) θ hu' hc').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) dist_nonneg

theorem w051627 [Fintype Γ] {T₁ : w131897 → Γ} {Z : w131897 → Δ} (hT : w369767 T₁) (h : Indep T₁ Z)
    {w188269 : W.M.F} (h₂ : v050344 Z w188269) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    v036057 W θ (ϱ • w851296 W T₁ ⊞₂ w188269) = (ϱ - θ) • w851296 W T₁ ⊞₂ v036057 W θ w188269 := by
  obtain ⟨g, I, J, hd, hF, -, w513829⟩ := w196662 (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g w188269
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := w063112.w977788 I
  have hfix : ∀ c : ℝ≥0, v050344 (w886509 I) (c • w851296 W (w886509 I)) := fun c g hg => by
    rw [w027568, w866599 hloc g hg]
  have w660186 : ∀ c : ℝ≥0, w521195 (c • w851296 W (w886509 I)) := w521195.smul (w386961 hloc)
  have t₂ : v050344 (w886509 J) v₂ := by simpa only [inv_smul_smul] using w513829 _ h₂
  have t := w821877 (hfix (d + θ)) t₂
  have hw : (d + θ) • w851296 W (w886509 I) ⊞₂ θ • w457746 W I = d • w851296 W (w886509 I) := by
    have e := (w478944.w920465 (w616543 I)
      (show w478944 (w851296 W (w886509 I)) (w457746 W I) 0 by simp [w903466.w478944]) d θ).2
    simpa only [w661912 (0 : W.M.F), w360789] using e
  have hw' : w831599 (w886509 I) ((d + θ) • w851296 W (w886509 I) ⊞₂ θ • w457746 W I) = d • w851296 W (w886509 I) := by
    rw [hw]; exact w999090 (w890222 (w886509 I)) (hfix d)
  have key := w114564.w421930 hd (w366773 (hfix (d + θ))) (w366773 t₂) θ (w660186 _)
    (by rw [hw']; exact w660186 d)
  rw [hw', hw, dist_self, mul_zero, zero_mul] at key
  have e := eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))
  have e₁ : ∀ c : ℝ≥0, c • w851296 W T₁ = g • (c • w851296 W (w886509 I)) := fun c => by rw [hF, w027568]
  rw [add_tsub_cancel_right, e₁, e₁, ← w497732, ← w918049 g ⟨_, t⟩ θ, ← w918049 g ⟨_, t₂⟩ θ, ← w497732,
    w155427 t, w155427 t₂, e]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem w295944 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : w131897 → Γ}
    (h : w369767 (v908891 E E')) : v551651 W l y E = w831599 E (y E' ⊞₂ l • w851296 W fun ω => E ω + E' ω) := by
  have hex : ∃ E', w369767 (v908891 E E') := ⟨E', h⟩
  rw [v551651, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, w745764, hI⟩ := w250976.1 h
  obtain ⟨-, w636585, hI₀⟩ := w250976.1 hex.choose_spec
  obtain ⟨g, hg, w090448⟩ := w894829.w855205 w636585 w745764 (Indep.symm hI₀) (Indep.symm hI)
  have key := w866197 hy l hex.choose_spec g
  obtain ⟨hc, w005232⟩ := w822078 (X := W.M.F) {g | w205776 g E = E}
  have hfix : v050344 E (w831599 E (y hex.choose ⊞₂ l • w851296 W fun ω => E ω + hex.choose ω)) :=
    (w304560 hc w005232 _).1
  rw [hg, w090448] at key
  rw [← key, hfix g w090448]

omit [W.IsDense] in
theorem w325495 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (v551651 W l y) := by
  intro g E hE
  obtain ⟨E', w745764, hI⟩ := w264918 Γ hE.1
  have h : w369767 (v908891 E E') := w250976.2 ⟨hE, w745764, Indep.symm hI⟩
  have hg : w369767 (v908891 (w205776 g E) (w205776 g E')) := w369767.w205776 h g
  rw [w295944 hy l h, w295944 hy l hg, w866197 hy l h g]

private theorem w343650 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : w131897 → Γ}
    (hC : w369767 C) (hD : w369767 D) (hE : w369767 E'') (h₁ : Indep E'' (v908891 D C)) (h₂ : Indep D C) :
    (l • w851296 W D) ⊞₂ v551651 W l y C =
      w831599 (v908891 D C) (y E'' ⊞₂ l • w851296 W (v908891 D fun ω => C ω + E'' ω)) := by
  have w745544 : Indep D (v908891 C E'') := Indep.mono (Indep.v084743 h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [v908891])
  have hp : w369767 (v908891 C E'') := w250976.2 ⟨hC, hE, Indep.symm
    (Indep.mono h₁ (fun _ _ h => h) (fun _ _ h => by simp_all [v908891]))⟩
  have hS : w704569 (fun ω => C ω + E'' ω) (v908891 C E'') := fun _ _ h => by simp_all [v908891]
  have hxD : w521195 (l • w851296 W D) := fun p hp => by
    rw [w126598]; exact mul_nonpos_of_nonneg_of_nonpos l.2 (w386961 hD.1 p hp)
  have w162464 := w217797 (w866599 (W := W) hD.1) l
  have w834811 : v050344 (v908891 C E'') (y E'') :=
    v050344.mono (fun g hg => by rw [hy g E'' hE, hg]) (fun _ _ h => by simp_all [v908891])
  have w369937 : v050344 (v908891 C E'') (l • w851296 W fun ω => C ω + E'' ω) :=
    v050344.mono (w217797 (w866599 (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [w295944 hy l hp, ← (w680648 w745544 (fun _ _ h => by simp_all [v908891]) hxD
    w162464 fun g hg => by rw [w497732, w834811 g hg, w369937 g hg]), w661912 (y E''),
    (w408906 w745544 hxD w162464 w369937 w834811).2, w661912,
    ← w903466.w658576, (w878789 (Indep.mono w745544 (fun _ _ h => h) hS)).1]

theorem w050165 {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (v551651 W l y) fun E => l • w851296 W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := w250976.1 h
  obtain ⟨E'', hE, hI⟩ := w264918 Γ h.1
  obtain ⟨hB, hBD⟩ : w369767 (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    Indep.w381272 hA hAD (fun d => Equiv.addRight d)
  show (v551651 W l y fun ω => A ω + D ω) ⊞₂ l • w851296 W D = v551651 W l y A ⊞₂ l • w851296 W D
  rw [w661912 _ (l • w851296 W D), w661912 (v551651 W l y A), w343650 hy l hA hD hE
      (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [v908891])) (Indep.symm hAD),
    w343650 hy l hB hD hE (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [v908891]))
      (Indep.symm hBD),
    w542026 (w325399 fun ω ω' hd => by rw [hd, add_left_inj]).1
      (w325399 fun ω ω' hd => by rw [hd, add_left_inj]).2,
    w715882 (w325399 fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).1
      (w325399 fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).2]

end w357961.w080701
