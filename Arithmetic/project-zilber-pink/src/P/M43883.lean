module

public import P.M49086

namespace w357961.w534253.w357961.w080701.w052702
export _root_.w357961.w080701.w052702 (w793539 w477003 w306921 w777231 w543273 w357752)
export _root_.w357961.w080701.w052702 (w095315 w122488)
end w357961.w534253.w357961.w080701.w052702
namespace w357961.w534253.w357961.w080701.w052702.w543273
export _root_.w357961.w080701.w052702.w543273 (w740982)
end w357961.w534253.w357961.w080701.w052702.w543273
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (Eqv w704569 w380137 w610132 w848504 Le)
export _root_.w357961.w080701 (w074979 w762319 w890687 w294322 w381257 w607628)
export _root_.w357961.w080701 (conj' w278211 w032979 w423217 w339665 w490805)
export _root_.w357961.w080701 (w236607 w761826 v780494)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w058781 w523873)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (mono)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253.w357961.w080701.w521195
export _root_.w357961.w080701.w521195 (g)
end w357961.w534253.w357961.w080701.w521195
namespace w357961.w534253.w357961.w080701.w074979
export _root_.w357961.w080701.w074979 (box)
end w357961.w534253.w357961.w080701.w074979
namespace w357961.w534253.w357961.w080701.Renaming
export _root_.w357961.w080701.Renaming (w238273)
end w357961.w534253.w357961.w080701.Renaming
namespace w357961.w534253.w357961.w058570
export _root_.w357961.w058570 (IsDense)
end w357961.w534253.w357961.w058570
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560 w191077

variable {p : ℕ} [Fact p.Prime]

structure v873289 (W : w630197 p) where
  w173384 : (ℝ → ℝ≥0) → (w131897 → ZMod p) → W.M.F
  eqv : ∀ γ, w485894 p γ → Eqv (w173384 γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → w052702 p W.M
  w470404 : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, w485894 p γ → d ≠ 0 → (B ι).F γ d = w173384 γ (v489398 p ι d)
  one : ∀ e, w369767 e → w173384 1 e = w851296 W e
  w909116 : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = w851296 W (w807336 ι i φ) ⊞₂ w457746 W (w490805 p ι i)

variable {W : w630197 p}

private theorem w823953 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

private theorem w335579 (g : w328301) (x y : W.M.F) : w903466.w530770 (g • x) (g • y) = w903466.w530770 x y :=
  w322504.w948989 _ (W.w610832 g Unit) x y

private theorem w849844 {Γ : Type} [Fintype Γ] {E E' : w131897 → Γ}
    (h : w369767 E) (h' : w369767 E') : ∃ g : w328301, w205776 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

private theorem w798360 {E : w131897 → ZMod p} (hE : w369767 E) :
    ∃ g : w328301, w205776 g (v489398 p (.refl ℕ) (e p 0)) = E :=
  w849844 (w191077.w651216 (ι := .refl ℕ) (w823953 0)) hE

private theorem w130413 (D : v873289 W) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (ι : ℕ ↪ ℕ) {d : v954643 p}
    (hd : d ≠ 0) (g : w328301) :
    D.w173384 γ (w205776 g (v489398 p ι d)) = ((D.B ι).move g).F γ d := by
  rw [w052702.w838187, D.link ι γ d hγ hd, D.eqv γ hγ g _ (w191077.w651216 hd)]

private theorem w302586 (D : v873289 W) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) {E : w131897 → ZMod p} {g : w328301}
    (hg : w205776 g (v489398 p (.refl ℕ) (e p 0)) = E) :
    D.w173384 γ E = ((D.B (.refl ℕ)).move g).F γ (e p 0) := by
  rw [← hg, w130413 D hγ _ (w823953 0)]

private theorem w775215 [w058570.IsDense W] (D : v873289 W) {ι : ℕ ↪ ℕ} {I : Finset v642603}
    (hι : ∀ l, v558972 p (ι l) ∉ I) {y : W.M.F} (hy : w964890 I y) : (D.B ι).w543273 y := by
  refine w052702.w095315 (D.B ι) (fun d hd => ?_) (fun φ hφ => ?_)
  · rw [D.link ι 1 d w191077.w735187 hd, D.one _ (w191077.w651216 hd), w044525]
    exact (w450247 (w191077.w629075 fun l _ => hι l)
      (w236607.w252960 _ (w191077.w651216 hd)) (w191077.w523317 subset_rfl) hy).ge
  · obtain ⟨i, hi⟩ := Filter.eventually_atTop.1 hφ.2
    rw [D.w909116 ι φ i (fun l hl => hi l hl) hφ.1, w044525]
    exact (w450247 (w191077.w629075 fun l _ => hι l)
      (w191077.w444905 (Finset.range i) φ) (w191077.w913850 _ _) hy).ge

private theorem w819541 [W.IsDense] (D : v873289 W) {y : W.M.F} (hy : w610132 y) :
    (D.B (.refl ℕ)).w543273 y :=
  w775215 D (I := ∅) (fun _ => by simp) fun g _ _ _ => hy g

private theorem w454322 [W.IsDense] (D : v873289 W) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)
    {E : w131897 → ZMod p} (hE : w369767 E) : w521195 (D.w173384 γ E) := by
  intro y hy
  obtain ⟨g, hg⟩ := w798360 hE
  have hK := w819541 D hy
  rw [w302586 D hγ hg, w052702.w838187, ← hy g, w335579, w903466.w044525,
    (w052702.w543273.w740982 hK hγ).1 (e p 0) (w823953 0)]

private theorem w535260 (ι : ℕ ↪ ℕ) (c : ZMod p) (d : v954643 p) :
    v489398 p ι (c • d) = fun ω => c * v489398 p ι d ω := by
  funext ω
  simp only [v489398]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

private theorem w244970 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) : w485894 p (c • γ) :=
  hγ.smul c

private theorem w286979 {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    w485894 p (γ + γ') :=
  hγ.add hγ'

private theorem w002832 {γ γ' : ℝ → ℝ≥0} (hγ' : w485894 p γ') (hγ : w485894 p γ) :
    w485894 p (γ' - γ) :=
  hγ'.v121055 hγ.1

private theorem w562307 : e p 0 + e p 1 ≠ 0 :=
  Finsupp.ne_iff.2 ⟨0, by simp [e]⟩

private theorem w663558 (ι : ℕ ↪ ℕ) (d d' : v954643 p) :
    v489398 p ι (d + d') = fun ω => v489398 p ι d ω + v489398 p ι d' ω := by
  funext ω
  simp only [v489398]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

private theorem w658576 (g : w328301) (x y : W.M.F) :
    g • w903466.box x y = w903466.box (g • x) (g • y) :=
  w322504.w127528 _ (W.w610832 g Unit) x y

private theorem w248821 :
    Indep (v489398 p (.refl ℕ) (e p 0)) (v489398 p (.refl ℕ) (e p 1)) :=
  (w250976.1 (w191077.w291054 w191077.w103506)).2.2

private theorem w955094 {x y : (w131897 → ZMod p) → W.M.F}
    (hx : ∀ (g : w328301) {d : v954643 p}, d ≠ 0 → x (w205776 g (v489398 p (.refl ℕ) d)) = g • x (v489398 p (.refl ℕ) d))
    (hy : ∀ (g : w328301) {d : v954643 p}, d ≠ 0 → y (w205776 g (v489398 p (.refl ℕ) d)) = g • y (v489398 p (.refl ℕ) d))
    (h : w903466.box (x (v489398 p (.refl ℕ) (e p 0 + e p 1))) (y (v489398 p (.refl ℕ) (e p 1))) =
      w903466.box (x (v489398 p (.refl ℕ) (e p 0))) (y (v489398 p (.refl ℕ) (e p 1)))) :
    Le x y := by
  intro E E' w711157
  have h0 := w191077.w291054 (ι := .refl ℕ) (w191077.w103506 (p := p))
  obtain ⟨g, rfl, rfl⟩ := w063112.w058781 h0.1 w711157.1 fun c => (h0.2 c).trans (w711157.2 c).symm
  have hsum : (fun ω => w205776 g (v489398 p (.refl ℕ) (e p 0)) ω + w205776 g (v489398 p (.refl ℕ) (e p 1)) ω) =
      w205776 g (v489398 p (.refl ℕ) (e p 0 + e p 1)) := by
    rw [w663558]; rfl
  rw [hsum, hx g w562307, hx g (w823953 0), hy g (w823953 1), ← w658576,
    ← w658576, h]

private theorem w918955 (D : v873289 W) : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [ae_iff, ← D.w470404 (.refl ℕ)]; exact w052702.w122488 _

namespace v873289

variable [W.IsDense] (D : v873289 W) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
  {e e' : w131897 → ZMod p}

include hγ

theorem smul (he : w369767 e) (c : ℝ≥0) : D.w173384 (c • γ) e = c • D.w173384 γ e := by
  obtain ⟨g, hg⟩ := w798360 he
  rw [w302586 D (w244970 c hγ) hg, w302586 D hγ hg, w052702.w306921 _ hγ c (w823953 0)]

section Two

include hγ'

theorem add (he : w369767 e) : D.w173384 (γ + γ') e = D.w173384 γ e ⊞₂ D.w173384 γ' e := by
  obtain ⟨g, hg⟩ := w798360 he
  rw [w302586 D (w286979 hγ hγ') hg, w302586 D hγ hg, w302586 D hγ' hg,
    w052702.w793539 _ hγ hγ' (w823953 0)]

theorem w360990 (he : w369767 e) : w530770 (D.w173384 γ e) (D.w173384 γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨g, hg⟩ := w798360 he
  rw [w302586 D hγ hg, w302586 D hγ' hg, w052702.w418773 _ hγ hγ' (w823953 0)]
  exact congrArg (fun m => ∫ μ, (γ μ * γ' μ : ℝ) ∂m) (D.w470404 _)

theorem congr (he : w369767 e) (h : γ =ᵐ[D.m] γ') : D.w173384 γ e = D.w173384 γ' e := by
  obtain ⟨g, hg⟩ := w798360 he
  rw [w302586 D hγ hg, w302586 D hγ' hg,
    w052702.w477003 _ hγ hγ' ((D.w470404 (.refl ℕ)).symm ▸ h) (w823953 0)]

end Two

omit hγ

theorem v665726 (he : w369767 e) : D.w173384 0 e = 0 := by
  rw [show (0 : ℝ → ℝ≥0) = (0 : ℝ≥0) • (1 : ℝ → ℝ≥0) from (zero_smul _ _).symm,
    D.smul w191077.w735187 he]
  exact w903466.zero_smul' _

end v873289

private theorem w188066 [W.IsDense] (D : v873289 W) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ)
    (hγ' : w485894 p γ') (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    w903466.box (D.w173384 γ (v489398 p (.refl ℕ) (e p 0 + e p 1))) (D.w173384 γ' (v489398 p (.refl ℕ) (e p 1))) =
      w903466.box (D.w173384 γ (v489398 p (.refl ℕ) (e p 0))) (D.w173384 γ' (v489398 p (.refl ℕ) (e p 1))) := by
  have w416294 := w191077.w651216 (ι := .refl ℕ) (w823953 (p := p) 0)
  have w721042 := w191077.w651216 (ι := .refl ℕ) (w823953 (p := p) 1)
  have hfix : ∀ {β : ℝ → ℝ≥0}, w485894 p β →
      w080701.v050344 (v489398 p (.refl ℕ) (e p 1)) (D.w173384 β (v489398 p (.refl ℕ) (e p 1))) :=
    fun hβ g hg => by rw [D.eqv _ hβ g _ w721042, hg]
  have hshift : w074979 0 (D.w173384 γ) (v489398 p (.refl ℕ) (e p 1)) id
      (D.w173384 γ (v489398 p (.refl ℕ) (e p 1))) :=
    w423217 (D.eqv γ hγ) (hfix hγ) w416294 w248821 (by
      simp only [id]
      rw [← w663558, ← D.link _ γ _ hγ w562307,
        ← D.link _ γ _ hγ (w823953 0), ← D.link _ γ _ hγ (w823953 1),
        w052702.w357752 _ hγ w191077.w103506, dist_self])
  have hsub := w002832 hγ' hγ
  have hsplit : D.w173384 γ' (v489398 p (.refl ℕ) (e p 1)) =
      w903466.box (D.w173384 γ (v489398 p (.refl ℕ) (e p 1))) (D.w173384 (γ' - γ) (v489398 p (.refl ℕ) (e p 1))) := by
    rw [← D.add hγ hsub w721042,
      D.congr (w286979 hγ hsub) hγ' w721042
        ((w918955 D).mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))]
  rw [w663558, hsplit]
  exact dist_le_zero.1
    (w074979.box ⟨D.eqv γ hγ, fun _ hE => w454322 D hγ hE⟩ (hfix hγ) (hfix hsub) hshift _ w416294
      w248821)

private theorem w514767 {Γ : Type} (g h : w328301) (Z : w131897 → Γ) : w205776 (g * h) Z = w205776 g (w205776 h Z) := rfl

private theorem w511564 {X Γ : Type} [MulAction w328301 X] {E₀ : w131897 → Γ} {y : X} (hy : v050344 E₀ y) (g : w328301) :
    w963006 E₀ y (w205776 g E₀) = g • y := by
  have h : ∃ k : w328301, w205776 k E₀ = w205776 g E₀ := ⟨g, rfl⟩
  rw [w963006, dite_eq_left h]
  have hfix : w205776 (g⁻¹ * h.choose) E₀ = E₀ := by
    rw [w514767, h.choose_spec, ← w514767, inv_mul_cancel]; rfl
  rw [← mul_inv_cancel_left g h.choose, mul_smul, hy _ hfix]

private theorem w684230 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) (a : σ) : w369767 (E a) :=
  (w250976.1 (w063112.w523873 hE (Equiv.piSplitAt a fun _ => Γ))).1

private theorem w003893 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) : w380137 E := by
  refine ⟨fun α => (w684230 hE α).1, fun c => ?_⟩
  rw [show (fun ω => ∀ α, E α ω = c α) = fun ω => (fun α => E α ω) = c from
    funext fun ω => propext funext_iff.symm, hE.2 c,
    Finset.prod_congr rfl fun α _ => (w684230 hE α).2 (c α)]
  simp

private theorem w873154 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) : Indep Z fun _ : w131897 => () :=
  ⟨w512847, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [v780494]⟩

private theorem w766684 {p : ℕ} : w485894 p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

private theorem v154376 {p : ℕ} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) m := by
  obtain ⟨B, hB⟩ := hγ.2
  obtain ⟨B', hB'⟩ := hγ'.2
  refine Integrable.of_bound ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable)
    (B * B' : ℝ≥0) ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from ae_iff.2 hm).mono fun μ hμ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hB ⟨μ, hμ, rfl⟩) (hB' ⟨μ, hμ, rfl⟩)

private theorem w024786 {X : Type} [MetricSpace X] [w357961.w903466 X] [w357961.v767560 X] {σ : Type}
    (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • w381257 s u = w381257 s fun i => c • u i := by
  unfold w381257
  induction s.toList with
  | nil => exact w357961.w903466.v171606 c
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w357961.w903466.w658576, ih]

private theorem w020749 {Γ Δ : Type} {X : w131897 → Γ} {Y : w131897 → Δ} {J I : Set v642603}
    (hX : DependsOn X J) (hY : DependsOn Y I) : DependsOn (v908891 X Y) (J ∪ I) :=
  fun _ _ h => Prod.ext (hX fun i hi => h i (Or.inl hi)) (hY fun i hi => h i (Or.inr hi))

private theorem w617126 {Γ Δ : Type} {X : w131897 → Γ} {Y : w131897 → Δ} (hX : Loc X) (hY : Loc Y) : Loc (v908891 X Y) :=
  hX.elim fun J w513829 => hY.elim fun I hI => ⟨J ∪ I, by simpa using w020749 w513829 hI⟩

private theorem w167523 {Γ : Type} {Z : w131897 → Γ} {I : Finset v642603}
    (w512847 : DependsOn Z (I : Set v642603)) {y : W.M.F} (hy : v050344 Z y) : w964890 I y :=
  fun g _ hg hI => hy g (Renaming.w238273 hg hI.symm w512847)

private theorem w119865 (v : OnePoint (ZMod p)) : w990774 p (e p 0) (e p 1) v ≠ 0 := by
  match v with
  | none => exact Finsupp.single_ne_zero.2 one_ne_zero
  | some s => exact fun h => by simpa [w990774, e] using congrArg (fun d : v954643 p => d 0) h

private theorem w732381 (ι : ℕ ↪ ℕ) (v : OnePoint (ZMod p)) :
    v489398 p ι (w990774 p (e p 0) (e p 1) v) = w339665 (v489398 p ι (e p 0)) (v489398 p ι (e p 1)) v := by
  funext ω
  match v with
  | none => rfl
  | some s =>
    simp only [w990774, w339665, ZMod.natCast_zmod_val]
    rw [w191077.w326862, map_add, map_smul, ← w191077.w326862, ← w191077.w326862, smul_eq_mul]

private theorem w531503 {X σ : Type} [MetricSpace X] [w357961.w903466 X] [w357961.v767560 X]
    [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i, i ≠ a → u i = 0) :
    w381257 s u = u a := by
  have key : ∀ l : List σ, l.Nodup →
      (l.map u).foldr (fun x y => w357961.w903466.box x y) 0 = if a ∈ l then u a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      by_cases h : b = a
      · subst h; simp [hb, ih hl, w357961.w903466.w360789]
      · simp [Ne.symm h, hu b h, ih hl, w357961.w903466.w305512]
  simpa [w381257, ha] using key _ s.nodup_toList

private theorem w931313 {p : ℕ} [Fact (Nat.Prime p)] {W : w630197 p}
    [w357961.w058570.IsDense W] (D : v873289 W) {e : w131897 → ZMod p} (he : w369767 e) :
    w848504 {x | ∃ γ, w485894 p γ ∧ x = D.w173384 γ e} where
  zero := ⟨0, w766684, (D.v665726 he).symm⟩
  smul c := by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨c • γ, w244970 c hγ, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', w286979 hγ hγ', (D.add hγ hγ' he).symm⟩

private theorem w858387 {p : ℕ} [Fact (Nat.Prime p)] {W : w630197 p} (D : v873289 W)
    {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) {e : w131897 → ZMod p} (he : w369767 e) : v050344 e (D.w173384 γ e) :=
  fun g hg => by rw [D.eqv γ hγ g e he, hg]

theorem w480219 [W.IsDense] : Nonempty (v873289 W) := by
  have hU := w191077.w651216 (ι := .refl ℕ) (w823953 (p := p) 0)
  have w683842 : ∀ γ, w485894 p γ → v050344 (v489398 p (.refl ℕ) (e p 0)) ((w191077.w748276 W (.refl ℕ)).F γ (e p 0)) :=
    fun γ hγ => w191077.w708093 hγ (w823953 0)
  exact ⟨{
    w173384 := fun γ => w963006 (v489398 p (.refl ℕ) (e p 0)) ((w191077.w748276 W (.refl ℕ)).F γ (e p 0))
    eqv := fun γ hγ g E hE => by
      obtain ⟨k, rfl⟩ := w849844 hU hE
      rw [w511564 (w683842 γ hγ), ← w514767, w511564 (w683842 γ hγ), mul_smul]
    m := (w191077.w748276 W (.refl ℕ)).m
    B := w191077.w748276 W
    w470404 := fun ι => w191077.w387304 W ι (.refl ℕ)
    link := fun ι γ d hγ hd => w191077.w232464 hγ (.refl ℕ) ι hd
    one := fun E hE => by
      obtain ⟨g, rfl⟩ := w849844 hU hE
      rw [w511564 (w683842 1 w191077.w735187) g,
        w191077.w883282 (w823953 0), w700113 g hU.1]
    w909116 := fun ι φ i hφ w713276 =>
      w191077.w616928 w713276 (w191077.w895865.2 hφ) }⟩

namespace v873289

variable [W.IsDense] (D : v873289 W) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
  {e e' : w131897 → ZMod p}

private def v821038 {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] v954643 p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1

include hγ

theorem w228972 : w762319 (D.w173384 γ) := ⟨D.eqv γ hγ, fun _ hE => w454322 D hγ hE⟩

theorem v791575 (he : w369767 e) {c : ZMod p} (hc : c ≠ 0) : D.w173384 γ (fun ω => c * e ω) = D.w173384 γ e := by
  obtain ⟨g, hg⟩ := w798360 he
  subst hg
  have hc' : (fun ω => c * w205776 g (v489398 p (.refl ℕ) (w080701.e p 0)) ω) =
      w205776 g (v489398 p (.refl ℕ) (c • w080701.e p 0)) := by
    rw [w535260]; rfl
  rw [hc', w130413 D hγ _ (smul_ne_zero hc (w823953 0)),
    w130413 D hγ _ (w823953 0), w052702.w777231 _ hγ hc]

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.w173384 γ) (D.w173384 γ') :=
  w955094 (fun g _ hd => (D.eqv γ hγ g _ (w191077.w651216 hd)).symm)
    (fun g _ hd => (D.eqv γ' hγ' g _ (w191077.w651216 hd)).symm)
    (w188066 D hγ hγ' h)

end Two

theorem v296260 (he : w369767 e) : w530770 (w851296 W e) (D.w173384 γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  have h := D.w360990 w191077.w735187 hγ he
  rw [D.one e he] at h
  simpa using h

theorem w963061 {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.w173384 γ) fun e => ϱ • w851296 W e := by
  have w041845 := w244970 ϱ (w191077.w735187 (p := p))
  refine w955094 (fun g _ hd => (D.eqv γ hγ g _ (w191077.w651216 hd)).symm)
    (fun g d _ => ?_) ?_
  · rw [← w700113 g (w191077.w118172 d)]; exact (w322504.w919229 _ (W.w610832 g Unit) _ _).symm
  · have w721042 := w191077.w651216 (ι := .refl ℕ) (w823953 (p := p) 1)
    rw [← D.one _ w721042, ← D.smul w191077.w735187 w721042]
    exact w188066 D hγ w041845 fun μ hμ => by simpa using h μ hμ

omit hγ

theorem w550038 : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have w688553 : D.m.real Set.univ = Real.log p := by
    have hU := w191077.w651216 (ι := .refl ℕ) (w823953 (p := p) 0)
    have h := D.w360990 w191077.w735187 w191077.w735187 hU
    rw [D.one _ hU, w903466.w206583, w761826 hU.1] at h
    simp only [Pi.one_apply, NNReal.coe_one, mul_one, integral_const, smul_eq_mul] at h
    rw [← h, H, finsum_eq_sum_of_fintype]
    simp only [hU.2, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
      one_div, Real.log_inv]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp
  refine ⟨⟨lt_top_iff_ne_top.2 fun htop => ?_⟩, D.w470404 (.refl ℕ) ▸ w052702.w122488 _, w688553⟩
  rw [measureReal_def, htop, ENNReal.toReal_top] at w688553
  exact (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne w688553

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ γ α, w485894 p γ → D.w173384 γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, w521195 x ∧ v050344 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, w485894 p (γ α)) ∧ x = w381257 Finset.univ fun α => D.w173384 (γ α) (E α) := by
  have hu : ∀ α, w369767 (E α) := w684230 hE
  obtain ⟨hfin, hsupp, -⟩ := D.w550038
  have h0 : v050344 (fun _ : w131897 => ()) (0 : W.M.F) :=
    fun g _ => (w822078 Set.univ).1.zero g (Set.mem_univ g)
  let S : (σ → ℝ → ℝ≥0) → W.M.F := fun γ => w381257 Finset.univ fun α => D.w173384 (γ α) (E α)
  have prod : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, w485894 p (γ α)) → (∀ α, w485894 p (γ' α)) → w521195 (S γ) ∧
      w530770 (S γ) (S γ') = ∑ α, w530770 (D.w173384 (γ α) (E α)) (D.w173384 (γ' α) (E α)) ∧ S γ ⊞₂ S γ' = S (γ + γ') := by
    intro γ γ' hγ hγ'
    obtain ⟨hN, -, hip, w046396⟩ := w890687 (w003893 hE) (w873154 hE.1)
      (fun α => w931313 D (hu α))
      (by rintro α _ ⟨β, hβ, rfl⟩; exact ⟨(D.w228972 hβ).w252960 _ (hu α), w858387 D hβ (hu α)⟩)
      (x := fun α => D.w173384 (γ α) (E α)) (x' := fun α => D.w173384 (γ' α) (E α))
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) h0 h0
    simp only [w357961.w903466.w360789, w357961.w903466.w087532, add_zero] at hip
    exact ⟨hN, hip, w046396.trans
      (congrArg _ (funext fun α => (D.add (hγ α) (hγ' α) (hu α)).symm))⟩
  refine ⟨{x | ∃ γ : σ → ℝ → ℝ≥0, (∀ α, w485894 p (γ α)) ∧ x = S γ}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun x hx => hx⟩
  · refine ⟨fun _ => 0, fun _ => w766684, ?_⟩
    simpa [S, D.v665726 (hu _), w357961.w903466.v720974] using
      w024786 (0 : ℝ≥0) Finset.univ fun _ : σ => (0 : W.M.F)
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨fun α => c • γ α, fun α => w244970 c (hγ α), (w024786 _ _ _).trans
      (congrArg _ (funext fun α => (D.smul (hγ α) (hu α) c).symm))⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun α => w286979 (hγ α) (hγ' α), (prod γ γ' hγ hγ').2.2⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨β, hβ, rfl⟩
    have hs : ∀ α, w485894 p ((γ + γ') α) := fun α => w286979 (hγ α) (hγ' α)
    rw [(prod γ γ' hγ hγ').2.2, (prod β _ hβ hs).2.1, (prod β γ hβ hγ).2.1, (prod β γ' hβ hγ').2.1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [D.w360990 (hβ α) (hs α) (hu α), D.w360990 (hβ α) (hγ α) (hu α),
      D.w360990 (hβ α) (hγ' α) (hu α), ← integral_add
        (v154376 hsupp (hβ α) (hγ α)) (v154376 hsupp (hβ α) (hγ' α))]
    exact integral_congr_ae
      (.of_forall fun μ => by simp only [Pi.add_apply, NNReal.coe_add, mul_add])
  · intro γ α hγ
    refine ⟨fun β => if β = α then γ else 0, fun β => by dsimp only; split_ifs; exacts [hγ, w766684], ?_⟩
    simp only [S]
    rw [w531503 (Finset.mem_univ α) fun β h => by simp [h, D.v665726 (hu β)]]
    simp
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, fun g hg => (w822078 {g | w205776 g (fun ω α => E α ω) =
      fun ω α => E α ω}).1.w381257 (fun α _ g hg => v050344.mono (w858387 D (hγ α) (hu α))
        (fun ω ω' h => congrFun h α) g hg) g hg⟩

private theorem w273426 {n : ℕ} {φ : w042895 p} (hn : ∀ l, n ≤ l → φ (Finsupp.single l 1) = 0)
    (h₀ : φ ≠ 0) : ∃ d, w509259 p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 := by
    by_contra! h
    exact h₀ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simpa using h a))
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, fun k hk => Finset.mem_range.2 ?_, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl]⟩
  rw [show k = l by simpa using Finsupp.support_single_subset (Finsupp.support_smul hk)]
  exact not_le.1 fun h => hl (hn l h)

private theorem w322277 {n : ℕ} (φ : w042895 p) {d : v954643 p} (hd : w509259 p n d) :
    φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => d l * φ (Finsupp.single l 1)) n]
  conv_lhs => rw [← Finsupp.sum_single d]
  rw [map_finsuppSum, Finsupp.sum_of_support_subset d hd _ (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Finsupp.single l (d l) = d l • Finsupp.single l 1 by simp, map_smul, smul_eq_mul]

private theorem w379949 {M : w322504.{0} (w702044 p)} (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)
    {ϱ : ℝ≥0} (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ)
    (hd : φ d = 1) : B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  set r : ℝ → ℝ≥0 := (fun _ => ϱ) - γ with w125413
  have hr : w485894 p r := (w485894.const ϱ).v121055 hγ.1
  have hs : w485894 p (γ + r) := hγ.add hr
  have hc : w485894 p (ϱ • (1 : ℝ → ℝ≥0)) := w191077.w735187.smul ϱ
  have h : (fun μ => ((γ + r) μ : ℝ)) =ᵐ[B.m] fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ) := by
    filter_upwards [(ae_iff.2 B.w122488 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p)] with μ hμ
    simp [w125413, add_tsub_cancel_of_le (hle μ hμ)]
  have hH : B.H (γ + r) φ = B.H (ϱ • 1) φ := by
    have e1 := integral_congr_ae (h.mul h)
    have e2 := integral_congr_ae (h.mul (EventuallyEq.refl _ fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ)))
    simp only [Pi.mul_apply] at e1 e2
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [v758105, ← w206583, ← w206583, B.w317515 hs hs hφ, B.w317515 hc hc hφ, B.w317515 hs hc hφ]
    linarith
  obtain ⟨K, hK, hmem, -⟩ := B.w084757 (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ)
    (fun _ _ => by simp [hd])
  have w339905 : B.F r d ⊞₂ B.H r φ = 0 := B.w224517 hr hφ (by rw [hd]; exact one_ne_zero)
  rw [← B.w524043 w191077.w735187 ϱ hφ, ← hH, B.w063142 hγ hr hφ,
    hK.v084743 (hmem γ () hγ).2 (hmem r () hr).2 (hmem r () hr).1, w661912 (B.H r φ), w339905, w360789]

private theorem w126137 {n : ℕ} {E : Fin n → w131897 → ZMod p} (φ : w042895 p)
    {Z : w131897 → hyp (Finset.range n) φ → ZMod p} (w512847 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) :
    w851296 W Z = w851296 W fun ω (a : {a : Fin n → ZMod p // ∑ α, a α * φ (Finsupp.single α 1) = 0}) =>
      ∑ α, a.1 α * E α ω := by
  refine w715882 (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun a => ?_)
  · rw [w512847, w512847]
    exact congrFun h ⟨fun α => d.1 α, (w322277 φ d.2.1).symm.trans d.2.2⟩
  · set v : v954643 p := v821038 Fin.valEmbedding a.1 with w573381
    have w721131 : ∀ α : Fin n, v α = a.1 α := fun α => by
      simp [w573381, v821038, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have w629673 : w509259 p n v := fun l hl => by
      rw [w573381, v821038, Fintype.linearCombination_apply] at hl
      obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hl)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hα))]
      exact Finset.mem_range.2 α.2
    simpa only [w512847, w721131] using
      congrFun h ⟨v, w629673, by rw [w322277 φ w629673]; simpa only [w721131] using a.2⟩

theorem w361818 {n : ℕ} {B : w036615} {E : Fin n → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : w052702 p W.M, B'.m = D.m ∧
      (∀ γ (d : v954643 p), w485894 p γ → d ≠ 0 → w509259 p n d → B'.F γ d = D.w173384 γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : w042895 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        w851296 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.v480196 W) ∧
      ∀ γ (φ : w042895 p), w485894 p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        w521195 (B'.H γ φ) ∧ B.w662836 (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := w375809 (W := W) (.refl ℕ) hE hB
  set B' := (D.B (.refl ℕ)).move g with hB'
  have hF : ∀ γ (d : v954643 p), w485894 p γ → d ≠ 0 → w509259 p n d →
      B'.F γ d = D.w173384 γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hdn => by
    rw [hB', w052702.w838187, D.link _ γ d hγ hd, D.eqv γ hγ g _ (w651216 hd), hg d hdn]
  have hH : ∀ φ : w042895 p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
      w851296 W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) =>
        ∑ α, d.1 α * E α ω) ⊞₂ B.v480196 W := fun φ hn h₀ => by
    rw [hB', w052702.w289700, show (D.B (.refl ℕ)).H 1 φ = w878558 W (.refl ℕ) (Finset.range n) φ from
      D.w909116 _ φ n hn h₀, w687141, hneg]
    exact congrArg (· ⊞₂ B.v480196 W) (w126137 φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  have w329077 : ∀ {Γ : Type} {Z : w131897 → Γ}, w704569 Z (fun ω α => E α ω) → B.w901580 Z := fun h =>
    hB.ge.trans (w032979 h)
  have w745081 : ∀ (c : Fin n → ZMod p), w704569 (fun ω => ∑ α, c α * E α ω) (fun ω α => E α ω) :=
    fun c ω ω' h => Finset.sum_congr rfl fun α _ => by rw [show E α ω = E α ω' from congrFun h α]
  refine ⟨B', D.w470404 _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [hB', w052702.w289700]
    refine w521195.g (fun y hy => (w044525 _ _).trans_le ?_) g
    exact ((w052702.w543273.w740982 (w819541 D hy) hγ).2.1 φ ((w895865.2 hn).w605775 h₀)).le
  · obtain ⟨ϱ, w041845⟩ := hγ.2
    obtain ⟨d, w143579, w110546⟩ := w273426 hn h₀
    have w579870 : d ≠ 0 := by rintro rfl; simp at w110546
    have hr : w485894 p ((fun _ => ϱ) - γ) := (w485894.const ϱ).v121055 hγ.1
    rw [w379949 B' hγ (fun μ hμ => w041845 ⟨μ, hμ, rfl⟩) ((w895865.2 hn).w605775 h₀) w110546, hH φ hn h₀,
      hF _ d hr w579870 w143579]
    have hcone := (w607628 (X := W.M.F) B).1
    refine hcone.box _ (hcone.smul ϱ _ (hcone.box _ ?_ _ B.w208856.2)) _ ?_
    · exact (w866599 (hE.1.w966344 fun ω ω' h => funext fun a => w745081 a.1 ω ω' h)).on
        (w329077 fun ω ω' h => funext fun a => w745081 a.1 ω ω' h)
    · exact ((D.eqv _ hr).v062926 (hg d w143579 ▸ (w651216 w579870).w205776 g)).on (w329077 (w745081 fun α => d α))

theorem w075728 {Δ : Type} {Z : w131897 → Δ} (he : w369767 (v908891 e e')) (w512847 : Indep (v908891 e e') Z) {γ} (hγ : w485894 p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, v050344 Z (y v)) (s) :
    v812354 p N (fun v => D.w173384 γ (w339665 e e' v) ⊞₂ y v) s =
      v812354 p N (fun v => D.w173384 γ (w339665 e e' v)) s ⊞₂ v812354 p N y s := by
  obtain ⟨I, hI⟩ := w512847.2.1
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (w191077.w885452 (Function.Embedding.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have hι : ∀ l, v558972 p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have hsupp : ∀ n ∈ ({0, 1} : Finset ℕ), (w080701.e p n).support ⊆ {0, 1} := fun n hn =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hn)
  have w578199 : DependsOn (v908891 (v489398 p ι (w080701.e p 0)) (v489398 p ι (w080701.e p 1)))
      (w191077.v114596 p ι {0, 1} : Set v642603) := by
    simpa using w020749 (w191077.w486403 (ι := ι) (hsupp 0 (by simp)))
      (w191077.w486403 (ι := ι) (hsupp 1 (by simp)))
  have w965006 := w188743 w578199 hI (w191077.w629075 fun l _ => hι l)
  have w286148 := w191077.w291054 (ι := ι) (w191077.w103506 (p := p))
  have w451795 : w294322 (v908891 (v908891 (v489398 p ι (w080701.e p 0)) (v489398 p ι (w080701.e p 1))) Z) (v908891 (v908891 e e') Z) := by
    rintro ⟨a, z⟩
    simp only [Prod.mk.injEq]
    rw [w965006.2.2 a z, w512847.2.2 a z, w286148.2 a, he.2 a]
  obtain ⟨g, hg, w455624⟩ := w063112.w058781 (w617126 w286148.1 w512847.2.1)
    (w617126 he.1 w512847.2.1) w451795
  have hF : ∀ v, ((D.B ι).move g).F γ (w990774 p (w080701.e p 0) (w080701.e p 1) v) = D.w173384 γ (w339665 e e' v) := fun v => by
    rw [w052702.w838187, D.link ι γ _ hγ (w119865 v),
      D.eqv γ hγ g _ (w191077.w651216 (w119865 v)), w732381]
    congr 1
    funext ω
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrFun hg ω)
    cases v <;> simp_all [w339665]
  have w403448 : ∀ v ∈ N, ((D.B ι).move g).w543273 (y v) := fun v w573381 d φ hφ hd => by
    rw [w052702.w838187, w052702.w289700, ← hy v w573381 g w455624]
    exact w278211 g (w775215 D hι (w167523 hI (hy v w573381)) d φ hφ hd)
  simpa only [hF] using (w052702.w075728 ((D.B ι).move g) w191077.w103506 hγ N y w403448 s).1

end v873289

end w357961.w534253.w357961.w080701
