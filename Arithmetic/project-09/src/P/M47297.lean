module

public import P.M71507

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w551233
open w903466 v767560
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem w528022 (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : w131897 → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem w269787 (hE : w369767 E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : w131897 → Λ} (h : Indep Z E) : w369767 (ψ ∘ E) ∧ Indep (ψ ∘ E) (v908891 Z (φ ∘ E)) := by
  have parts : w369767 (v908891 (ψ ∘ E) (φ ∘ E)) := hE.comp (w546029 (Equiv.ofBijective _ bij))
  exact ⟨parts.v206528, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).v084743 parts.v255836).2⟩

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]
theorem w650586 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (w069986 : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : w369767 (v908891 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : v050344 (χ ∘ E') y) : w831599 E (c • w851296 W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      w831599 (φ ∘ E) (c • w851296 W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := w528022 φ hφ
  obtain ⟨s', ψ', sum, -, w493799⟩ := w528022 χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have w096983 : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := w069986 y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', w545244⟩ := w269787 hE.snd w493799 hE.v255836
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (v908891 E (χ ∘ E')) := by
    convert ((w545244.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).w381272 (u'.comp (w904530 μ' w096983))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : w704569 (fun ω => φ (E ω + μ (E' ω))) (v908891 (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have w972648 : w704569 (v908891 (χ ∘ E') (φ ∘ E)) (v908891 E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : w851296 W (fun ω => E ω + μ (E' ω)) =
      w851296 W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ w851296 W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (w878789 (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (w972648 _ _ e))).1]
    exact w715882 (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (w269787 hE.v206528 bij (hE.v255836.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have w130735 := (w140289 _).1.smul c _ ((w866599 (W := W) (ind.2.1.w966344 low)).mono low)
  have w167545 : v050344 (v908891 (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (w140289 _).1.box _ w130735 _ w167545
  have w252960 := (w386961 (W := W) high.1).smul c
  have fix' := (w140289 _).1.smul c _ (w866599 (W := W) high.1)
  have zero : w521195 (0 : W.M.F) := fun u _ => (w468558 u).le
  have drop := w680648 (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (w140289 _).1.zero fix
  rw [w305512, w305512] at drop
  rw [split, w658576, ← (w408906 high w252960 fix' (v050344.mono w130735 w972648) (w167545.mono w972648)).2,
    w106827 high (fun _ _ e => congrArg Prod.fst e) w252960 fix' (v050344.mono fix w972648), ← drop]
  exact w542026 (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem w950940 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (w131897 → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : w369767 E) : v551651 W c (fun E => y (φ ∘ E)) E = v551651 W c y (φ ∘ E) := by
  obtain ⟨E', w745764, ind⟩ := w264918 Γ hE.1
  have bal := w904530 φ hφ
  have u : w369767 (v908891 E E') := w250976.2 ⟨hE, w745764, ind.symm⟩
  have u' : w369767 (v908891 (φ ∘ E) (φ ∘ E')) := w250976.2 ⟨hE.comp bal, w745764.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := w650586 (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.v062926 u'.snd)
  rw [w295944 (hy.comp bal) c u, w295944 hy c u', w661912, w661912 (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end w357961.w080701.w551233
