import P.M54416
noncomputable section
namespace w439130.w618655
namespace w124223
open MvPolynomial w902588
open scoped Classical

def w145043 (Γ : w289150) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.v498322 W) (Γ.v498322 W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, w733139.w614719 w733139.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem w892135 {Γ : w289150} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : w431947 Γ W' a)
    (f : ∀ π, W π → W' π) : w431947 Γ W fun π x w => a π x (f π w) := w537421.pull h (w145043 Γ f)

def w482464 (w686387 : w325526) {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K] (f : K)
    (h : ∀ c : ℂ, f ≠ algebraMap ℂ K c) : Frame ℂ K :=
  ⟨f, (w686387.w348956 ℂ K f h).choose, (w686387.w348956 ℂ K f h).choose_spec⟩

theorem w569511 {K : Type} [Field K] [Algebra ℂ K] (X : Frame ℂ K) : ∀ c : ℂ, X.x ≠ algebraMap ℂ K c :=
  fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this

section
variable (hD : w081967) (hT : w285275) (hK : w505023) (w513159 : w300994)
variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303}
include hD hT hK w513159

theorem w718885 (hC : w628217 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (w513829 : w133511 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : w765830 Γ C J φ) {a : ∀ π, Γ.X π → J π → ℂ} (ha : w431947 Γ J a) :
    w490344 Γ C fun π x => ∑ j, a π x j • φ π x j :=
  w100765 hD hT hK w513159 hC w513829 (φ := fun π x j => a π x j • φ π x j)
    (w765830.intro fun _ ρ j => w966446 hT hK (hC.pull ρ) (w431947.v601682 ha ρ j) (w765830.v601682 hφ ρ j))

theorem w838586 (hC : w628217 Γ C) {J : Γ.P → Type} (w513829 : w133511 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : w765830 Γ C J φ) : v282432 Γ fun π x => LinearIndependent ℂ (φ π x) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := w513829.1 π; Fintype.ofFinite _
  refine v282432.congr (hD.w416830 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = 0 → ∀ j, c j = 0)
    fun Γ' ρ a ha => hD.imp (hK.eq (hC.pull ρ) (w718885 hD hT hK w513159 (hC.pull ρ) (w513829.comp ρ.w050328) (w765830.pull hφ ρ) ha)
      (w561194 hT hK (hC.pull ρ))) (hD.w342952 (w513829.comp ρ.w050328) fun _ ρ' j =>
        v282432.congr (hT.eq (w431947.v601682 ha ρ' j) hT.zero) fun _ _ => Iff.rfl)) fun π x => Fintype.linearIndependent_iff

theorem w141161 (hC : w628217 Γ C) {J : Γ.P → Type} (w513829 : w133511 J) {φ : ∀ π x, J π → (C π x).K} {ψ : ∀ π x, (C π x).K}
    (hφ : w765830 Γ C J φ) (hψ : w490344 Γ C ψ) : v282432 Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x)) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := w513829.1 π; Fintype.ofFinite _
  refine v282432.congr (hD.w922488 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = ψ π x)
    fun Γ' ρ a ha => hK.eq (hC.pull ρ) (w718885 hD hT hK w513159 (hC.pull ρ) (w513829.comp ρ.w050328) (w765830.pull hφ ρ) ha)
      (hψ.pull ρ)) fun π x => by rw [Submodule.mem_span_range_iff_exists_fun]

theorem w200723 (Γ : w289150) {D : Γ.P → ℕ} (w757562 : w733139 D) {a : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (ha : w431947 Γ (fun _ => ℕ × ℕ) a) (i : Fin 2) : w431947 Γ (fun _ => ℕ × ℕ) fun π x m =>
      if (if i = 0 then m.1 else m.2) < D π then ((if i = 0 then m.1 else m.2) + 1) *
        a π x (if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1)) else 0 := by
  have w975862 : w733139 fun p : (Σ _ : Γ.P, ℕ × ℕ) => if (if i = 0 then p.2.1 else p.2.2) < D p.1 then
      (if i = 0 then p.2.1 else p.2.2) + 1 else 0 :=
    (w757562.comp (w733139.v754757 w733139.id')).v558824 fun p => by split_ifs <;> omega
  refine w537421.congr (hT.ite (hD.pure (Γ := Γ.v498322 fun _ => ℕ × ℕ) fun p => (if i = 0 then p.2.1 else p.2.2) < D p.1)
    (hT.mul (hT.nat w975862) (w892135 ha fun _ m => if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1))) hT.zero)
    fun p x => ?_
  by_cases h : (if i = 0 then p.2.1 else p.2.2) < D p.1 <;> simp [h]

omit w513159 in
include w513159 in
theorem w674798 (w184031 : w050295) (w883164 : w711927) (w831082 : v425403) (hC : w628217 Γ C) {φ : ∀ π x, (C π x).K}
    {X : ∀ π x, Frame ℂ (C π x).K} (hX : w490344 Γ C fun π x => (X π x).x) (hφ : w490344 Γ C φ) :
    w490344 Γ C fun π x => (X π x).D (φ π x) := by
  obtain ⟨g, tg, hg⟩ := w607370 w883164 hC
  obtain ⟨w012213, w336744, w152904⟩ := hX.1
  obtain ⟨ev, w709974, w000881⟩ := hφ.1
  refine hK.graph hC (e := fun π => 2 * ev π + 2 * g π + 2 * w012213 π)
    ((((w733139.const 2).mul w709974).add ((w733139.const 2).mul tg)).add ((w733139.const 2).mul w336744))
    (fun π x => ((w184031 ℂ _).w107538 _ _).trans (by
      have := hg π x; have : w668302 ℂ (X π x).x ≤ w012213 π := w152904 π x; have := w000881 π x; omega))
    fun Γ' ρ ψ hψ => ?_
  have w757562 : w733139 fun π => w012213 (ρ.par π) + ev (ρ.par π) + 1 := ((w336744.add w709974).add (w733139.const 1)).comp ρ.w050328
  refine v282432.congr (hD.w416830 (W := fun _ => ℕ × ℕ) (R := fun π x y =>
    aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (w455305 (w012213 (ρ.par π) + ev (ρ.par π) + 1) y) = 0 →
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (w455305 (w012213 (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.1 < w012213 (ρ.par π) + ev (ρ.par π) + 1 then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (w455305 (w012213 (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.2 < w012213 (ρ.par π) + ev (ρ.par π) + 1 then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ π x = 0)
    fun Γ'' ρ' a ha => ?_) fun π x => (w831082 _ _ _ _ (by have : w668302 ℂ (X (ρ.par π) (ρ.pt x)).x ≤ w012213 (ρ.par π) := w152904 _ _; omega)
      (by have := w000881 (ρ.par π) (ρ.pt x); omega)).2 _ _ rfl
  have w221389 := hC.pull (ρ'.trans ρ)
  have w480020 := w757562.comp ρ'.w050328
  have P0 := w522107 hD hT hK w513159 w221389 w480020 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) ha
  have w047994 := w522107 hD hT hK w513159 w221389 w480020 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (w200723 hD hT hK w513159 Γ'' w480020 ha 0)
  have w260135 := w522107 hD hT hK w513159 w221389 w480020 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (w200723 hD hT hK w513159 Γ'' w480020 ha 1)
  exact v282432.congr (hD.imp (hK.eq w221389 P0 (w561194 hT hK w221389))
    (hK.eq w221389 (hK.add w221389 w047994 (hK.mul w221389 w260135 (hψ.pull ρ'))) (w561194 hT hK w221389))) fun _ _ => by simp <;> exact Iff.rfl

omit hT w513159 in
theorem w268721 (w686387 : w325526) (w184031 : w050295) {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ)
    (hC : w628217 Γ C) (w654577 : w733139 e) (hb : ∀ π x X, R π x X → ∃ X', w668302 ℂ X'.x ≤ e π ∧ R π x X')
    (hR : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (X : ∀ π x, Frame ℂ (ρ.v539520 C π x).K), (w490344 Γ' (ρ.v539520 C) fun π x => (X π x).x) →
      v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) : v282432 Γ fun π x => ∃ X, R π x X := by
  have ext : ∀ π x (X : Frame ℂ (C π x).K) h, w482464 w686387 X.x h = X := fun π x X _ => (w184031 ℂ _).ext _ _ rfl
  refine v282432.congr (w388357 hK (R := fun π x f => ∃ h : ∀ c : ℂ, f ≠ algebraMap ℂ _ c, R π x (w482464 w686387 f h)) e hC w654577
    (fun π x f ⟨h, hr⟩ => let ⟨X', h1, h2⟩ := hb π x _ hr; ⟨X'.x, h1, w569511 X', by rw [ext]; exact h2⟩)
    fun Γ' ρ f hf => hD.given (R := fun π x => ∀ c : ℂ, f π x ≠ algebraMap ℂ _ c)
      (S := fun π x h => R (ρ.par π) (ρ.pt x) (w482464 w686387 (f π x) h))
      (hD.w846684 fun Γ'' ρ' a ha => hD.not (hK.eq (hC.pull (ρ'.trans ρ)) (hf.pull ρ') (hK.const (hC.pull (ρ'.trans ρ)) ha)))
      fun Γ'' ρ' h => hR Γ'' (ρ'.trans ρ) (fun π x => w482464 w686387 (f (ρ'.par π) (ρ'.pt x)) (h π x)) (hf.pull ρ'))
    fun π x => ⟨fun ⟨X, hX⟩ => ⟨X.x, w569511 X, by rw [ext]; exact hX⟩, fun ⟨_, _, hr⟩ => ⟨_, hr⟩⟩

end
end w124223
end w439130.w618655

