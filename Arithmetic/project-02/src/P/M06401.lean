import P.M31453

noncomputable section
namespace w439130.v240138.w881490
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω]

def w931524 (G : Subring (K × Ω)) : Prop := ∀ b : Ω, ((0 : K), b) ∈ G → b = 0

theorem v277216 (Γ : Subring (K × Ω)) (hΓ : w931524 Γ) :
    ∃ M, Γ ≤ M ∧ w931524 M ∧ ∀ G, M ≤ G → w931524 G → G = M := by
  obtain ⟨M, w144703, hM⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | w931524 G}
    (fun c hc ch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨G, hG, h⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hb
      exact hc hG b h, fun G hG => le_sSup hG⟩) Γ hΓ
  exact ⟨M, w144703, hM.prop, fun G h hG => (hM.eq_of_le hG h).symm⟩

def v780494 (M : Subring (K × Ω)) : M →+* K := (RingHom.fst K Ω).comp M.subtype

theorem w479460 {M : Subring (K × Ω)} (hM : w931524 M) : Function.Injective (v780494 M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : a.1.1 = 0 := ha
  have m : ((0 : K), a.1.2) ∈ M := by
    have := a.2
    rwa [show a.1 = (0, a.1.2) from Prod.ext h1 rfl] at this
  exact Subtype.ext (Prod.ext h1 (hM _ m))

def v202846 (M : Subring (K × Ω)) : Subring K := (v780494 M).range

def v048702 {M : Subring (K × Ω)} (hM : w931524 M) : M ≃+* v202846 M :=
  RingEquiv.ofBijective (v780494 M).rangeRestrict ⟨fun _ _ h => w479460 hM (congrArg Subtype.val h),
    (v780494 M).rangeRestrict_surjective⟩

def v688623 {M : Subring (K × Ω)} (hM : w931524 M) : v202846 M →+* Ω :=
  ((RingHom.snd K Ω).comp M.subtype).comp (v048702 hM).symm.toRingHom

theorem w266337 {M : Subring (K × Ω)} {m : K × Ω} (hm : m ∈ M) : m.1 ∈ v202846 M := ⟨⟨m, hm⟩, rfl⟩

theorem w689626 {M : Subring (K × Ω)} (hM : w931524 M) {m : K × Ω} (hm : m ∈ M) :
    v688623 hM ⟨m.1, w266337 hm⟩ = m.2 := by
  have : (⟨m.1, w266337 hm⟩ : v202846 M) = v048702 hM ⟨m, hm⟩ := rfl
  simp only [v688623, this, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply]
  rfl

def v110078 (B : Subring K) (g : B →+* Ω) : Prop :=
  ∀ (y : K) (ω : Ω), (∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) → y ∈ B

theorem w753063 {M : Subring (K × Ω)} (hM : w931524 M) (hmax : ∀ G, M ≤ G → w931524 G → G = M) :
    v110078 (v202846 M) (v688623 hM) := fun y ω h => by
  let Φ : (v202846 M)[X] →+* K × Ω := RingHom.prod (eval₂RingHom (v202846 M).subtype y) (eval₂RingHom (v688623 hM) ω)
  have hle : M ≤ Φ.range := fun m hm => ⟨C ⟨m.1, w266337 hm⟩, by
    simp only [Φ, RingHom.prod_apply, coe_eval₂RingHom, eval₂_C, w689626 hM hm]; rfl⟩
  have hf : w931524 Φ.range := by
    rintro b ⟨p, hp⟩
    have h1 : eval₂ (v202846 M).subtype y p = 0 := congrArg Prod.fst hp
    have h2 : eval₂ (v688623 hM) ω p = b := congrArg Prod.snd hp
    rw [← h2]
    exact h p h1
  have e := hmax _ hle hf
  have hX : (y, ω) ∈ M := e ▸ ⟨X, by simp [Φ]⟩
  exact w266337 hX

end w439130.v240138.w881490
