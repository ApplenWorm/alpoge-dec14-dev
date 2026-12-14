module

public import P.M97227
public import P.M42752
public import P.M08145
public import P.M80661
public import P.M88747
public import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w468100
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w137782 {K : Type} [Field K] (M : w058570 K) {Γ Δ : Type} (f : Γ → Δ)
    (hf : Function.Injective f) (Y : w131897 → Γ) : w851296 M (fun o => f (Y o)) = w851296 M Y :=
  w715882 (fun ω ω' h => by simp only [h]) (fun ω ω' h => hf h)

theorem w405238 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {w554734 : w036615} (hBX : w554734.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    w392675 w.W (fun α o => w487558 p (X (pos α)) o + w487558 p (W α) o) t ⊞₂ w554734.top w.W =
      w392675 w.W (fun α => w487558 p (W α)) t ⊞₂ w554734.top w.W := by
  classical
  haveI : w.W.IsDense := w.toExt.w175832
  obtain ⟨R, _, e, he⟩ := w883580.Field.w460478.w531099 (w.v072991 1) p.1.ι hG.dvd
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  set E : w131897 → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (w136914 (w.v072991 1) (W α o)) with w730890
  set Z : w131897 → ∀ α, w778835 w.D (w340002 (pos α)) := fun o α => X (pos α) o with w508491
  set f : (∀ α, w778835 w.D (w340002 (pos α))) → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun z α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (w136914 (w.v072991 1) (z α)) with w388461
  obtain ⟨-, w527015, w300802⟩ := w250976.1 hG.w650407
  have w904687 : w369767 E := by
    have h1 := w063112.w523873 w527015
      ((Equiv.piCongrRight fun _ : κ => e).trans (Equiv.arrowProdEquivProdArrow κ (fun _ => 𝓞 L ⧸ RingHom.ker p.1.ι) (fun _ => R)))
    have h2 : w369767 (v908891 (fun o α => (e (W α o)).1) fun o α => (e (W α o)).2) := h1
    have h3 := (w250976.1 h2).1
    have h4 : (fun o α => (e (W α o)).1) = E := by
      funext o α
      simp only [he, w730890]
    rwa [h4] at h3
  have w478534 : Indep E Z := by
    refine w300802.symm.mono (fun ω₁ ω₂ h => ?_) (fun ω₁ ω₂ h => ?_)
    · funext α
      have := congrFun h α
      simp only at this
      simp only [w730890, this]
    · funext α
      have := congrFun h (pos α)
      simp only at this
      simp only [w508491, this]
  have hx := (w883580.Field.v690086.w214300 (h := w.tov166225) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) t).eqv
  have hle := w883580.Field.v690086.w090835 (h := w.tov166225) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) (s₀ := 1) ht
  have key := w548543 hx hle w904687 w478534 f
  rw [one_smul] at key
  have htop : w554734.top w.W = w851296 w.W Z := w036615.Is.top hBX
  rw [htop]
  have hl : w392675 w.W (fun α o => w487558 p (X (pos α)) o + w487558 p (W α) o) t =
      w392675 w.tov166225.W (fun α o => (E o + f (Z o)) α) t := by
    unfold w392675
    refine w660159 fun α _ => ?_
    congr 1
    show w851296 w.W (fun o => w487558 p (X (pos α)) o + w487558 p (W α) o) = w851296 w.W (fun o => (E o + f (Z o)) α)
    have : (fun o => w487558 p (X (pos α)) o + w487558 p (W α) o) =
        fun o => RingHom.kerLift p.1.ι ((E o + f (Z o)) α) := by
      funext o
      simp only [w730890, w388461, w508491, Pi.add_apply, map_add, RingHom.kerLift_mk, w487558, w178017.w623945]
      exact add_comm _ _
    rw [this]
    exact w137782 _ _ (RingHom.kerLift_injective _) _
  have hr : w392675 w.W (fun α => w487558 p (W α)) t = w392675 w.tov166225.W (fun α o => E o α) t := by
    unfold w392675
    refine w660159 fun α _ => ?_
    congr 1
    show w851296 w.W (w487558 p (W α)) = w851296 w.W (fun o => E o α)
    have : w487558 p (W α) = fun o => RingHom.kerLift p.1.ι (E o α) := by
      funext o
      simp only [w730890, RingHom.kerLift_mk, w487558, w178017.w623945]
    rw [this]
    exact w137782 _ _ (RingHom.kerLift_injective _) _
  rw [hl, hr]
  exact key

end w883580.Field.v690086.w993584.w198344.w468100
