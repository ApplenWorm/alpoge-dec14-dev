module
public import P.M77306
import P.M74183
import P.M08247

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace w883580.Field.w865716.w238274
open w357961 w357961.w080701

theorem w160262 {Γ₁ Γ₂ w753440 w244285 : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype w753440] [Fintype w244285]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup w753440] [AddCommGroup w244285] {N : ℕ}
    (A : w131897 → Γ₁) (B : w131897 → Γ₂) (C : w131897 → w753440) (w007812 : ℕ → w131897 → w753440) (w065886 : ℕ → w131897 → w244285)
    (h : w369767 fun ω => (A ω, B ω, C ω, fun i : Fin N => (w007812 i ω, w065886 i ω))) (j : ℕ) (hj : j < N) :
    w369767 fun ω => (A ω, B ω, w007812 j ω, fun i : Fin 0 => (w007812 i ω, w065886 i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × w753440 × (Fin N → w753440 × w244285) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) : Γ₁ × Γ₂ × w753440 × (Fin 0 → w753440 × w244285)))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (w904530 f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

end w883580.Field.w865716.w238274

namespace w883580.Field.w865716
open w357961 w357961.w080701 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w007653 (j : ℕ) (hj : j < G.N) :
    w369767 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.w007812 j ω, fun i : Fin 0 => (G.w007812 i ω, G.w065886 i ω)) :=
  w238274.w160262 _ G.Z G.R G.w007812 G.w065886 G.w405995 j hj

def w526444 (j : ℕ) (hj : j < G.N) : w865716 b c where
  q₀ := G.q₀
  e := G.e
  n := G.n
  N := 0
  B₀ := G.B₀
  R' := G.R'
  w130094 := G.w130094
  w902297 := G.w902297
  π := G.π
  w212115 := G.w212115
  law := G.law
  w473216 := G.w473216
  w992280 := G.w992280
  w671160 := G.w671160
  le_u := G.le_u
  w761746 := G.w761746
  w680596 := G.w680596
  X := G.X
  Z := G.Z
  R := G.w007812 j
  w007812 := G.w007812
  w065886 := G.w065886
  w405995 := G.w007653 j hj

theorem w796384 {k : ℕ} (hk : k < G.n) : w369767 (G.X k) :=
  w603657.w790065 G hk

end w883580.Field.w865716

namespace w883580.Field.w865716
open w357961 w357961.w080701 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w077896.w526444 {w : w883580.Field.v690086.w178017 L} {G : w865716 (w.v072991 1) w.w809109} {c : ℕ} {sc : w816080} {g : w566519}
    {p₀ : v921748 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (j : ℕ) (hj : j < G.N) :
    (G.w526444 j hj).w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.w654594, h.w003953, h.w727326, h.w993878, h.w804391, h.card_le, h.w990192, h.w432583, h.w059889, h.w627466, h.size_le, h.w694187,
    h.share, h.w880505, h.w001496, h.w198360, h.w137594, h.w372963, h.w241515⟩

end w883580.Field.w865716
