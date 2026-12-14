module
public import P.M91504
public import P.M54887

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w185903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure w901491 (E : w541013 L) (m r : ℕ) (F : ℕ → w541013.w263970 L) (c : ℕ) where
  w501155 : ℕ → (L ≃ₐ[ℚ] L)
  G : w865716 (E.w.v072991 1) E.w.w809109
  C : w944255 E.g m G.n w501155 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T))
  w003953 : (G.q₀ : ℕ) = E.P
  n_eq : G.n = r
  w747782 : G.N = 2
  w970327 : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)
  M_eq : G.M 0 = E.top
  w954104 : ∀ i ≤ G.n, C.w740982 i = E.v500975 (F i)
  w117456 : w947575 E.w G c (w816080.depth E.sc m) E.g E.p w501155
  w050328 : ∀ i ≤ G.n, w733139 E.w E.sc E.w229224 E.B m (C.w740982 i)
  adm : ∀ k < G.n, w668408 E.w E.sc m (G.w990750 k) ∧ w668408 E.w E.sc m (G.M k)
  g : Fin 2 → w328301
  mv : ∀ j : Fin 2, ∀ k < G.n,
    w205776 (g j) (G.X k) = E.w.w425505 1 (G.X k) fun o => G.v911147 k * E.w.w623945 1 (G.w007812 j.1) o
  Ê : w131897 → w778835 E.w.D (E.P ^ r)
  H : Fin 2 → w131897 → w778835 E.w.D (E.w430760 r)
  w405995 : w369767 fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)
  agree : ∀ j : Fin 2, v780494 (fun ω =>
    E.w.w623945 1 (w205776 (g j) fun ω => w909024 (E.w.v072991 1) (G.M 0) (G.w641148 0 ω)) ω ≠
      E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 (H j) ω) ≤ E.sc.τ / 4

end w920300.w185903

end
