import P.M08194

noncomputable section
namespace w439130.E.w541061.w727035
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

theorem w331550 (w960514 : w300915) (w909655 : w761117) (w911481 : w503787) {T : w439130.w673368} {s : w816080} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : w182208 T s m dp w ε) (hH : v724991 T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} (ζ : w075803.w745122 W T.n)
    (σ : ℝ) (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (w388331 : L.w784696 T (w395860 T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : w689164 (w439130.w667447 T.ι T.V)) (h₁ : up T s b u ∈ w395860 T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ w395860 T s) :
    |w919496.rel (L.ev T b u) (L.ev T b' u') - w919496.rel (G.w634623 s ζ E σ y' u) (G.w634623 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have w590955 := (w909655 T s m hH).1
  have w240261 : ∀ x ∈ w395860 T s, (w756867 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (w590955 x hx).2 hw) hε
  have e₁ := le_trans (w388331 _ h₁) (w240261 _ h₁)
  have e₂ := le_trans (w388331 _ h₂) (w240261 _ h₂)
  rw [w960514 T s p W ζ σ E y' hy b u, w960514 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (w911481 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm

theorem w701098 : w820028 := by
  intro w960514 w909655 w911481 T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy w388331 r hr
  have hmem := (w909655 T s m hH).2.2 r hr
  have key := w331550 w960514 w909655 w911481 L hH hε hw ζ σ E y' hy w388331
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end w439130.E.w541061.w727035
