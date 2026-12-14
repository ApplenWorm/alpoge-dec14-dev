import P.M51641
import P.M46294
import P.M46796
import P.M81095
import P.M42227
import P.M88900
import P.M93410

namespace w439130.w906888
open w357961 w357961.w075803 w439130.E w439130.E.w541061
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

variable {T : w673368} {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : w080701.w630197 p} {A : Type} [Fintype A]

theorem w164913 (L : w182208 T s m dp w ε) (hH : v724991 T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : w672285 W T.n) (Z : A → w131897 → ZMod (p ^ T.n))
    (wr : G.w536022 T.dep → A → v608917 p) (σ : ℝ) (Y : T.V → T.ι → v608917 p) (hY : Y T.o = 0)
    (w918993 : ∀ x ∈ w395860 T s, |w919496.val (x.eval L.val) -
      w919496.val ((x.map (G.v995607.map fun v : w300491 T => Y v.1)).eval (w130487 ξ Z wr σ))| ≤
        w756867 x * ε) :
    ∀ r ∈ T.rules,
      |w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          w919496.rel (w914613 ξ Z wr σ s Y r.S) (w914613 ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |w919496.rel (L.ev T true r.S) (L.ev T false f.P) -
          w919496.rel (w914613 ξ Z wr σ s Y r.S) (w914613 ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          w919496.rel (w914613 ξ Z wr σ s Y r.S)
            (w914613 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, w374840⟩ := w727035.w985863 w750376 w038118 w013403 w831984 w727035.w826203 T s m hH
  have w240261 : ∀ x ∈ w395860 T s, (w756867 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : w689164 (w667447 T.ι T.V)), up T s b u ∈ w395860 T s →
      (up T s b u ⊓ up T s b' u') ∈ w395860 T s →
      |w919496.rel (L.ev T b u) (L.ev T b' u') -
          w919496.rel (w914613 ξ Z wr σ s Y u) (w914613 ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [w727355 ξ Z wr σ s Y hY b u, w727355 ξ Z wr σ s Y hY b' u']
    exact (w436355 _ _ _ _ (w * ε) (w * ε) ((w918993 _ h₁).trans (w240261 _ h₁))
      ((w918993 _ h₂).trans (w240261 _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, w618899⟩ := w374840 r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (w618899 f hf).1, key _ _ _ _ hS (w618899 f hf).2⟩⟩

end w439130.w906888
