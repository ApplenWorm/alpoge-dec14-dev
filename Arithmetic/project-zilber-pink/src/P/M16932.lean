module
public import P.M64423
import P.M45986
import P.M11309

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

namespace w657597
variable (𝔟 w359321 : w657597 M)
theorem w494597 (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).w324956 g q = w264436 fun _ => S := w042289.w494597 hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem w668166 (q : ℕ) : Monotone fun e => ((𝔟.b e).v663963 (w741098 g e)).map (trunc K q e) :=
  w042289.w245287 (w042289.w667821 𝔟 hg) q
theorem w476950 (q : ℕ) : w322504.w553964 (𝔟.w324956 g q) = q * 𝔟.v857391 := w042289.w476950 𝔟 hg q
theorem w199389 : (𝔟.w324956 g 1).map (v724479 K 1 0) = 𝔟.v892529 (w110438 g) := w042289.w199389 𝔟 hg
theorem w147143 {q q' : ℕ} (h : q ≤ q') : (𝔟.w324956 g q').map (trunc K q q') = 𝔟.w324956 g q := by
  simpa only [w042289.w197430 𝔟 hg] using w042289.w962949 _ h
theorem w646632 (q i : ℕ) : (𝔟.w324956 g (q + i)).v663963 (w165934 (X ^ i) q (q + i)) = 𝔟.w324956 g q := by
  simpa only [w042289.w197430 𝔟 hg] using w042289.w836709 _ q i
theorem w871760 (r : K[X]) (q : ℕ) : (𝔟.w324956 g q).map (w165934 r q q) ≤ 𝔟.w324956 g q := by
  simpa only [w042289.w197430 𝔟 hg] using w042289.w573863 _ r q
end
theorem w724590 {𝔟 w359321 : w657597 M} (h : 𝔟 ≤ w359321) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    𝔟.w324956 g q ≤ w359321.w324956 g q :=
  iSup_mono fun e => v747052.Sub.v146988 _ (v747052.Sub.v698166 _ (v186788.1 h e))
theorem w363276 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => w322504.w553964 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).v663963 (w194193 (g v) (q v) _)) -
      w322504.w553964 (𝔟.b e)) atTop (𝓝 (∑ v, w322504.w553964 (M := M) (𝔟.w324956 (g v) (q v) ⊓ Λ v))) :=
  w042289.w363276 𝔟 q hg w560302 Λ
section
variable {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
include hφ
theorem _root_.w357961.w904492.w524309 (ι : Type) [Fintype ι] (A : M.Sub ι) : w322504.w553964 (M := N) (φ.app ι A) = w322504.w553964 A :=
  w042289.w524309 φ hφ A
theorem w884748 (p : K × K) : (𝔟.hom φ).v892529 p = φ.app Unit (𝔟.v892529 p) :=
  (iSup_congr fun _ => (φ.w169061 _ _).symm).trans (w042289.w962411 φ hφ _).symm
theorem w531692 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).w324956 g q = φ.app (Fin q) (𝔟.w324956 g q) := by
  exact (iSup_congr fun e => by rw [φ.w169061, φ.w884161]; rfl).trans (w042289.w962411 φ hφ _).symm
theorem w970104 : (𝔟.hom φ).v857391 = 𝔟.v857391 ∧ ((𝔟.hom φ).w015542 ↔ 𝔟.w015542) ∧ (𝔟.hom φ).v201174 = 𝔟.v201174 :=
  w042289.w966847 fun e => w042289.w524309 φ hφ (𝔟.b e)
end
theorem w154097 (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.w091073 γ).v892529 p = 𝔟.v892529 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => by
    change ((𝔟.b e).map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e)).map _ = _
    rw [v747052.Sub.v708928, w911748]
theorem w847364 (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.w091073 γ).w324956 (g * γ) q = 𝔟.w324956 g q :=
  iSup_congr fun e => by
    change (((𝔟.b e).map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e)).v663963 _).map _ = _
    rw [w582074, ← v747052.Sub.v915491, w042289.w239749 (w879700 γ.det_ne_zero e)]
theorem w015572 (γ : GL (Fin 2) K) :
    (𝔟.w091073 γ).v857391 = 𝔟.v857391 ∧ ((𝔟.w091073 γ).w015542 ↔ 𝔟.w015542) ∧ (𝔟.w091073 γ).v201174 = 𝔟.v201174 :=
  w042289.w966847 fun e =>
    w042289.w669972 (w042289.w489767 (w879700 γ.det_ne_zero e)) _
theorem w776245 (Λ : w143928 K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).v892529 p = 𝔟.v892529 (Λ.φ p.1, Λ.φ p.2) :=
  w042289.w776245 𝔟 Λ hp
theorem w101167 (Λ : w143928 K) :
    (𝔟.pull Λ).v857391 = 𝔟.v857391 ∧ ((𝔟.pull Λ).w015542 ↔ 𝔟.w015542) ∧ (𝔟.pull Λ).v201174 = Λ.q * 𝔟.v201174 :=
  ⟨w042289.w338522 𝔟 Λ, w042289.w203186 𝔟 Λ, w042289.w101167 𝔟 Λ⟩
theorem w144339 (Λ : w143928 K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).w324956 (w004295 s) n = w889322.pull Λ.q (𝔟.w324956 (w004295 (Λ.up 1 s))) n := by
  rw [w042289.w144339 𝔟 Λ (by rw [w554659]; exact one_ne_zero), w042289.w461347]
end w657597
end w904492
end w357961
