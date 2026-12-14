import P.M40798
import P.M77097
import P.M28107
import P.M24622
import P.M32013
import P.M05213
import P.M47152
import P.M54771
import P.M06184
import P.M90115
import P.M33986
import P.M47717
import P.M85059
import P.M39659

noncomputable section
namespace w439130.v274497
open w439130.V.v817492 w439130.w906888 w439130.w906888.w487073

namespace w861386

theorem w906381 {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)

theorem w530957 {a : ℕ} {G G' : ℕ → ℕ} (hs : v155653 a G G') (b : ℕ) : (b + 2) ^ 100 ≤ G' b := by
  obtain ⟨⟨hmono, w350180⟩, w453135⟩ := hs
  have w759487 : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := w350180 x
    unfold w522146 at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := w350180 b
    unfold w522146 at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans' (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le w759487 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := w453135 b

theorem w620479 {a : ℕ} {G G' : ℕ → ℕ} (hs : v155653 a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤ G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 := w906381 (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := w530957 hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega

theorem w935450 {a : ℕ} {G G' : ℕ → ℕ} (hs : v155653 a G G') (b : ℕ) : 100 * (b + 2) ^ 4 ≤ G' b :=
  (w906381 (j := 7) (by omega) (by norm_num) (by norm_num)).trans (w530957 hs b)

theorem w689851 {a : ℕ} {G G' : ℕ → ℕ} (hs : v155653 a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 := w906381 (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := w530957 hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega

end w861386

open w861386 v262029.w945044 v262029.w945044.w147431 v262029.w945044.w653397 in
theorem w198555 : w861386 := by
  have short := w752933 (w434280 w913053) w021529
  have w652370 := w799209 V.w661399
  have merge := w107240 (w089453 w913053) (w918205 w796002)
    (w762427 w796002 w913053)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast w689851 hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (w230112 N k a' a'' κ E _ (by omega)).trans (w620479 hs _),
      fun Γ k' hk' => w652370 N n k a' a'' κ E hn Γ k' ?_⟩
    exact (v498324 N k a' a'' κ E Γ _ (by omega)).trans ((w620479 hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨w565547 ζ φ A C, (w105285 ζ φ A g C hcard hC).trans (w935450 hs g),
      merge ζ φ A C⟩

end w439130.v274497
