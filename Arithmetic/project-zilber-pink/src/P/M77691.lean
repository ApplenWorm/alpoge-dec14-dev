import P.M88285
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
variable {D : w063846} {T C : ℕ} {x y h : w295602 D.n ℝ} {t : w427199 D.n ℚ}
theorem w774922 : w415280 := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => w933095 c s a.1⟩
theorem w618533 (u : w444407) : w325972 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, w087246, w807418⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (w873925 a).1
  have e := w933095 le_rfl S r ⟨q, q0, by omega, w807418⟩ m.2
  obtain ⟨P, b, ψ, -, K, w445233⟩ := w659545 S
  refine ⟨x, ⟨K.1, ?_⟩, K.w717044 (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := w054271 (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [w445233, v037707] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have w823203 : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have w456038 := (w410405 S k y).trans (w052607 Y (w052607 Y (i := 1) (by rw [pow_one]; linarith) w823203 T.cast_nonneg)
    ((w544884 (w915505 m.1)).trans (w548571 l Y)) ((w130284 m.1).w374192 _))
  have w475049 := w533347 Y w456038 (((w544884 (w915505 K.1)).trans (w548571 l Y)).trans (w487574 Y (by omega)))
  rw [v974390, w564210]
  linarith [w533347 Y w475049 w475049, (w130284 K.1).w011492 y x]
theorem w368515 : w301979 := fun _ u _ => w618533 u
end w581521.w926680.U
