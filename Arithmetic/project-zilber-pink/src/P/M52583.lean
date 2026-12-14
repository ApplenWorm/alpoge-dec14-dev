import P.M71329
import P.M95694
import P.M61201

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.K
open w581521 Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [v405338 K E] {T : w385834 K} {L : w148367 n} {D : w063846}

class w812906 (s : Sc) {n : ℕ} (L : w148367 n) (j : outParam ℕ) : Prop where h : v721114 L (s.v836415 j)
class w387423 (s : Sc) (D : w063846) (j : outParam ℕ) : Prop where h : w224615 D (s.v836415 j)
theorem w812906.dim (h : w812906 s L j) : w219439 s n j := ⟨h.h.1⟩
theorem w219439.v146156 {c : ℤ} (h : |c| ≤ s.v836415 j) : w219439 s c.natAbs j := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs c).trans_le h)⟩
instance w812906.c [h : w812906 s L j] {x y z} : w219439 s (L.c x y z).natAbs j := .v146156 (h.h.2 x y z)
instance w387423.v276258 [h : w387423 s D j] : w812906 s D.L j := ⟨h.h.2.1⟩
instance w387423.dim [h : w812906 s D.L j] : w219439 s D.n j := h.dim
instance w387423.y [h : w387423 s D j] : w779472 ℝ s D.y₀ j := ⟨h.h.2.2⟩
theorem w779472.v728589 {A : Matrix (Fin m) (Fin n) ℚ} (h : w599178 (s.v836415 j) A) : w779472 ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
section
variable {A : Matrix (Fin m) (Fin n) ℚ} [w779472 ℚ s A j]
instance w779472.w343542 : w779472 ℝ s (w343542 A) (j + 1) := .w924110
instance w779472.w871141 [v405338 K ℂ] [w682062 K ℂ] : w779472 K s (w926680.w871141 A) (j + 1) := .w924110
instance w779472.w093127 {A : w427199 n ℚ} [w779472 ℚ s A j] : w779472 ℝ s (W.w093127 A) (j + 1) := .w924110
instance w779472.w729349 {x : w295602 n ℚ} [w779472 ℚ s x j] : w779472 ℝ s (w729349 x) (j + 1) := ⟨fun y => (w779472.v343061 (q := x y.1)).al y.2⟩
instance w779472.v930430 [v405338 K ℂ] [w682062 K ℂ] {γ : w473129 D.n} [∀ x y, w219439 s (γ.1 x y).natAbs j] : w779472 K s (w964983.v930430 D γ) (j + 1) := .w303928
variable [v405338 ℝ α] {f : α → w295602 n ℝ} [h : w299855 ℝ s f i] [w219439 s n k]
instance v921748.w039537 : v921748 ℝ s (fun a => W.w039537 A (f a)) (max i (max j k) + 3) :=
  have : w219439 s (v811181 ℝ α) i := ⟨h.p.c⟩
  (w299855.v481252 (M := fun _ => w581521.w343542 A)).up
instance v921748.v089970 {γ : w473129 n} [∀ x y, w219439 s (γ.1 x y).natAbs l] : v921748 ℝ s (fun a => v089970 γ (f a)) (max i (max l k) + 3) :=
  have : w219439 s (v811181 ℝ α) i := ⟨h.p.c⟩
  (w299855.v481252 (M := fun _ => γ.1.map (Int.cast : ℤ → ℝ))).up
instance v921748.v337716 : v921748 ℝ s (fun a => v337716 (f a)) i := ⟨h.p.c, fun y => (v921748.w791197 (h := .v987712 (h := h.p))).h y.2⟩
end
section
variable [CommRing E] [w682062 K E] [u : w812906 s L j]
instance v921748.ad [v405338 K α] {f : α → Fin n → E} [h : w299855 K s f i] : v921748 K s (fun a => ad L E (f a)) (max i j + 3) :=
  have := h.p; have : w219439 s (v811181 K α) i := ⟨h.p.c⟩; have := u.dim
  (inferInstance : v921748 K s (fun a => ∑ x, f a x • (L.c x).map (Int.cast : ℤ → E)) _).up
instance w779472.w825663 : w779472 K s (w825663 L E) (j + 4) :=
  have := u.dim
  ⟨(show Matrix.of (fun x y => ((L.c x).map (Int.cast : ℤ → E) * (L.c y).map (Int.cast : ℤ → E)).trace) = w581521.w825663 L E from
    Matrix.ext fun x y => by simp [w581521.w825663, trace, mul_apply]) ▸ v015092 s _⟩
end
variable [u : w812906 s D.L j]
instance v921748.e2 [v405338 K α] [v405338 K ℂ] [w682062 K ℂ] {f : α → w295602 D.n ℂ} [h : w299855 K s f i] : v921748 K s (fun a => D.e2 (f a)) (max i j + 7) :=
  have : w219439 s (v811181 K α) i := ⟨h.p.c⟩
  (inferInstance : v921748 K s (fun a => 1 + w581521.ad D.L ℂ (f a) + (2 : ℂ)⁻¹ • w581521.ad D.L ℂ (f a) ^ 2) _).up
variable [v405338 ℝ α] {f g : α → w295602 D.n ℝ} [h : w299855 ℝ s f i]
instance v921748.w456816 : v921748 ℝ s (fun a => N.w456816 D (f a)) (max i j + 7) :=
  have : w219439 s (v811181 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : v921748 ℝ s (fun a => 1 + (2 : ℝ) • w581521.ad D.L ℝ (f a) ^ 2) _).up
instance v921748.w569409 : v921748 ℝ s (fun a => D.w569409 (f a)) (max i j + 10) :=
  have : w219439 s (v811181 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : v921748 ℝ s (fun a => -(w825663 D.L ℝ * N.w456816 D (f a))) _).up
instance v921748.w770535 [w299855 ℝ s g k] : v921748 ℝ s (fun a => w926680.w770535 D (f a) (g a)) (max i (max j k) + 14) :=
  (inferInstance : v921748 ℝ s (fun a => g a ⬝ᵥ D.w569409 (f a) *ᵥ g a) _).up
instance v921748.w046811 : v921748 ℝ s (fun a => D.w046811 (f a)) (max i j + 3) := v921748.ad (f := fun a => w581521.v337716 (f a))
instance v921748.pm : v921748 ℝ s (fun a => D.pm (f a)) (max i j + 8) :=
  have : w219439 s (v811181 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : v921748 ℝ s (fun a => (2 : ℂ)⁻¹ • (I • D.w046811 (f a) - D.w046811 (f a) ^ 2)) _).up
instance v921748.v132842 : v921748 ℝ s (fun a => D.v132842 (f a)) (max i j + 8) :=
  have : w219439 s (v811181 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : v921748 ℝ s (fun a => -((2 : ℂ)⁻¹ • (I • D.w046811 (f a) + D.w046811 (f a) ^ 2))) _).up

end w399838.K
