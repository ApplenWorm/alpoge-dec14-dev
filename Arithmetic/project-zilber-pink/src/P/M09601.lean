import P.M00576
import P.M86607
import P.M23623
import P.M32157
import P.M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w990750
open Matrix w559729 Filter
open w692049 (w555103)
variable {n l m m' p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : w151962 n m R} {a' : w151962 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : w427199 n A} {π : A}
theorem w422338 (ty : w372996) (nat : w123242) (w656176 : w186554) : w453426 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun p _ _ H μ Λ _ => w613442 p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := w056184 s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨w915672, -, h3⟩ := w656176 n l H s
  exact ⟨c0 + c1 + c2 + w915672, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
variable (K : w613442 p H μ Λ) (o : a.v364617 p H μ Λ) (d : w544874 p I π)
include K o d
omit K o d
variable {D : w063846} {C : D.v410370} [Fact p.Prime] (e : w579524 D C p) {M : ℕ} {c : w933418.w289150 e.w C e.s M}
omit e in
theorem w099073 (ty : w372996) (nat : w123242) (w656176 : w186554) : w181655 := fun D C g _ => (w422338 ty nat w656176 _ _ g.H g.hH.1).v817128 fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨w305302 e m, fun φ f => ⟨w219399 e m f, fun φ' f' A _ ψ x G => w280671 e (h.2 ⊤ p _ Fact.out c (w569586 e.tow681938)) m f f'⟩⟩⟩
end w581521.w380013.w990750
