import P.M91512
import P.M33263
set_option autoImplicit false

open MvPolynomial
namespace w675311.F
theorem w266810.v780494 {N n : ℕ} {K : Type} [Field K] {I : Ideal (v288669 N K)} (h : w403748.w755449 n I) (s : v609327 I = I) : I.IsPrime ∧ ∀ l, X l ∉ I := by
  obtain ⟨P, p, m, z⟩ := h.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (v288669 N K) from RingHom.ext map_id, Ideal.map_id] at m
  obtain rfl : P = I := (Ideal.ext m).trans s
  exact ⟨p, fun l u => X_ne_zero l (z _ u (isHomogeneous_X K l))⟩
theorem w860034 : w345249 → v518328 := by
  intro o N n K _ _ O π I _ _ w942729 st _ w527557 g w379032 k _ φ x x0 hx
  choose e f hf h using w379032.2
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin N) (Fin N) O, γ.map O.subtype = g.val := ⟨fun i j => ⟨_, w379032.1 i j⟩, rfl⟩
  obtain ⟨-, m, -, s, -⟩ := o.move N K I g
  have _i := (w266810.v780494 (((o.w727006 N n K I).2 w942729).1 g) (s.trans (congrArg (move g) st))).1
  have c : ∀ p, map O.subtype (w341306.subst γ p) = w341306.subst g.val (map O.subtype p) := fun p => by rw [← hγ]; exact ((o.subst N O p).2.2.2.2.2.1 K O.subtype).1 γ
  refine w266810.v044035 (J := I.comap (map O.subtype)) γ e f hf (fun p => by rw [Ideal.mem_comap, Ideal.mem_comap, c, m]) (fun i l => ?_)
    (fun l u => (w266810.v780494 w942729 st).2 l (by rwa [Ideal.mem_comap, map_X] at u)) φ x0 hx (w527557 k φ _)
  have q := (m _).2 (h i l)
  have u : w341306.subst g.val (∑ j, C ((g⁻¹).val i j) * X j) = X i := by
    rw [show (∑ j, C ((g⁻¹).val i j) * X j : v288669 N K) = w341306.subst (g⁻¹).val (X i) by rw [w341306.subst, aeval_X], (o.subst N K _).2.1, Units.inv_mul, (o.subst N K _).1]
  rw [w341306.subst, map_sub, map_mul, map_pow, show aeval _ (∑ j, C ((g⁻¹).val i j) * X j) = X i from u] at q
  rw [Ideal.mem_comap, map_sub, map_mul, map_pow, c, c, map_X, map_X]
  exact q
end w675311.F
