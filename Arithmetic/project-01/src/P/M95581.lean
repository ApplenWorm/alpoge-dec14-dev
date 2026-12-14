import P.M74378
import P.M03371

set_option autoImplicit false
noncomputable section
namespace w419881.w581204
open MvPolynomial Filter w957154.A

theorem w812138 (w835748 : w261321) (cut : w602770) (cm : w957154.w664428.w209953) : w585076 := fun ι _ b Z ⟨r, _, a, _, ⟨π, B, p1, w858269, _, hB⟩, lt, h⟩ => by
  let I : Ideal (v921748 ι) := ⨅ y ∈ Z, RingHom.ker (eval y)
  have w552650 : ∀ P, P ∈ I ↔ ∀ y ∈ Z, eval y P = 0 := fun P => by simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  obtain ⟨w, wp, le, hw⟩ := w844389 π I fun A m => (mul_eq_zero.1 (MvPolynomial.funext (p := A * B) (q := 0) fun t => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro n
    obtain ⟨x, hx, rfl⟩ := hB t n
    exact (w279976 π x A).symm.trans ((w552650 _).1 m x hx))).resolve_right w858269
  obtain ⟨q, w558785, qp, hq, d⟩ := cm.1 ι Z w wp fun P m => le ((w552650 P).2 m)
  have d' := (((w835748 ι q).1 qp).2.2 Z).2.1 d
  have rel : ∀ π' : Fin (r + 1) → v921748 ι, (∀ i, (π' i).totalDegree ≤ 1) → ∃ A ≠ 0, A.totalDegree ≤ a ∧ bind₁ π' A ∈ q := fun π' l =>
    (lt π' l).imp fun A ⟨n, t, z⟩ => ⟨n, t, hq _ fun y m => (w279976 π' y A).trans (z y m)⟩
  have var : v973332 q r := ⟨qp, v159054 π q (fun A m => hw A (w558785 m)) fun i => (rel _ fun j => by
    cases _root_.finSuccEquiv r j with
    | none => exact (totalDegree_X i).le
    | some k => exact p1 k).imp fun A t => ⟨t.1, t.2.2⟩⟩
  have sub : ∀ x ∈ Z, x ∈ w142202 q := fun x hx => by_contra fun n => by
    obtain ⟨π', A₀, l, n0, w269440⟩ := cut ι q r var x n
    obtain ⟨A, w160042, t, m⟩ := rel π' l
    obtain ⟨A', n', -, z⟩ := (h (bind₁ π' A₀) ((w829585 π' l A₀).trans ((w107540 ((w269440 A).1 m) w160042).trans t))).resolve_left
      (fun z => n0 ((w279976 π' x A₀).symm.trans (z x hx))) π p1
    obtain ⟨y, hy, v, ne⟩ := d' (bind₁ π A') fun m => n' (hw _ (w558785 m))
    exact ne ((w279976 π y A').trans (z y ⟨hy, v ((w269440 A₀).2 dvd_rfl)⟩))
  obtain ⟨y, hy, -⟩ := d' 1 ((Ideal.ne_top_iff_one q).1 qp.ne_top)
  exact ⟨⟨y, hy⟩, fun P Q z => (qp.mem_or_mem (hq _ z)).imp (fun m x hx => sub x hx m) fun m x hx => sub x hx m⟩
end w419881.w581204
