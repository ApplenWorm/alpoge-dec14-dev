import P.M97992
import P.M31581

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w243304 Matrix
variable {F : ℕ → ℕ} {S : w911996} (g : w265480 F) (sp : w424436.w864606 F) {D : w063846} {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {R : ℕ}
theorem w637391 (h : w451509 F S) : w050441 F S := fun D _ R e s M l => e ▸ h.nm D M R s l
include sp
theorem w269095.w105799 (h : w269095 D c 𝔱 R) : w424436.w545581 R D c 𝔱 := ⟨h.1, h.2.1, (sp R _ 𝔱 h.1.1 h.1.2.1.1).2 h.2.2.2, w424436.w105967.1 h.2.2.1⟩
theorem w535553 (w072722 : w424436.w435048 F) : w909851 F := fun D c 𝔱 R h => (w072722.1 D c 𝔱 R (h.w105799 sp)).2.2
include g
theorem w235966 (h : w424436.w545581 R D c 𝔱) : w269095 D c 𝔱 (F R) :=
  ⟨w899648 h.1 (g.m768693 R), h.2.1, w763140 (w424436.w105967.2 h.2.2.2) (g.m768693 R), (sp R _ 𝔱 h.1.1 h.1.2.1.1).1 h.2.2.1⟩
theorem w120728 (w723876 : w424436.w057177 F) : w057177 F := fun D 𝔱 R o h => (w723876 D 𝔱 R h.1 (h.w105799 sp).2.2.1 o).imp fun _ k =>
  ⟨o, w097623 h.2.2.2 (g.m768693 R), fun i => w424436.w105967.2 (k.1 i), fun i j => w984196 (k.2 i j)⟩
theorem w059833 (w592866 : w424436.w329620 F) : w329620 (w733626 F) := fun D c 𝔱 R h U r =>
  let ⟨D₁, w141602, φ, z, l, a, b, e, f⟩ := w592866 D c 𝔱 U R (h.w105799 sp) r
  ⟨D₁, w141602, φ, z, l, (w235966 g sp ⟨a, l.one.1.1, b, w424436.w105967.1 a.2.2⟩).up (g.w382937 2), w999189 (fun i j => w984196 (e i j)) (g.w382937 1),
    w763140 (w424436.w105967.2 f) (g.w382937 1)⟩
theorem w475007 (tr : w424436.w804198 F) (w302158 : w424436.w243879 F) : w243879 (w733626 F) := fun D R s => by
  refine ⟨?_, fun k => (w302158 D R s k).1.imp fun _ h => (w235966 g sp h).up (g.w382937 2)⟩
  obtain ⟨y, -, 𝔱, a, b, -, e⟩ := tr D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial) ⟨_, trivial, mem_connectedComponentIn D.mem⟩
  have le : D.v804134 y ≤ 𝔱 := sInf_le a.2
  refine ⟨y, ⟨a.1, Submodule.span_eq_bot.2 ?_⟩, w763140 (w424436.w105967.2 e) (g.w382937 1)⟩
  rintro _ ⟨x, hx, x', hx', rfl⟩
  exact L.w860166.1 (b.ge (le hx')) x (le hx)

end w399838.M
