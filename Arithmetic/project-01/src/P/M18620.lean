import P.M30299
import P.M43739

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M L : w870640} [NumberField K] [NumberField M] [NumberField L] {A : w589644 K} {e : w340002 →+* ℂ}
  {ε : ℚ → w340002} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)}
omit [NumberField K] [NumberField M]

theorem w269095.v482476 (h : w269095 A X π) (w702372 : l ≠ 0) (k : ∀ a ∈ w123946.w829584 _, π (l • a) = 0) :
    w265173 X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.w457948.sg, ⟨fun _ => w405206, by simp, w702372, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem w269095.w384715 (h : w269095 A X π) (w702372 : l ≠ 0) (k : ∀ a ∈ w123946.w829584 _, π (l • a) = 0) {γ : v419327 K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : v790910.w207321 A, (8 * l) • P = 0 → γ • P = P) :
    w925012 ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end w357067.w664428

end
