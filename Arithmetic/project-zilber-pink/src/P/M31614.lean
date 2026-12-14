module
public import P.M01645
public import P.M58996

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field
open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

theorem w802192 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, w849085 n (a α)) (h1 : ∀ α, ∀ μ ∈ v383305 p, a α 0 μ ≤ 1) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : w131897 → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E)
    (hi : Indep E Z) :
    Cone.v896483 S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ w851296 W Z =
      Cone.v896483 S n a E ⊞₂ w851296 W Z := by
  classical
  obtain ⟨w745764, hi'⟩ := hi.w381272 hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := w548543 (Cone.w339247 S ha).eqv (Cone.w717079 S ha h1) w745764 hi' fun d α => κ α d
  have w721131 : ∀ α, w369767 fun ω => E ω α := fun α =>
    hE.comp (w904530 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have w266278 : Cone.v896483 S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.v896483 S n a E :=
    w660159 fun α _ => Cone.w865065 S (ha α) (u α) (w721131 α)
  rw [w266278, one_smul] at key
  exact key

end w883580.Field
