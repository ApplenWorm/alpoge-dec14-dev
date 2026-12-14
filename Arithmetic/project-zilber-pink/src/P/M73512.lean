import P.M34072
import P.M13423
import P.M12715
import P.M10160
import P.M77963

set_option autoImplicit false
noncomputable section
namespace w837530.w450164
open Matrix w581521 w581521.L w581521.w234091 w399838 w399838.K
open w399838.w276988 (w899648 w763140)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : w063846}
variable (g : w265480 F)
include g
theorem w984098 {c : ℕ} (c1 : c ≤ A 30 R) (h : ∀ U X, w591806 U X → ∀ y, D.w496948 U y → ∃ N ≤ (X + 2) ^ c, D.v699124 U N) (red : w399838.w883958 F) (s : w224615 D R)
    {U V : w508236 D.n} {y m n} (u : D.w496948 U y) (v : D.w496948 V y) (w : D.w496948 (U ⊔ V) y)
    (m1 : m ≤ R) (d : D.v699124 U m) (n1 : n ≤ R) (e : D.v699124 V n) : ∃ N ≤ w733626 F R, D.v699124 (U ⊔ V) N := by
  obtain ⟨γ, hγ, r⟩ := (red D R s).1 y u.1
  have a := fun γ h => (((w229411 D 3).1 γ).1 h).1
  have tr := fun U (o : D.w496948 U y) => (v286093.v159054 w229411 w748808 (a γ hγ) o).1
  have k : ∀ U N, D.w496948 U y → N ≤ R → D.v699124 U N → w591806 (U.map (w430843 γ).mulVecLin) ((w601798 g s.1).v836415 2 * R ^ 2) := fun U N o l d => by
    obtain ⟨p, q⟩ := w581521.w234091.w229290 (v286093.w497516 (a γ hγ) d)
    refine w006108.w487574 q (tr U o) fun i => Submodule.subset_span ⟨(q.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (p *ᵥ Pi.single i 1) j = p j i by simp]
    exact ((red D _ (w899648 s (J.v124077 g R))).2.1 _ _ N p r (tr U o) q j i).trans
      (by exact_mod_cast Nat.mul_le_mul_left (F (F R)) (Nat.pow_le_pow_left l 2))
  obtain ⟨N, l, w807418⟩ := h _ _ (w475849.v479243 (k U m u m1 d) (k V n v n1 e)) _ (Submodule.map_sup U V (w430843 γ).mulVecLin ▸ tr _ w)
  have : w219439 (w601798 g s.1) c 4 := ⟨c1.trans (w349825 g (n := 4) (by omega) R)⟩
  refine ⟨N, l.trans (o097893 (w601798 g s.1) _ 99), ?_⟩
  have := v286093.w497516 (a _ (inv_mem hγ)) w807418
  rwa [← Submodule.map_sup, ← Submodule.map_comp, ← mulVecLin_mul, show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 γ).2, mulVecLin_one,
    Submodule.map_id] at this
end w837530.w450164
