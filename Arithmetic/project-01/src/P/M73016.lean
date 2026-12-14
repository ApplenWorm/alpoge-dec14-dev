import P.M45289
import P.M04967

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace w675311.E

theorem w004877 : v119115 → w990209 → w763607 := by
  intro o _ N d k J _ _ _ _ G _ n a b e hN hS
  have on : ∀ x, w300491 G x → w662836 (gen G) (RingHom.id k) x := fun x hx => ((o.gen N k J G).1 k (RingHom.id k) x).1.2 hx
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨γ, w927262.v037707 o.gen o.w679575 hS hN hγ fun x x0 hx => ⟨(h x ⟨x0, hx⟩).1, fun ι κ μ l l' S S' => ?_⟩⟩
    refine (w256058.w884626 (RingHom.id k) x γ (G ∘ ι) κ μ l l' S S').trans (sub_eq_zero.2 ?_)
    exact (h x ⟨x0, hx⟩).2 (fun i m => eval₂ (RingHom.id k) x (w627130 (G ∘ ι) κ (μ i) (X m)))
      (fun i j => w927262.v833398 o.gen o.cramer o.w679575 hS hN (on x ⟨x0, hx⟩) ι κ (μ i) j) l l' S S'
  · rintro ⟨γ, h⟩
    exact ⟨γ, h.1, fun x hx => ⟨((o.w679575 N n a b e k J G γ hS hN h.1).1 h k _ x (on x hx)).1,
      fun w hw => w927262.v455516 o.gen h (on x hx) w hw⟩⟩

end w675311.E
