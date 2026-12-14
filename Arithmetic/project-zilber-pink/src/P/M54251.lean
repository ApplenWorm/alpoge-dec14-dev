import P.M89540
import P.M66024

set_option autoImplicit false
noncomputable section
namespace w399838.w909238.w341589
open w581521 MvPolynomial Filter Topology
open w810138 (w478944)
theorem w032141 (w097175 : v783488.v824674) (w384715 : w581521.Z.w496632) (lv : w581521.F.w249175) : w995890 := fun D M κ _ θ 𝒯 M0 w654583 b c => by
  have q := c.bij.1
  refine ⟨fun v m => (q v m).2 ▸ w561525.w729266.w464246 w097175 c b (q v m).1, fun v m q₀ r => ?_, fun v m v' m' r => ?_⟩
  · obtain ⟨S, Ψ, e, k⟩ := w561525.w729266.v308409 w097175 w384715 c M0 w654583 b (q v m).1
    obtain ⟨a1, a2, a3, -, w560602⟩ := k q₀ r
    rw [(q v m).2] at e
    refine ⟨Ψ, a2, ?_, ((continuousAt_fst (p := (v, q₀))).eventually e).mono fun z h ⟨s, s0, u⟩ => u ▸ (h s s0).2⟩
    filter_upwards [w560602, a1.continuousAt.eventually_ne a3] with p h n ⟨y, w223984, s, _, u⟩
    exact ⟨_, n, h fun j P i o => by rw [u, v840495 i, o _ (q y w223984).1, mul_zero]⟩
  obtain ⟨γ, g, e⟩ := (b.sep _ (q v m).1 _ (q v' m').1).1 r
  have a := ((lv D M).1 γ).1 g
  refine ⟨_, c.w499379 γ a.1, by rw [← e]; exact (q v' m').2, fun w u => ?_⟩
  have n : v089970 γ (c.pt w) ∈ D.X := a.1.2.subset ⟨_, (q w u).1, rfl⟩
  exact ⟨(c.bij.2 _ n).1, (b.sep _ (q w u).1 _ (q _ (c.bij.2 _ n).1).1).2 ⟨γ, g, (c.bij.2 _ n).2.1⟩⟩

end w399838.w909238.w341589
