import P.M54956
import P.M91580

set_option autoImplicit false
noncomputable section
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
variable {D : w063846} {C : D.v410370} {m₀ l Y : ℕ} {ζ : ℂ} {c₀ : Fin (C.r 3)} {g : w207321} (hx : v568754.w444342) (R : w682678 D g) {j : Bool}
  {v : w541248 g} (w573381 : v ∈ g.X)
include hx w573381

theorem w277905 {f : w295602 D.n ℝ → ℂ} (hf : f ∈ D.w414667) : AnalyticAt ℂ (fun v => f (R.pt j v)) v :=
  let ⟨_, a, e⟩ := ((hx D).2.1 f hf.1).2.1
  ((a _ ⟨_, (R.mem j v w573381).1, rfl⟩).comp_of_eq (R.w464246 j v w573381) rfl).congr
    ((g.op.eventually_mem w573381).mono fun w b => (e _ (R.mem j w b).1).symm)
theorem w532408 (Λ : w046264 C ζ m₀ l Y) (h0 : C.θ 3 (R.pt j v) c₀ ≠ 0) (a : Λ.A) : AnalyticAt ℂ (fun v => Λ.U c₀ (R.pt j v) a) v :=
  (w277905 hx R w573381 (Λ.w499379 a)).fun_div ((w277905 hx R w573381 ((v381367 C).w499379 c₀)).fun_pow _) (pow_ne_zero _ h0)

end w581521.H.E
