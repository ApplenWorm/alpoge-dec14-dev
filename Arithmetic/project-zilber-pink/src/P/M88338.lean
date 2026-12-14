import P.M79516
import P.M72776
import P.M62684
set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open w581521.w380013 w540130

theorem w353206 (w644784 : w460388) : w108165 := fun p e m => by
  obtain ⟨-, -, pd, -, -, -, w398963, -⟩ := w644784.2 p e
  have hp : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 e.v.hp.1.one_lt
  have h0 := (inv_pos.2 (one_pos.trans p1)).trans_eq hp.symm
  have h1 := hp.trans_lt (inv_lt_one_of_one_lt₀ p1)
  refine ⟨w501216 e.w285451 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => w442963.w380268 c) fun _ _ _ _ _ c _ _ => w442963.v849161 c,
    w206100 e.w285451 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => w442963.w380268 c) (fun _ _ _ _ _ c _ _ => w442963.v849161 c) e.ι w398963,
    fun G ev w521630 A ρ B w858269 r1 r2 d h => w377627 e.w285451 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => w442963.w380268 c) (fun _ _ _ _ _ c _ _ => w442963.v849161 c)
      e.v.w173738 (fun _ c => w442963.w469408 c) G ev w521630 A ρ B w858269 (by rwa [hp]) r2 d ?_⟩
  rwa [hp, Real.inv_rpow p.cast_nonneg, ← Real.rpow_neg p.cast_nonneg]
end w581521.w438664
