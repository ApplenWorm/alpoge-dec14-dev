import P.M61879
import P.M37779
import P.M22255
import P.M03612

namespace w439130.w276051.w524217

open w439130.w611278 w595962

def w844262 (M₀ : ℕ → ℕ) : ℕ → ℕ → ℕ := w911269 (fun g n => 4 * w054315 g (n + 1)) (fun _ => 4) M₀

def w666294 (S G G₁ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  w919372 (fun g n M d => w860485 g M (n + 1) * d)
    (w555207 S w041511 (w653052 E.w858269 G G₁ G))

theorem w122694 {M₀ S G G₁ : ℕ → ℕ} (hS : w364882.v334149 G) (hG : w364882.v129817 G)
    (hC : w250134.w618655.w815477 G₁) (h : w760517 S M₀) : w316655 (w844262 M₀) (w666294 S G G₁) :=
  w744429 w041746 hS hG hC h w552003 w515775 w791345

attribute [local irreducible] Computable w860485 w054315 in
theorem w607886 (h : w524339) : w008643 :=
  have hB : Computable E.w858269 := E.v798222.w341237.2 _ _ E.w497490.w956071 E.v798222.w341237.1
  w367454 E.w858269 hB w041746 h (M₁ := fun g n => 4 * w054315 g (n + 1))
    (C₁ := fun g n M d => w860485 g M (n + 1) * d) (M₂ := fun _ => 4) w436652
    w830441 (.const 4) w552003 w515775 w791345

end w439130.w276051.w524217
