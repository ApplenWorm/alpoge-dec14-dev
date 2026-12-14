import P.M89270

set_option autoImplicit false
namespace w399838.w930260.w488775
variable [Sc] {S : w632472} {i n : ℕ} {a : ℝ}
instance w078544 {b : ℕ → ℝ} [w488775 S (w369169 b fun X => X * n) i] : w488775 S (w369169 b (HMul.hMul n)) i := w805611 (v := fun X => X * n) fun X => (mul_comm n X).le
instance w836871 {b : ℕ → ℝ} [w488775 S (w369169 b fun X => X + n) i] : w488775 S (w369169 b (HAdd.hAdd n)) i := w805611 (v := fun X => X + n) fun X => (add_comm n X).le
instance w063506 {b : ℝ → ℝ} [w488775 S (v288669 b fun X => X * a) i] : w488775 S (v288669 b (HMul.hMul a)) i := w795824 (g := fun X => X * a) fun X => mul_comm a X
instance w195188 {b : ℝ → ℝ} [w488775 S (v288669 b fun X => X + a) i] : w488775 S (v288669 b (HAdd.hAdd a)) i := w795824 (g := fun X => X + a) fun X => add_comm a X
end w399838.w930260.w488775
