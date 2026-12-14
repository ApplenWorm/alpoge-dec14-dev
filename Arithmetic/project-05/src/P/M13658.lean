module
public import P.M49794
public import P.M37725
public import P.M52886
public import P.M86062
public import P.M33265
public import P.M85958

@[expose] public section

namespace w387988.w902596

open w351061

private theorem w726460 {ε : ℝ} {K : ℕ} (hK : w481361 ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hK 1 1 2 one_pos one_pos (by simp) rfl
    norm_num at this
  · exact_mod_cast h

theorem w477147 {K : ℕ} (hK : w481361 (1 / (((23 : ℕ) : ℝ) + 1)) K) :
    w779714 (84 + 24 * Nat.log 2 K) :=
  w364507 K
    (w606617 (by positivity) (w726460 hK) hK)

theorem w011276 (hG : w887841) {e K : ℕ}
    (hK : w481361 (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K) :
    w330933 (e + 2) (w334092 K (e + 2)) :=
  w263634 hG w285025 w207417 e K
    (w819944 (by positivity) hK)

theorem w397503 (hτ : w537910) {K : ℕ}
    (hK : w481361 (1 / (((1 : ℕ) : ℝ) + 1)) K) : w436170 (w198190 K) :=
  w143164 hτ K (w381997 (by positivity) hK)

theorem w371662 (hG : w887841) (w252588 : w094369)
    (hτ : w537910) {K : ℕ → ℕ} (hK : ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) :
    w629231 K :=
  w456848 hG w285025 w207417
    w263634 w364507 w252588 hτ
    w143164 hK

end w387988.w902596
