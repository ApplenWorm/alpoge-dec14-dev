import P.M09089

open scoped BigOperators
noncomputable section
namespace w439130.E.w497490
namespace w397504

theorem w148268 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := w148268 a ha n
    nlinarith

theorem w634932 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := w148268 _ (by linarith) c
  nlinarith

theorem w000874 (b : ℕ) : 0 ≤ w981723 b := by
  have h : 0 ≤ w491053 b (v130047 b) := by unfold w491053 w929975 w246706; positivity
  unfold w981723
  have := le_max_right (max (max (w002476 b (v130047 b)) (w155441 b (v130047 b))) (w353513 b (v130047 b))) (w491053 b (v130047 b))
  linarith

theorem w450888 (b : ℕ) (hb : 1 ≤ b) : w981723 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := w634932 b hb
  have hc0 : |v130047 b| = 65 * (b : ℝ) + 5 := by
    unfold v130047
    rw [abs_of_nonneg (by positivity)]
    ring
  have w347809 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right w347809 (by linarith)
  have w085608 : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have w207706 : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : w491053 b (v130047 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [w491053, w929975, w246706, hc0]; nlinarith
  have w690237 : w353513 b (v130047 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [w353513, w491053, w587588, w929975, w602260, w246706, hc0]; nlinarith
  have w420806 : w002476 b (v130047 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [w002476, w353513, w491053, w587588, w752234, w022712, w929975, w602260, w246706, hc0]; nlinarith
  have w274997 : w155441 b (v130047 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [w155441, w353513, w491053, w587588, w752234, w022712, w929975, w602260, w246706, hc0]; nlinarith
  have hmax := max_le (max_le (max_le w420806 w274997) w690237) hT
  unfold w981723
  nlinarith

theorem w792861 (b k : ℕ) (hk : 1 ≤ k) : 0 < w791079 b k ∧ w791079 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * w791079 b k ≤ 1 ∧ w981723 b * k * w791079 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := w000874 b
  have w960916 : 0 ≤ w981723 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < w981723 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (w981723 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < w791079 b k := by unfold w791079; exact lt_min one_pos (lt_min h1 h2)
  have e1 : w791079 b k ≤ 1 := by unfold w791079; exact min_le_left _ _
  have e2 : w791079 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold w791079; exact (min_le_right _ _).trans (min_le_left _ _)
  have w694113 : w791079 b k ≤ (1 / (k : ℝ)) / (w981723 b * k + 1) := by
    unfold w791079; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left w694113 w960916
    have h4 : w981723 b * k * ((1 / (k : ℝ)) / (w981723 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def w240417 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def w466947 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * w240417 b k + 2 * b)
def v769625 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * w240417 b k ^ (b + 2)) ^ (8 * n ^ 2)
def w603554 (b n k : ℕ) : ℕ := 7 * n * v769625 b n k * b * w240417 b k ^ 3 * w466947 b n k ^ 2

theorem w769341 (b n k : ℕ) :
    w472919 b n k = 100 * b * n * w240417 b k ^ 3 * w466947 b n k * w603554 b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (w917417 : b ≤ b') (hnn : n ≤ n') (w058584 : k ≤ k')
include hb hk in
theorem w513632 : 0 < w240417 b k := by
  unfold w240417
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb w917417 w058584 in
theorem w498597 : w240417 b k ≤ w240417 b' k' := by
  unfold w240417
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) w917417
  gcongr
include hb hk w917417 hnn w058584 in
theorem w120493 : w466947 b n k ≤ w466947 b' n' k' := by
  unfold w466947
  have := w498597 hb w917417 w058584
  gcongr
include hb hn hk in
theorem w626771 : 0 < w466947 b n k := by
  unfold w466947
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem w428096 : 0 < v769625 b n k := by
  unfold v769625
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (w513632 hb hk) _)) _
include hb hk w917417 hnn w058584 in
theorem w162837 : v769625 b n k ≤ v769625 b' n' k' := by
  unfold v769625
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : w240417 b k ^ (b + 2) ≤ w240417 b' k' ^ (b' + 2) := pm (w513632 hb hk) (w498597 hb w917417 w058584) (by omega)
  have h3 : 3 ^ (25 + b) * w240417 b k ^ (b + 2) ≤ 3 ^ (25 + b') * w240417 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (w513632 hb hk) _)) h3 h4
include hb hn hk in
theorem w005549 : 0 < w603554 b n k := by
  unfold w603554
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (w428096 hb hk)) (by omega)) (pow_pos (w513632 hb hk) _)) (pow_pos (w626771 hb hn hk) _)
include hb hn hk w917417 hnn w058584 in
theorem w768974 : w603554 b n k ≤ w603554 b' n' k' := by
  unfold w603554
  have h1 := w162837 (n := n) (n' := n') hb hk w917417 hnn w058584
  have h2 := w498597 hb w917417 w058584
  have h3 := w120493 hb hk w917417 hnn w058584
  gcongr
include hb hn hk w917417 hnn w058584 in
theorem w504439 : w472919 b n k ≤ w472919 b' n' k' := by
  rw [w769341, w769341]
  have h2 := w498597 hb w917417 w058584
  have h3 := w120493 hb hk w917417 hnn w058584
  have h4 : w603554 b n k ^ (2 * b) ≤ w603554 b' n' k' ^ (2 * b') :=
    pm (w005549 hb hn hk) (w768974 hb hn hk w917417 hnn w058584) (by omega)
  gcongr
end mono

theorem w692253 (b n k : ℕ) (h : b * n * k = 0) : w472919 b n k = 100 := by
  rw [w769341]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, w240417]

theorem w947723 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem w040872 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem v100079 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem w004186 (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end w397504

open w397504 in
theorem w944859 : w048216 :=
  ⟨fun b hb => ⟨w000874 b, w450888 b hb⟩, fun b k hk => w792861 b k hk⟩

open w397504 in
theorem w177330 : w373782 := by
  intro b b' n n' k k' w917417 hnn w058584
  by_cases h : b * n * k = 0
  · rw [w692253 b n k h, w769341]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact w504439 hb hn hk w917417 hnn w058584

open w397504 in
theorem w956071 : w406575 := by
  have w759487 : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := v100079 w759487 (w004186 2)
  have hE : Computable fun k : ℕ => w240417 (k ^ 2) k := by
    have h := w040872 (w040872 (w040872 (w004186 100) (w947723 hb (w004186 1))) w759487)
      (w947723 (w040872 (w040872 (w040872 (w004186 (10 ^ 4)) (v100079 hb (w004186 2))) (v100079 (w040872 (w004186 2) hb) hb)) w759487) (w004186 1))
    exact h
  have hA : Computable fun k : ℕ => w466947 (k ^ 2) k k := by
    have h := w040872 (w040872 (w004186 4) w759487) (w947723 (w947723 (w004186 5) (w040872 (w947723 hb (w004186 2)) hE)) (w040872 (w004186 2) hb))
    exact h
  have hH : Computable fun k : ℕ => v769625 (k ^ 2) k k := by
    have h := v100079 (w040872 (v100079 (w004186 3) (w947723 (w004186 25) hb)) (v100079 hE (w947723 hb (w004186 2))))
      (w040872 (w004186 8) (v100079 w759487 (w004186 2)))
    exact h
  have hY : Computable fun k : ℕ => w603554 (k ^ 2) k k := by
    have h := w040872 (w040872 (w040872 (w040872 (w040872 (w004186 7) w759487) hH) hb) (v100079 hE (w004186 3))) (v100079 hA (w004186 2))
    exact h
  have h := w947723 (w040872 (w040872 (w040872 (w040872 (w004186 100) hb) w759487) (v100079 hE (w004186 3))) hA)
    (w004186 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * w240417 (k ^ 2) k ^ 3 * w466947 (k ^ 2) k k * w603554 (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := w947723 (w040872 (w040872 (w040872 (w040872 (w040872 (w004186 100) hb) w759487) (v100079 hE (w004186 3))) hA)
      (v100079 hY (w040872 (w004186 2) hb))) (w004186 100)
    exact h2
  have heq : w780137 = fun k : ℕ =>
      100 * k ^ 2 * k * w240417 (k ^ 2) k ^ 3 * w466947 (k ^ 2) k k * w603554 (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact w769341 (k ^ 2) k k
  unfold w406575
  rw [heq]
  exact h'

end w439130.E.w497490
