import P.M20610
import P.M87340
import P.M02019
import P.M90223

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w105255
open w581521 Matrix Complex w581521.L w581521.w926680.A w581521.w569026.w544176 Function
open W (v699051 w748115 v426578 w039537)
open w926680 (w277309 w380327 w816164 w738794)
open w964983 (v930430 w731612)
open w964983.P (w350410 w893910)
open w693945 (v381367 w220534 w857491 v665522 w249014)
variable {F : ℕ → ℕ} {R B a k : ℕ} {D D' : w063846} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : w295602 D.n ℝ}

theorem w011351 {σ τ : Type} {α : Matrix σ τ ℚ} (h : w599178 R α) (i j) : (R.factorial : ℚ) * α i j ∈ (⊥ : Subring ℚ) := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos
    ((K.v783589.w085240 R (α i j) (K.w891315.w174985 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
  exact Subring.mem_bot.2 ⟨k * (α i j).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
theorem w223394 {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : w524132 R) (c : Fintype.card ι ≤ R) (h : ∀ i, w123946 R (f i)) :
    w123946 (A 1 R) (∑ i, f i) := w203318 (w060607.w430289 c fun i _ => h i) (w060607.w461592 b)
theorem w875245 {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : w524132 R) (c : Fintype.card ι ≤ R) (h : ∀ i, w123946 R (f i)) :
    w123946 (A 1 R) (∏ i, f i) := w203318 (w060607.w924825 c fun i _ => h i) (w060607.w461592 b)
theorem w062780 (b : w524132 R) (n : D.n ≤ R) (h : w599178 R α) (s : w436018 ℝ R y) : w436018 ℝ (A 2 R) (w343542 α *ᵥ y) := fun j =>
  w223394 (R := A 1 R) (w693945.w641148 b) (v381367 ((Fintype.card_fin _).trans_le n)) fun i => w203318 (w060607.w722621
    (K.w891315.w174985 (Rat.castHom ℝ) (h j.1 i)) (s (i, ())) (le_trans (by norm_num) b)) (w060607.w461592 b)
theorem w974910 (g : w265480 F) {j : ℕ} (h : a ≤ A j (F (F (F B)))) (l : j ≤ 9 := by omega) : a ≤ w733626 F B :=
  (h.trans (w599283 l _)).trans ((g.le _).trans (w429721 g (j := 4) (k := 99) (by omega) B))
theorem toF (g : w265480 F) {j : ℕ} (h : a ≤ A j B) (l : j ≤ 9 := by omega) : a ≤ F B := (h.trans (w599283 l _)).trans (g.le _)
theorem w616981 (w603763 : w964983.w418758) {κ : Type} [Fintype κ] {u : w295602 D.n ℝ → κ → ℂ} (h : w806956 D k u) (hy : y ∈ D.X) : u y ≠ 0 := fun z => by
  obtain ⟨g, O, o, -, t⟩ := w603763 D 3 three_pos dvd_rfl y hy
  obtain ⟨E, e1, e2, -⟩ := t 1 (w964983.P.w902096 D).one_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin hy o)).eventually_ne one_ne_zero))
  obtain ⟨p, q⟩ := hN (k * (N + 1)) (N.le_succ.trans (Nat.le_mul_of_pos_left _ h.1))
  obtain ⟨C, c⟩ := h.2 _ _ p.1
  exact left_ne_zero_of_mul q (by simpa [z] using c y hy)

end w399838.w561525.w105255
