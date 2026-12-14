module
public import P.M70210
public import P.M98778

@[expose] public section

noncomputable section
namespace w439130.w000119
open w439130.v896959

def w555874 (s : ℕ) (w187845 kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  w160667 s (w187845 (w246861 s q t)) (kf (w246861 s q t)) d q t

def w477539 (cF : ℕ → ℕ → ℕ → ℕ) (B w949398 : ℕ → ℕ) (s : ℕ) (w187845 kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  v088870 cF s (w187845 (w246861 s q t)) d q t (B (w949398 (w555874 s w187845 kf d q t)))
    ((B (w949398 (w555874 s w187845 kf d q t)) + 1) * w949398 (w555874 s w187845 kf d q t))

theorem w161319 (q : ℕ) (δ A : ℝ) : w706379 0 q δ A :=
  fun _ _ _ h => absurd h Module.finrank_pos.ne'

theorem w024235 {cF : ℕ → ℕ → ℕ → ℕ} {B w949398 w187845 kf : ℕ → ℕ} {s q : ℕ} (hG : w198344) (hF : w797187 cF)
    (hA : w292731) (hR : w756441) (hS : w592813) (hB : w109773 B) (hO : w872128 w949398) (hc : w316428 q s w187845 kf)
    (hq : 3 ≤ q) (d t : ℕ) : w706379 d q (1 / (t + 1)) (w477539 cF B w949398 s w187845 kf d q t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact w161319 _ _ _
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := hS s (w187845 (w246861 s q t)) (kf (w246861 s q t)) d q t hd hq
  refine hG cF hF hA hR s _ _ d q t _ _ hd hq (hc _) ?_
  unfold w555874
  generalize w160667 s (w187845 (w246861 s q t)) (kf (w246861 s q t)) d q t = k at h1 h2 h3 h4 h5 ⊢
  have hs := hO.1 k
  have w058584 : k ≤ w949398 k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [show d ≤ k by omega])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h5.trans w058584) (h4.trans w058584))

end w439130.w000119
