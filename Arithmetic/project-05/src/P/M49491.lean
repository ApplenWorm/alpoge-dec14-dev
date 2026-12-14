module
public import P.M70803

@[expose] public section

namespace w387988

private lemma w754029 {n : ℕ} (d : ℕ) (hn : 0 < n) (i : ℕ) : 0 < n + i * d := by
  omega

private lemma w047250 {n d k i : ℕ} (hi : i < k) : n + i * d ≤ w122886 n d k := by
  unfold w122886
  have := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
  omega

private lemma w396561 {n d p k b : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hb : w122886 n d k < p ^ b) :
    (w674551 n d k).factorization p =
      ∑ j ∈ Finset.Ico 1 b, ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card := by
  unfold w674551
  rw [Nat.factorization_prod (fun i _ => (w754029 d hn i).ne'), Finsupp.finsetSum_apply,
    Finset.sum_congr rfl (fun i hi => Nat.factorization_eq_card_pow_dvd_of_lt hp (w754029 d hn i)
      ((w047250 (Finset.mem_range.mp hi)).trans_lt hb))]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem w621338 {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    (w674551 n d k).factorization p ≤ (Nat.factorial k).factorization p + Nat.log p (w122886 n d k) := by
  set L := Nat.log p (w122886 n d k)
  rw [w396561 hn hp (Nat.lt_pow_succ_log_self hp.one_lt _),
    Nat.factorization_factorial hp (show Nat.log p k < L + 1 + Nat.log p k by omega)]
  have w725415 : ∀ j ∈ Finset.Ico 1 (L + 1),
      ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card ≤ k / p ^ j + 1 := fun j _ =>
    w686336 n k (pow_pos hp.pos j)
      (Nat.Coprime.pow_left j (hp.coprime_iff_not_dvd.mpr hpd))
  calc _ ≤ ∑ j ∈ Finset.Ico 1 (L + 1), (k / p ^ j + 1) := Finset.sum_le_sum w725415
    _ = ∑ j ∈ Finset.Ico 1 (L + 1), k / p ^ j + L := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) L

theorem w430530 {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hH : w122886 n d k < p ^ 2) :
    (w674551 n d k).factorization p = ((Finset.range k).filter (fun i => p ∣ n + i * d)).card := by
  rw [w396561 hn hp hH, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    pow_one]

end w387988
