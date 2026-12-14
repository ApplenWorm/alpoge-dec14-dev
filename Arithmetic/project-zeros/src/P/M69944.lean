module

public import P.M91130
public import P.M48164
public import P.M72078

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.v599355

open Classical in
def w766293 (η : ℝ) (i₀ w202795 : ℕ) : Finset ℕ :=
  (Finset.range (i₀ + w202795)).filter fun i => w864605 η ((i : ℤ) - i₀)

theorem w486702 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) {m : ℕ} (hm : 1 ≤ m) (i₀ w202795 : ℕ)
    (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) (i : ℕ) :
    (w891380 η m i).w321324 h η = v359527.w176730 (w539914 h η hh hη w018422 i₀ w202795) (w766293 η i₀ w202795) m i := by
  rw [w293231 hh hη w018422 i₀ w202795]
  congr 1
  funext j k
  by_cases hb : w864605 η k
  · have w532320 : 0 ≤ k := by
      by_contra hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hneg))
      have w371724 : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.mpr w371724
      linarith [hb.1]
    have w578897 : k < w202795 := by
      have hl := Real.log_le_log (Real.exp_pos _) hb.2
      rw [Real.log_exp] at hl
      have h2 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have h3 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]; linarith
      have h4 : Real.log 2 / η ≤ (w202795 : ℝ) := by
        rw [w407437]; exact Nat.le_ceil _
      have h5 : ((k + 1 : ℤ) : ℝ) < ((w202795 : ℤ) : ℝ) := by push_cast; linarith
      have w911673 : k + 1 < (w202795 : ℤ) := by exact_mod_cast h5
      omega
    have hU : (k + (i₀ : ℤ)).toNat ∈ w766293 η i₀ w202795 := by
      simp only [w766293, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
      rw [e]; exact hb
    unfold w891380 w101658
    rw [if_pos hb, if_pos ⟨by omega, by omega, hU⟩]
    exact (w450600 hm i j k).symm
  · unfold w891380 w101658
    rw [if_neg hb, if_neg]
    rintro ⟨h0, -, hU⟩
    simp only [w766293, Finset.mem_filter, Finset.mem_range] at hU
    apply hb
    have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
    have h3 := hU.2
    rw [e] at h3
    exact h3

end w920300.Base.w153456
