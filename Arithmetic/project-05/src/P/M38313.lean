module
public import P.M93186

@[expose] public section
open scoped BigOperators
noncomputable section
namespace w357961.w560388.w546387
open w080701
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : w234091 p m} {d : ℕ} {a : w617383 p m}

theorem w247039 : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem w713785 (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • v663444 l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [w247039.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem w095900 (h : g.1.symm a ∈ low p m d) :
    w357546 ι a = fun ω => ∑ l : Fin d, g.1.symm a l * w357546 ι (w080701.v099498 g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → w617383 p m), w357546 ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, w357546 ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [v489398]
    | insert l s hl ih => simp only [Finset.sum_insert hl, w964112, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • w080701.v099498 g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, w713785 h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [w246463]

theorem w438528 (hg : w666990.w231743 g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [w713785 h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem w707779 (hg : w666990.w231743 g d) (hg' : w666990.w231743 g⁻¹ d) : low p m d = v930599 g fun _ : Fin d => m + 1 := by
  ext a
  rw [w384319 fun _ => le_rfl, ← w247039]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨w438528 hg', fun h => g.1.apply_symm_apply a ▸ w438528 hg h⟩

theorem w957250 (hg : w666990.w231743 g d) (hg' : w666990.w231743 g⁻¹ d) :
    w704569 (w886509 (w490805 (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => w357546 ι (w080701.v099498 g l) ω) ∧
    w704569 (fun ω (l : Fin d) => w357546 ι (w080701.v099498 g l) ω) (w886509 (w490805 (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (v663444 l : w617383 p m) ∈ low p m d := fun l =>
    w247039.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (w216583 ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← w037283, show v489398 _ ι (Finsupp.single (l : ℕ) 1) = _ from w095900 (w438528 hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact w968086 ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem w430724 {N : w943200 p m} (h : N.FG) :
    ∃ (g : w234091 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = v930599 g j :=
  let ⟨d, hd⟩ := w049001.1 h
  let ⟨g, j, _, _, hj, e⟩ := w859952 hd
  ⟨g, d, j, hj, e⟩

end w357961.w560388.w546387
