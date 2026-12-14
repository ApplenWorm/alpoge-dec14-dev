module
public import P.M93186

@[expose] public section
open scoped BigOperators
noncomputable section
namespace w357961.w560388.w546387
open w080701
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : w234091 p m} {d : ℕ} {a : w617383 p m}

private def w371438 (ι : ℕ ↪ ℕ) (ω : w131897) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := w357546 ι a ω
  map_add' a b := congrFun (w964112 ι a b) ω
  map_smul' c a := congrFun (w246463 ι c a) ω

theorem w247039 : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem w713785 (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • v663444 l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [v663444, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = k then a l else 0), Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact w247039.1 h k (by simpa using hk)

private theorem w065173 (hg : w666990.w231743 g d) (l : Fin d) : w080701.v099498 g l ∈ low p m d :=
  w247039.2 fun k hk => Finsupp.notMem_support_iff.1 fun hm => by
    have := Finset.mem_range.1 (hg.2 l l.2 hm)
    omega

theorem w095900 (h : g.1.symm a ∈ low p m d) :
    w357546 ι a = fun ω => ∑ l : Fin d, g.1.symm a l * w357546 ι (w080701.v099498 g l) ω := by
  funext ω
  change w371438 ι ω a = _
  conv_lhs => rw [← g.1.apply_symm_apply a, w713785 h]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem w438528 (hg : w666990.w231743 g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [w713785 h, map_sum]
  exact Submodule.sum_mem _ fun l _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (w065173 hg l)

variable [Fact p.Prime]

theorem w707779 (hg : w666990.w231743 g d) (hg' : w666990.w231743 g⁻¹ d) :
    low p m d = v930599 g fun _ : Fin d => m + 1 := by
  ext a
  rw [w384319 fun _ => le_rfl]
  simp [← w247039]
  exact ⟨w438528 hg', fun h => by simpa using w438528 hg h⟩

theorem w957250 (hg : w666990.w231743 g d) (hg' : w666990.w231743 g⁻¹ d) :
    w704569 (w886509 (w490805 (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => w357546 ι (w080701.v099498 g l) ω) ∧
    w704569 (fun ω (l : Fin d) => w357546 ι (w080701.v099498 g l) ω) (w886509 (w490805 (p ^ (m + 1)) ι d)) := by
  refine ⟨fun ω ω' e => funext fun ⟨n, hn⟩ => ?_, fun ω ω' e => funext fun l => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    have sum :=
      congrFun (w095900 (ι := ι) (a := v663444 k) (w065173 hg' ⟨k, Finset.mem_range.1 hk⟩))
    have : w357546 ι (v663444 k : w617383 p m) ω = w357546 ι (v663444 k : w617383 p m) ω' := by
      rw [sum, sum]
      exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (congrFun e l)
    have lt : ∀ ω : w131897, (ω (v558972 (p ^ (m + 1)) (ι k)) : ℕ) < p ^ (m + 1) := fun ω =>
      (ω _).2.trans_eq (Nat.sub_add_cancel ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow
        m.succ_ne_zero p)))
    rw [w357546, v663444, w037283, v724479, v724479, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
      Nat.mod_eq_of_lt (lt ω')] at this
    exact Fin.ext this
  · exact w968086 ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem w430724 {N : w943200 p m} (h : N.FG) :
    ∃ (g : w234091 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = v930599 g j := by
  obtain ⟨d, hd⟩ := w049001.1 h
  obtain ⟨g, j, -, -, hj, rfl⟩ := w859952 hd
  exact ⟨g, d, j, hj, rfl⟩

end w357961.w560388.w546387
