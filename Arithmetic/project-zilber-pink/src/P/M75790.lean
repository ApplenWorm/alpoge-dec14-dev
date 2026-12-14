module

public import P.M18057

@[expose] public section

noncomputable section
namespace w357961.w560388.w912045
open w357961.w080701
variable {p m a b : ℕ}

def w392221 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem w572487 (h : a ≠ b) (l : ℕ) : w392221 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [w392221, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega
theorem w437026 (h : a ≠ b) : w796965 p m (w392221 a b) 1 = .span _ {v663444 a, v663444 b} := by
  rw [w796965, Finsupp.supported_eq_span_single, show {l | w392221 a b l = 1} = {a, b} from
    Set.ext fun l => by simp [w572487 h, or_iff_not_imp_left], Set.image_pair]

theorem w724709 (v : w617383 p m) : v657442 (-v) = v657442 v := by
  rw [v657442, ← Set.neg_singleton, Submodule.span_neg]
theorem w721190 (i : ℕ) (s : ZMod (p ^ (m + 1))) : (w353116 i a b s).FG := by
  exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem w779067 (v w : w617383 p m) : (Submodule.span _ {v, w} : w943200 p m).FG := by
  exact Submodule.fg_span (Set.toFinite _)
theorem w755197 (i : ℕ) (s : ZMod (p ^ (m + 1))) : w353116 i a b s ≤ .span _ {v663444 a, v663444 b} := by
  have ha : v663444 a ∈ (.span _ {v663444 a, v663444 b} : w943200 p m) := Submodule.subset_span (by simp)
  have hb : v663444 b ∈ (.span _ {v663444 a, v663444 b} : w943200 p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (nsmul_mem hb _))
theorem w077249 {g : w234091 p m} (h₀ : w080701.v099498 g 0 = v663444 a) (h₁ : w080701.v099498 g 1 = v663444 b)
    (s : ZMod (p ^ (m + 1))) :
    w788448 g s = w353116 0 a b s := by
  simp [w788448, w353116, h₀, h₁, Submodule.span_insert]

theorem w907712 [Fact p.Prime] : hyp 1 a ⊔ .span _ {v663444 a, v663444 b} = (⊤ : w943200 p m) := by
  refine top_unique ((w546812 (1 : w234091 p m) a).symm.sup_eq_top.ge.trans (sup_le_sup_left ?_ _))
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
theorem w025503 [Fact p.Prime] (h : a ≠ b) :
    hyp 1 a ⊓ .span _ {v663444 a, v663444 b} = (v657442 (v663444 b) : w943200 p m) := by
  rw [Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _
      ((Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 (Finsupp.single_eq_of_ne h))),
    show Submodule.span _ {v663444 a} ⊓ hyp 1 a = ⊥ from (w546812 (1 : w234091 p m) a).inf_eq_bot,
    sup_bot_eq]

private theorem w120311 (g : w234091 p m) (N N' : w943200 p m) : v481252 g (N ⊔ N') = v481252 g N ⊔ v481252 g N' :=
  Submodule.map_sup _ _ _

theorem w839345 (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    v481252 (w657456 b u) (w353116 i a b s) = w353116 i a b (s * u.1) := by
  rw [w353116, w353116, w120311, w650187, w650187, map_nsmul, map_nsmul, map_add, map_smul, w794346 u h,
    w028503, smul_smul, smul_comm (p ^ (i + 1)) u.1]
  exact congrArg (_ ⊔ ·) (Submodule.span_singleton_smul_eq u.isUnit _)

def w691818 (p m a b : ℕ) : w234091 p m := w519805 a (v663444 b) * w657456 b (-1)
theorem w346525 (h : a ≠ b) : (w691818 p m a b).1 (v663444 a) = v663444 a + v663444 b := by
  rw [w691818, w234091.v646410, w794346 _ h, w586894, Finsupp.erase_single_ne h]
theorem w051470 (h : a ≠ b) : (w691818 p m a b).1 (v663444 b) = -v663444 b := by
  rw [w691818, w234091.v646410, w028503, Units.val_neg, Units.val_one, neg_one_smul, map_neg,
    w371780 _ h.symm]
theorem w926530 (h : a ≠ b) : v481252 (w691818 p m a b) (w353116 0 a b 1) = w353116 0 a b 0 := by
  rw [w353116, w353116, w120311, w650187, w650187, map_nsmul, map_nsmul, map_add, map_smul, w346525 h, w051470 h,
  one_smul, add_neg_cancel_right, zero_smul, add_zero, smul_neg, w724709]
theorem w053532 (h : a ≠ b) : w161170 (w691818 p m a b) (w392221 a b) (w392221 a b) := by
  refine (w743046 ?_).mul (w296183 _ b _)
  rw [Finsupp.erase_single_ne h, show w392221 a b a = 1 by simp [w572487 h], w437026 h]
  exact Submodule.subset_span (by simp)

end w357961.w560388.w912045
