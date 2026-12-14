module

public import P.M18057

@[expose] public section

noncomputable section
namespace w357961.w560388.w912045
open w357961.w080701
variable {p m a b : ℕ}

def w392221 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem w572487 (h : a ≠ b) (l : ℕ) : w392221 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [w392221, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem w437026 (h : a ≠ b) : w796965 p m (w392221 a b) 1 = .span _ {v663444 a, v663444 b} := by
  have : {l | w392221 a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, w572487 h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [w796965, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem w724709 (v : w617383 p m) : v657442 (-v) = v657442 v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem w485604 {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : w617383 p m) : v657442 (n • u • v) = v657442 (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem w721190 (i : ℕ) (s : ZMod (p ^ (m + 1))) : (w353116 i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem w779067 (v w : w617383 p m) : (Submodule.span _ {v, w} : w943200 p m).FG := Submodule.fg_span (Set.toFinite _)
theorem w755197 (i : ℕ) (s : ZMod (p ^ (m + 1))) : w353116 i a b s ≤ .span _ {v663444 a, v663444 b} := by
  have ha : v663444 a ∈ (.span _ {v663444 a, v663444 b} : w943200 p m) := Submodule.subset_span (by simp)
  have hb : v663444 b ∈ (.span _ {v663444 a, v663444 b} : w943200 p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem w077249 {g : w234091 p m} (h₀ : w080701.v099498 g 0 = v663444 a) (h₁ : w080701.v099498 g 1 = v663444 b) (s : ZMod (p ^ (m + 1))) :
    w788448 g s = w353116 0 a b s := by
  rw [w788448, w353116, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem w907712 [Fact p.Prime] : hyp 1 a ⊔ .span _ {v663444 a, v663444 b} = (⊤ : w943200 p m) :=
  top_le_iff.1 ((w546812 (1 : w234091 p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [w981806])) _))
theorem w025503 [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {v663444 a, v663444 b} = (v657442 (v663444 b) : w943200 p m) := by
  have le : (v657442 (v663444 b) : w943200 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (w705900.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← w981806 a, (w546812 (1 : w234091 p m) a).inf_eq_bot, sup_bot_eq]

theorem w839345 (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    v481252 (w657456 b u) (w353116 i a b s) = w353116 i a b (s * u.1) := by
  rw [w353116, w353116, v481252, Submodule.map_sup, ← v481252, ← v481252, w650187, w650187, map_nsmul, map_nsmul, map_add, map_smul, w028503,
    w794346 u h, w485604 u.isUnit, smul_smul]

def w691818 (p m a b : ℕ) : w234091 p m := w519805 a (v663444 b) * w657456 b (-1)
theorem w346525 (h : a ≠ b) : (w691818 p m a b).1 (v663444 a) = v663444 a + v663444 b := by
  rw [w691818, w234091.v646410, w794346 _ h, w586894, Finsupp.erase_single_ne h]
theorem w051470 (h : a ≠ b) : (w691818 p m a b).1 (v663444 b) = -v663444 b := by
  rw [w691818, w234091.v646410, w028503, map_smul, w371780 _ h.symm, Units.val_neg, Units.val_one, neg_one_smul]
theorem w926530 (h : a ≠ b) : v481252 (w691818 p m a b) (w353116 0 a b 1) = w353116 0 a b 0 := by
  rw [w353116, w353116, v481252, Submodule.map_sup, ← v481252, ← v481252, w650187, w650187, map_nsmul, map_nsmul, map_add, map_smul, w346525 h,
    w051470 h, smul_neg (p ^ (0 + 1)), w724709, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem w053532 (h : a ≠ b) : w161170 (w691818 p m a b) (w392221 a b) (w392221 a b) := by
  refine (w743046 ?_).mul (w296183 _ b _)
  rw [Finsupp.erase_single_ne h, w572487 h a, ite_eq_left (by simp), w437026 h]
  exact Submodule.subset_span (by simp)

end w357961.w560388.w912045
