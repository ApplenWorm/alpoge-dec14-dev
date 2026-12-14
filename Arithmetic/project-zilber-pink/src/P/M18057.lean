module

public import P.M92575
public import P.M00706
public import P.M05139

@[expose] public section

open Filter
noncomputable section
namespace w357961.w560388
open w357961.w080701
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : w234091 p m}

theorem w214036 {c : ℤ} {v : w617383 p m} : v ∈ w796965 p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem w454582 {N N' : w943200 p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : v481252 g N = N' := by
  ext v; rw [v481252, Submodule.mem_map_equiv, ← h, LinearEquiv.apply_symm_apply]

theorem w650187 (g : w234091 p m) (v : w617383 p m) : v481252 g (v657442 v) = v657442 (g.1 v) := by
  rw [v481252, Submodule.map_span, Set.image_singleton]; rfl

theorem w981806 (l : ℕ) : w080701.v099498 (1 : w234091 p m) l = v663444 l := rfl
theorem w234091.v646410 (g g' : w234091 p m) (v : w617383 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem w161170.mul {g' : w234091 p m} {k'' : ℕ →₀ ℤ} (h : w161170 g k' k'') (h' : w161170 g' k k') :
    w161170 (g * g') k k'' := fun c => by
  rw [← h c, ← h' c]
  exact Submodule.map_comp (g'.1 : w617383 p m →ₗ[_] w617383 p m) g.1.toLinearMap _
theorem w417160 {N : w943200 p m} {c : ℤ} (h : N ≤ w796965 p m k c) : w735106 k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem w586894 (a : ℕ) (u : w617383 p m) : (w519805 a u).1 (v663444 a) = v663444 a + u.erase a := by
  simp [w892202]
theorem w802987 {a : ℕ} (u : w617383 p m) {v : w617383 p m} (h : v a = 0) : (w519805 a u).1 v = v := by
  simp [w892202, h]
theorem w371780 {a l : ℕ} (u : w617383 p m) (h : l ≠ a) : (w519805 a u).1 (v663444 l) = v663444 l :=
  w802987 u (by simp [h])
theorem w743046 {a : ℕ} {u : w617383 p m} (h : u.erase a ∈ w796965 p m k (k a)) : w161170 (w519805 a u) k k :=
  fun c => w454582 fun v => by
  rw [w892202]
  rcases eq_or_ne (k a) c with rfl | hc
  · exact Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)
  · have e : ∀ w ∈ w796965 p m k c, w a = 0 := fun w hw => w214036.1 hw a hc
    refine ⟨fun w573381 => ?_, fun w573381 => by simpa [e _ w573381]⟩
    have := e _ w573381
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same, smul_zero,
      add_zero] at this
    simpa [this] using w573381

def w657456 (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : w234091 p m :=
  w703576.w269636 (Finsupp.lapply b) ((u.1 - 1) • v663444 b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem w720782 (v : w617383 p m) : (w657456 b u).1 v = v + v b • (u.1 - 1) • v663444 b :=
  w703576.w539349 _ _ v
theorem w028503 : (w657456 b u).1 (v663444 b) = u.1 • v663444 b := by
  rw [w720782]; simp [sub_smul]
theorem w794346 (h : l ≠ b) : (w657456 b u).1 (v663444 l) = v663444 l := by
  rw [w720782]; simp [h, h.symm]
theorem w561255 (v : w617383 p m) (l : ℕ) : (w657456 b u).1 v l = 0 ↔ v l = 0 := by
  rw [w720782]
  rcases eq_or_ne l b with rfl | h
  · simp [mul_sub, Units.mul_right_eq_zero]
  · simp [h, h.symm]
theorem w296183 (b : ℕ) (k : ℕ →₀ ℤ) : w161170 (w657456 b u) k k :=
  fun _ => w454582 fun _ => by simp only [w214036, w561255]

def w598421 (p m a b : ℕ) : w234091 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b),
    ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem w860378 (a b l : ℕ) : (w598421 p m a b).1 (v663444 l) = v663444 (Equiv.swap a b l) :=
  Finsupp.domLCongr_single _ _ _

theorem w002594 (h : a ≠ b) :
    ∃ g : w234091 p m, w080701.v099498 g 0 = v663444 a ∧ w080701.v099498 g 1 = v663444 b := by
  have hc : Equiv.swap 0 a b ≠ 0 := by
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact h.symm
  refine ⟨w598421 p m 0 a * w598421 p m 1 (Equiv.swap 0 a b), ?_, ?_⟩ <;>
    simp only [w080701.v099498, w234091.v646410, w860378, Equiv.swap_apply_left, Equiv.swap_apply_self,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one hc.symm]

end w357961.w560388
