module

public import P.M92575
public import P.M00706
import P.M18057

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388.w364233
open w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : w943200 p m} {u v : w617383 p m}
  {s q : ZMod (p ^ (m + 1))}

theorem v646410 (g g' : w234091 p m) (v : w617383 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem w650187 (g : w234091 p m) (v : w617383 p m) : v481252 g (v657442 v) = v657442 (g.1 v) := w560388.w650187 g v

private theorem w745289 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : v481252 (w519805 a u) N = N :=
  w454582 fun v => ⟨fun w573381 => by simpa [w892202] using N.sub_mem w573381 (h _ w573381),
    fun w573381 => N.add_mem w573381 (h v w573381)⟩

theorem w547287 (u : w617383 p m) (h : N ≤ hyp 1 a) : v481252 (w519805 a u) N = N :=
  w745289 fun v w573381 => by simp [w705900.1 (h w573381)]

theorem w114046 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : v481252 (w519805 a u) N = N := w745289 h

theorem w743046 (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    w161170 (w519805 a (q • v663444 b : w617383 p m)) k k :=
  w560388.w743046 (w214036.2 fun l hl => by
    rcases eq_or_ne l b with rfl | hb
    · exact absurd h hl
    · simp [Finsupp.erase_apply, Finsupp.single_apply, hb.symm])

theorem w417160 {w : ℤ} (h : N ≤ w796965 p m k w) : w735106 k N := w560388.w417160 h

theorem w087803 (h : w735106 k N) (h' : w735106 k N') : w735106 k (N ⊔ N') :=
  le_antisymm (sup_le (h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
    (h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)))
    (iSup_le fun _ => inf_le_left)

theorem w635908 (h : N ≤ hyp 1 a) : w735106 (Finsupp.single a 1) N :=
  w417160 (w := 0) fun v w573381 => w214036.2 fun l hl => by
    have := w705900.1 (h w573381)
    by_cases e : a = l <;> simp_all [Finsupp.single_apply]

theorem w636103 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) :
    w735106 k (v657442 (q • v663444 a : w617383 p m)) :=
  w417160 ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ q (Finsupp.single_mem_supported _ _ (rfl : k a = k a))))

theorem w062002 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : w353116 i a b s =
    v657442 ((p : ZMod (p ^ (m + 1))) ^ i • (v663444 a + s • v663444 b)) ⊔
      v657442 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • v663444 b) := by
  simp only [w353116, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem w726401 (v : w617383 p m) : (v657442 v).FG := Submodule.fg_span_singleton v
theorem w721190 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (w353116 i a b s).FG := (w726401 _).sup (w726401 _)
theorem w113902 (h : v c = 0) : v657442 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 h)
theorem w333886 (ha : c ≠ a) (hb : c ≠ b) : w353116 i a b s ≤ hyp 1 c :=
  sup_le (w113902 (by simp [Finsupp.single_apply, ha.symm, hb.symm]))
    (w113902 (by simp [Finsupp.single_apply, hb.symm]))

theorem w229434 (k : ℕ →₀ ℤ) : w735106 k (w353116 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [w062002, zero_smul, add_zero]
  exact w087803 (w636103 _ _ _) (w636103 _ _ _)

theorem w312066 (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    v481252 (w519805 a (q • v663444 b)) (w353116 i a b s) = w353116 i a b (s + q) := by
  rw [w062002, w062002, w426864, w650187, w650187]
  congr 2 <;> simp [w892202, Finsupp.erase_single_ne h, Finsupp.single_apply, h, h.symm] <;>
    module

def v132842 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : w943200 p m := v657442 (q • v663444 c) ⊔ v657442 (q • v663444 d)

theorem w903656 : (v132842 q c d).FG := (w726401 _).sup (w726401 _)
theorem w154840 (k : ℕ →₀ ℤ) : w735106 k (v132842 q c d) :=
  w087803 (w636103 _ _ _) (w636103 _ _ _)
theorem w306894 (hc : a ≠ c) (hd : a ≠ d) : v132842 q c d ≤ hyp 1 a :=
  sup_le (w113902 (by simp [Finsupp.single_apply, hc.symm]))
    (w113902 (by simp [Finsupp.single_apply, hd.symm]))
theorem w712753 {w : w617383 p m} :
    w ∈ v657442 u ⊔ v657442 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.mem_span_pair, Submodule.span_insert]
theorem w945500 : v132842 q c d ≤ v132842 1 c d := by
  simp only [v132842, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem w227866 (h : c ≠ d) : v ∈ v132842 1 c d ↔ v c • v663444 c + v d • v663444 d = v := by
  rw [v132842, w712753]
  refine ⟨?_, fun e => ⟨_, _, by simpa using e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [Finsupp.single_apply, h, h.symm]

theorem w239743 (h : c ≠ d) : IsCompl (v132842 1 c d : w943200 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v w573381 hv' => ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv'
    rw [← (w227866 h).1 w573381, w705900.1 h1, w705900.1 h2]
    simp
  · refine Submodule.mem_sup.2 ⟨v c • v663444 c + v d • v663444 d, (w227866 h).2 ?_,
      v - (v c • v663444 c + v d • v663444 d), Submodule.mem_inf.2 ⟨w705900.2 ?_, w705900.2 ?_⟩,
      add_sub_cancel _ _⟩ <;> simp [Finsupp.single_apply, h, h.symm]

theorem w759556 (c d i : ℕ) : (v132842 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : w943200 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), v642264 (w080701.v099498 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]
  rfl

theorem w211114 (h : c ≠ d) : v481252 (w519805 c (v663444 d)) (v132842 q c d) = v132842 q c d :=
  w114046 fun v w573381 => by
    obtain ⟨x, y, rfl⟩ := w712753.1 w573381
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨x, ?_⟩)
    simp [Finsupp.erase_single_ne h, Finsupp.single_apply, h.symm]

structure v817492 (a b c d : ℕ) : Prop where
  w085426 : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  w910061 : b ≠ c
  w236842 : b ≠ d
  cd : c ≠ d

theorem v817492.symm (h : v817492 a b c d) : v817492 c d a b :=
  ⟨h.cd, h.ac.symm, h.w910061.symm, h.ad.symm, h.w236842.symm, h.w085426⟩
theorem w032052 (h : a ≠ b) : ∃ c d, v817492 a b c d :=
  ⟨a + b + 1, a + b + 2, by constructor <;> omega⟩

private theorem v817492.v164908 (h : v817492 a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  omega

def w308357 (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : w234091 p m := w519805 c (q • v663444 a) * w519805 d (q • v663444 b)

theorem w948645 (h : v817492 a b c d) (v : w617383 p m) :
    (w308357 q a b c d).1 v = v + (v c * q) • v663444 a + (v d * q) • v663444 b := by
  simp [w308357, v646410, w892202, Finsupp.erase_single_ne, Finsupp.single_apply, h.v164908]
  module

theorem w213132 (h : v817492 a b c d) :
    w519805 a (v663444 b) * w519805 c (v663444 d) * w308357 q a b c d =
      w308357 q a b c d * (w519805 a (v663444 b) * w519805 c (v663444 d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [v646410, w948645 h, w892202, Finsupp.erase_single_ne, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, smul_eq_mul, mul_one,
    mul_zero, add_zero, h.v164908, ne_eq, not_false_eq_true]
  module

theorem w971797 (h : v817492 a b c d) :
    v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s) =
    v657442 ((p : ZMod (p ^ (m + 1))) ^ i • (v663444 a + s • v663444 b) + (v663444 c + s • v663444 d)) ⊔
      v657442 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • v663444 b + (p : ZMod (p ^ (m + 1))) • v663444 d) := by
  rw [w062002, w426864, w650187, w650187, w948645 h, w948645 h]
  congr 2 <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.v164908, ne_eq,
    not_false_eq_true] <;> module

theorem w777497 (h : v817492 a b c d) :
    ((v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s)).map (w314679 c)).map (w314679 d) =
      w353116 i a b s := by
  rw [w971797 h, w062002]
  simp only [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [w314679, Finsupp.single_apply, h.v164908] <;> module

theorem w534655 (h : v ∈ N) : v657442 (u + v) ⊔ N = v657442 u ⊔ N :=
  le_antisymm
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) h)) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self (u + v)) h))
      le_sup_right)

theorem w958752 (h : v817492 a b c d) :
    v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s) ⊔ v132842 1 c d =
      w353116 i a b s ⊔ v132842 1 c d := by
  have h1 : v663444 c + s • v663444 d ∈ v132842 1 c d := w712753.2 ⟨1, s, by simp⟩
  have h2 : (p : ZMod (p ^ (m + 1))) • v663444 d ∈ v132842 1 c d :=
    w712753.2 ⟨0, p, by rw [zero_smul, zero_add]; exact congrArg _ (one_smul _ _)⟩
  rw [w971797 h, w062002, sup_assoc, w534655 h2, sup_left_comm, w534655 h1, sup_left_comm,
    ← sup_assoc]

theorem w401622 (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have : p ^ (m + 1 - i) * p ^ i ∣ q.val * p ^ i := by
    rw [pow_sub_mul_pow p hi]
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast [ZMod.natCast_zmod_val]; exact h)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : p.Prime).pos i) this
  exact ⟨t, by rw [← ZMod.natCast_zmod_val q, ht]; push_cast; rfl⟩

theorem w468606 (h : v817492 a b c d) (hi : i ≤ m) :
    v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s) ⊓ v132842 1 c d =
      v132842 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have hP : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (m + 1))
  have hQP : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * (p : ZMod (p ^ (m + 1))) ^ i = 0 := by
    rw [pow_sub_mul_pow _ (by omega), hP]
  have hQ : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = (p : ZMod (p ^ (m + 1))) ^ (m - i) * p := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (p : ZMod (p ^ (m + 1))) ^ (m - i) * (p : ZMod (p ^ (m + 1))) ^ (i + 1) = 0 := by
    rw [← pow_add, show m - i + (i + 1) = m + 1 by omega, hP]
  rw [w971797 h]
  refine le_antisymm ?_ (le_inf (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (w712753.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), by
      linear_combination (norm := module) hQP • (v663444 a + s • v663444 b) - h2 • (s • v663444 b) +
        hQ • (s • v663444 d)⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (w712753.2 ⟨0, p ^ (m - i), by
      linear_combination (norm := module) h2 • v663444 b - hQ • v663444 d⟩))) w945500)
  rintro w ⟨hw, hw'⟩
  obtain ⟨x, y, rfl⟩ := w712753.1 hw
  have ha := congrArg (· a) ((w227866 h.cd).1 hw')
  have hb := congrArg (· b) ((w227866 h.cd).1 hw')
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.v164908, ne_eq,
    not_false_eq_true] at ha hb
  obtain ⟨x', rfl⟩ := w401622 (by omega) ha.symm
  obtain ⟨z, hz⟩ := w401622 (i := i)
    (q := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x' * s + y * (p : ZMod (p ^ (m + 1))))
    (by omega) (by linear_combination -hb)
  exact w712753.2 ⟨x', z, by linear_combination (norm := module) -(hz • v663444 d) -
    hz • ((p : ZMod (p ^ (m + 1))) ^ i • v663444 b) - hQP • (z • v663444 b + x' • v663444 a)⟩

theorem w664862 (h : v817492 a b c d) : (w353116 i a b s ⊔ v132842 q c d) ⊓ v132842 1 c d = v132842 q c d := by
  rw [sup_comm, sup_inf_assoc_of_le _ w945500, disjoint_iff.1
    ((w239743 h.cd).disjoint.symm.mono_left
      (le_inf (w333886 h.ac.symm h.w910061.symm) (w333886 h.ad.symm h.w236842.symm))), sup_bot_eq]

end w357961.w560388.w364233
