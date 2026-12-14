module

public import P.M92575
public import P.M00706

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388.w364233
open w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : w943200 p m} {u v : w617383 p m}
  {s q : ZMod (p ^ (m + 1))}

theorem v646410 (g g' : w234091 p m) (v : w617383 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem w650187 (g : w234091 p m) (v : w617383 p m) : v481252 g (v657442 v) = v657442 (g.1 v) := by
  rw [v657442, w002690, Set.image_singleton]

theorem w306453 (u : w617383 p m) (h : v a = 0) : (w519805 a u).1 v = v := by rw [w892202, h, zero_smul, add_zero]

theorem w547287 (u : w617383 p m) (h : N ≤ hyp 1 a) : v481252 (w519805 a u) N = N := by
  ext v
  refine ⟨?_, fun w573381 => ⟨v, w573381, w306453 u (w705900.1 (h w573381))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (w306453 u (w705900.1 (h hw))).symm ▸ hw

theorem w089774 (a : ℕ) (u : w617383 p m) : w519805 a (-u) = (w519805 a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← w030014, neg_add_cancel, w222168])

theorem w114046 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : v481252 (w519805 a u) N = N := by
  refine le_antisymm ?_ fun v w573381 => ⟨(w519805 a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [w892202, Finsupp.erase_neg, smul_neg]
    exact N.add_mem w573381 (N.neg_mem (h v w573381))
  · change (w519805 a u * w519805 a (-u)).1 v = v
    rw [w089774, mul_inv_cancel]; rfl

theorem w214036 {w : ℤ} : v ∈ w796965 p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem w743046 (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    w161170 (w519805 a (q • v663444 b : w617383 p m)) k k := fun w => by
  refine w114046 fun v w573381 => w214036.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [w214036.1 w573381 a ha]

theorem w417160 {w : ℤ} (h : N ≤ w796965 p m k w) : w735106 k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem w087803 (h : w735106 k N) (h' : w735106 k N') : w735106 k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem w635908 (h : N ≤ hyp 1 a) : w735106 (Finsupp.single a 1) N := by
  refine w417160 (w := 0) fun v w573381 => w214036.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact w705900.1 (h w573381)

theorem w636103 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : w735106 k (v657442 (q • v663444 a : w617383 p m)) := by
  refine w417160 (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (w214036.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem w062002 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : w353116 i a b s =
    v657442 ((p : ZMod (p ^ (m + 1))) ^ i • (v663444 a + s • v663444 b)) ⊔ v657442 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • v663444 b) := by
  simp only [w353116, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem w726401 (v : w617383 p m) : (v657442 v).FG := Submodule.fg_span_singleton v
theorem w721190 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (w353116 i a b s).FG := (w726401 _).sup (w726401 _)
theorem w113902 (h : v c = 0) : v657442 v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 h)
theorem w333886 (ha : c ≠ a) (hb : c ≠ b) : w353116 i a b s ≤ hyp 1 c :=
  sup_le (w113902 (by simp [ha, hb])) (w113902 (by simp [hb]))

theorem w229434 (k : ℕ →₀ ℤ) : w735106 k (w353116 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [w062002, zero_smul, add_zero]
  exact w087803 (w636103 _ _ _) (w636103 _ _ _)

theorem w312066 (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    v481252 (w519805 a (q • v663444 b)) (w353116 i a b s) = w353116 i a b (s + q) := by
  have e : (v663444 a + s • v663444 b : w617383 p m) a = 1 := by simp [h]
  rw [w062002, w062002, w426864, w650187, w650187, map_smul, map_smul, w306453 (v := v663444 b) _ (by simp [h]), w892202, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def v132842 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : w943200 p m := v657442 (q • v663444 c) ⊔ v657442 (q • v663444 d)

theorem w903656 : (v132842 q c d).FG := (w726401 _).sup (w726401 _)
theorem w154840 (k : ℕ →₀ ℤ) : w735106 k (v132842 q c d) := w087803 (w636103 _ _ _) (w636103 _ _ _)
theorem w306894 (hc : a ≠ c) (hd : a ≠ d) : v132842 q c d ≤ hyp 1 a :=
  sup_le (w113902 (by simp [hc])) (w113902 (by simp [hd]))
theorem w712753 {w : w617383 p m} : w ∈ v657442 u ⊔ v657442 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem w945500 : v132842 q c d ≤ v132842 1 c d := by
  simp only [v132842, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem w227866 (h : c ≠ d) : v ∈ v132842 1 c d ↔ v c • v663444 c + v d • v663444 d = v := by
  simp only [v132842, one_smul, w712753]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem w239743 (h : c ≠ d) : IsCompl (v132842 1 c d : w943200 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v w573381 hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (w227866 h).1 w573381, w705900.1 hv'.1, w705900.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • v663444 c + v d • v663444 d, ?_, v - (v c • v663444 c + v d • v663444 d), ⟨?_, ?_⟩, by abel⟩
    · exact (w227866 h).2 (by simp [h, h.symm])
    · exact w705900.2 (by simp [h])
    · exact w705900.2 (by simp [h.symm])

theorem w759556 (c d i : ℕ) : (v132842 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : w943200 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), v642264 (w080701.v099498 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem w211114 (h : c ≠ d) : v481252 (w519805 c (v663444 d)) (v132842 q c d) = v132842 q c d := by
  refine w114046 fun v w573381 => ?_
  obtain ⟨x, y, rfl⟩ := w712753.1 w573381
  exact w712753.2 ⟨0, x, by simp [h]⟩

structure v817492 (a b c d : ℕ) : Prop where
  w085426 : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  w910061 : b ≠ c
  w236842 : b ≠ d
  cd : c ≠ d

theorem v817492.symm (h : v817492 a b c d) : v817492 c d a b := ⟨h.cd, h.ac.symm, h.w910061.symm, h.ad.symm, h.w236842.symm, h.w085426⟩
theorem w032052 (h : a ≠ b) : ∃ c d, v817492 a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def w308357 (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : w234091 p m := w519805 c (q • v663444 a) * w519805 d (q • v663444 b)

theorem w948645 (h : v817492 a b c d) (v : w617383 p m) :
    (w308357 q a b c d).1 v = v + (v c * q) • v663444 a + (v d * q) • v663444 b := by
  obtain ⟨w085426, ac, ad, w910061, w236842, cd⟩ := h
  rw [w308357, v646410, w892202, w892202, Finsupp.erase_of_notMem_support (by simp [w236842.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • v663444 b : w617383 p m) c = v c := by simp [w910061.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem w213132 (h : v817492 a b c d) :
    w519805 a (v663444 b) * w519805 c (v663444 d) * w308357 q a b c d = w308357 q a b c d * (w519805 a (v663444 b) * w519805 c (v663444 d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [v646410, w948645 h, w892202]
  obtain ⟨w085426, ac, ad, w910061, w236842, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := v663444 b) (by simp [w085426]),
    Finsupp.erase_of_notMem_support (f := v663444 d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, w910061, w236842, w085426.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem w971797 (h : v817492 a b c d) : v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s) =
    v657442 ((p : ZMod (p ^ (m + 1))) ^ i • (v663444 a + s • v663444 b) + (v663444 c + s • v663444 d)) ⊔
      v657442 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • v663444 b + (p : ZMod (p ^ (m + 1))) • v663444 d) := by
  rw [w062002, w426864, w650187, w650187, w948645 h, w948645 h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem w777497 (h : v817492 a b c d) :
    ((v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s)).map (w314679 c)).map (w314679 d) = w353116 i a b s := by
  rw [w971797 h, w062002]
  simp only [Submodule.map_sup, v657442, Submodule.map_span, Set.image_singleton]
  obtain ⟨w085426, ac, ad, w910061, w236842, cd⟩ := h
  congr 3 <;> simp [w314679, ac.symm, ad.symm, w910061.symm, w236842.symm, cd, cd.symm]
  abel

theorem w534655 (h : v ∈ N) : v657442 (u + v) ⊔ N = v657442 u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem w958752 (h : v817492 a b c d) :
    v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s) ⊔ v132842 1 c d = w353116 i a b s ⊔ v132842 1 c d := by
  rw [w971797 h, w062002, sup_sup_distrib_right, sup_sup_distrib_right (c := v132842 1 c d), w534655, w534655]
  · exact w712753.2 ⟨0, p, by simp⟩
  · exact w712753.2 ⟨1, s, by simp⟩

theorem w401622 (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem w585789 (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem w468606 (h : v817492 a b c d) (hi : i ≤ m) :
    v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s) ⊓ v132842 1 c d =
      v132842 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := w585789 (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [w971797 h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) w945500)
  · rintro v ⟨w573381, hC⟩
    obtain ⟨x, y, rfl⟩ := w712753.1 w573381
    have ha := w705900.1 (w306894 h.ac h.ad hC)
    have hb := w705900.1 (w306894 h.w910061 h.w236842 hC)
    obtain ⟨w085426, ac, ad, w910061, w236842, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, w085426, w085426.symm, ac.symm,
      ad.symm, w910061.symm, w236842.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := w401622 (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := w401622 (hi.trans m.le_succ) hb'
    refine w712753.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • v663444 c - hy • v663444 d - ha' • v663444 a - hb' • v663444 b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (w712753.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • v663444 a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (w712753.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • v663444 b

theorem w664862 (h : v817492 a b c d) : (w353116 i a b s ⊔ v132842 q c d) ⊓ v132842 1 c d = v132842 q c d := by
  have e : w353116 i a b s ⊓ v132842 1 c d = ⊥ := ((w239743 h.cd).disjoint.symm.mono_left
    (le_inf (w333886 h.ac.symm h.w910061.symm) (w333886 h.ad.symm h.w236842.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ w945500, e, sup_bot_eq]

end w357961.w560388.w364233
