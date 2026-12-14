module
public import P.M30832

@[expose] public section
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388.w389867
open w080701
variable {p m : ℕ} [Fact p.Prime]

theorem v534788 {e : ℕ} (h : m + 1 ≤ e) : (p : ZMod (p ^ (m + 1))) ^ e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem w541646 {c : ZMod (p ^ (m + 1))} : (p : ZMod (p ^ (m + 1))) ^ (m + 1) ∣ c ↔ c = 0 := by
  rw [v534788 le_rfl, zero_dvd_iff]

theorem w041996 {a : ℕ} (h : a ≤ m + 1) (v : ℕ) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (v : ZMod (p ^ (m + 1))) ↔ p ^ a ∣ v := by
  have := w511416 h (v : ZMod (p ^ (m + 1))) 0
  rw [sub_zero, w659106 h, w659106 h, map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at this
  exact this.symm

theorem w011503 {a : ℕ} (h : a ≤ m + 1) (b : ℕ) (c : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (p : ZMod (p ^ (m + 1))) ^ b * c ↔ (p : ZMod (p ^ (m + 1))) ^ (a - b) ∣ c := by
  obtain ⟨v, rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [← Nat.cast_pow p b, ← Nat.cast_mul, w041996 h, w041996 ((Nat.sub_le a b).trans h)]
  rcases le_total a b with le | le
  · rw [Nat.sub_eq_zero_of_le le, pow_zero]
    exact iff_of_true ((pow_dvd_pow p le).mul_right v) (one_dvd v)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos b)]

theorem w267035 {e : ℕ} (h : e ≤ m) : (p : ZMod (p ^ (m + 1))) ^ e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]
  omega

theorem one_ne_zero' : (1 : ZMod (p ^ (m + 1))) ≠ 0 := by
  simpa using w267035 (p := p) (Nat.zero_le m)

theorem w230817 {c : ZMod (p ^ (m + 1))} : w117678 p 0 c = 0 ↔ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have := w041996 (p := p) (a := 1) (Nat.le_add_left 1 m) c.val
  rw [pow_one, pow_one, ZMod.natCast_zmod_val] at this
  rw [w117678, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff, this]

theorem w382320 {i : ℕ} (hi : i ≤ m + 1) : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) = p ^ i := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_pos pos _).ne',
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) pos, Nat.sub_sub_self hi]

def box (g : w234091 p m) (e : ℕ → ℕ) : w943200 p m where
  carrier := {a | ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l}
  add_mem' ha hb l := by
    rw [map_add, Finsupp.add_apply]
    exact dvd_add (ha l) (hb l)
  zero_mem' l := by simp
  smul_mem' c a ha l := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (ha l).mul_left c

variable {g : w234091 p m} {e e' : ℕ → ℕ} {N : w943200 p m}

theorem v936090 {a : w617383 p m} : a ∈ box g e ↔ ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l := Iff.rfl

theorem w457169 {c : ZMod (p ^ (m + 1))} {l : ℕ} (h : (p : ZMod (p ^ (m + 1))) ^ e l ∣ c) :
    c • w080701.v099498 g l ∈ box g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  rcases eq_or_ne k l with rfl | ne
  · rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne ne]
    exact dvd_zero _

theorem w827695 (g : w234091 p m) (a : w617383 p m) : a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • w080701.v099498 g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem w205863 (h : ∀ l, e l ≤ m → (p : ZMod (p ^ (m + 1))) ^ e l • w080701.v099498 g l ∈ N) : box g e ≤ N := fun a ha => by
  rw [w827695 g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨c, hc⟩ := ha l
  rw [hc, mul_comm, mul_smul]
  rcases le_or_gt (e l) m with le | lt
  · exact N.smul_mem c (h l le)
  · rw [v534788 lt, zero_smul, smul_zero]
    exact N.zero_mem

theorem w957646 (h : ∀ l, e' l ≤ e l) : box g e ≤ box g e' := fun _ ha l => (pow_dvd_pow _ (h l)).trans (ha l)

theorem w426821 : box g e ⊔ box g e' = box g fun l => min (e l) (e' l) := by
  refine le_antisymm (sup_le (w957646 fun _ => min_le_left _ _) (w957646 fun _ => min_le_right _ _))
    (w205863 fun l _ => ?_)
  rcases le_total (e l) (e' l) with le | le
  · exact Submodule.mem_sup_left (w457169 (by rw [min_eq_left le]))
  · exact Submodule.mem_sup_right (w457169 (by rw [min_eq_right le]))

theorem w208476 : box g e ⊓ box g e' = box g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (w957646 fun _ => le_max_left _ _) (w957646 fun _ => le_max_right _ _))
  rcases le_total (e l) (e' l) with le | le
  · simpa only [max_eq_right le] using ha.2 l
  · simpa only [max_eq_left le] using ha.1 l

theorem w360789 (g : w234091 p m) : box g (fun _ => 0) = ⊤ := top_unique fun _ _ _ => by simp

theorem w514001 (g : w234091 p m) : box g (fun _ => m + 1) = ⊥ := bot_unique (w205863 fun _ h => by omega)

open Classical in
theorem w933732 (g : w234091 p m) (S : Set ℕ) :
    (.span _ (w080701.v099498 g '' S) : w943200 p m) = box g fun l => if l ∈ S then 0 else m + 1 := by
  refine le_antisymm (Submodule.span_le.2 ?_) (w205863 fun l hl => ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have : (1 : ZMod (p ^ (m + 1))) • w080701.v099498 g l ∈ box g fun l => if l ∈ S then 0 else m + 1 :=
      w457169 (by rw [ite_eq_left hl, pow_zero])
    rwa [one_smul] at this
  · have mem : l ∈ S := by
      by_contra not
      rw [ite_eq_right not] at hl
      omega
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, mem, rfl⟩)

theorem w975285 (g : w234091 p m) (S : Set ℕ) :
    IsCompl (.span _ (w080701.v099498 g '' S) : w943200 p m) (.span _ (w080701.v099498 g '' Sᶜ)) := by
  rw [w933732, w933732, isCompl_iff, disjoint_iff, codisjoint_iff, w208476, w426821, ← w514001 g,
    ← w360789 g]
  constructor <;> refine congrArg _ (funext fun l => ?_) <;> by_cases hl : l ∈ S <;> simp [hl]

theorem w342276 (g : w234091 p m) (d : ℕ) : w278090 g d = box g fun l => if l < d then m + 1 else 0 := by
  rw [w278090, w933732]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d <;> simp [hl]

theorem w941024 (g : w234091 p m) {d : ℕ} (j : Fin d → ℕ) :
    v930599 g j = box g fun l => if h : l < d then m + 1 - j ⟨l, h⟩ else m + 1 := by
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2 ?_) (w205863 fun l hl => ?_)
  · exact w457169 (by rw [dite_eq_left l.2])
  · have lt : l < d := by
      by_contra not
      rw [dite_eq_right not] at hl
      omega
    rw [dite_eq_left lt]
    exact Submodule.mem_iSup_of_mem (⟨l, lt⟩ : Fin d) (Submodule.mem_span_singleton_self _)

theorem w719597 (g : w234091 p m) (d : ℕ) :
    (v930599 g fun _ : Fin d => m + 1) = .span _ (w080701.v099498 g '' Set.Iio d) := by
  rw [w941024, w933732]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d <;> simp [hl]

theorem w484661 (s : ZMod (p ^ (m + 1))) :
    ∃ t : w234091 p m, w080701.v099498 t 0 = v663444 0 + s • v663444 1 ∧ ∀ l, l ≠ 0 → w080701.v099498 t l = v663444 l := by
  let u : ZMod (p ^ (m + 1)) → w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m := fun c =>
    LinearMap.id + (Finsupp.lapply 0).smulRight (c • v663444 1)
  have w837940 : ∀ c a, u c a = a + a 0 • c • v663444 1 := fun _ _ => rfl
  have inv : ∀ c, (u c).comp (u (-c)) = LinearMap.id := fun c => LinearMap.ext fun a => by
    rw [LinearMap.comp_apply, w837940, w837940]
    simp
  have inv' : (u (-s)).comp (u s) = LinearMap.id := by simpa using inv (-s)
  have off : ∀ l, l ≠ 0 → u s (v663444 l) = v663444 l := fun l hl => by
    rw [w837940, Finsupp.single_eq_of_ne hl.symm, zero_smul, add_zero]
  refine ⟨⟨LinearEquiv.ofLinearMap (u s) (u (-s)) (inv s) inv', ?_⟩, ?_, off⟩
  · exact (Filter.eventually_ne_atTop 0).mono off
  · change u s (v663444 0) = _
    rw [w837940, Finsupp.single_eq_same, one_smul]

end w357961.w560388.w389867
