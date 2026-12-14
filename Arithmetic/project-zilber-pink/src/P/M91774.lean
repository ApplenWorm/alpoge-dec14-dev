module
public import P.M30832

@[expose] public section
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388.w389867
open w080701
variable {p m : ℕ} [Fact p.Prime]

private theorem v387606 : p.Prime := Fact.out

theorem v534788 {e : ℕ} (h : m + 1 ≤ e) : (p : ZMod (p ^ (m + 1))) ^ e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem w541646 {c : ZMod (p ^ (m + 1))} :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1) ∣ c ↔ c = 0 := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun hc => hc ▸ dvd_zero _⟩
  rw [hk, v534788 le_rfl, zero_mul]

theorem w041996 {a : ℕ} (h : a ≤ m + 1) (v : ℕ) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (v : ZMod (p ^ (m + 1))) ↔ p ^ a ∣ v := by
  refine ⟨fun ⟨k, hk⟩ => ?_,
    fun w573381 => by simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) w573381⟩
  have e : ((v : ℕ) : ZMod (p ^ (m + 1))) = ((p ^ a * k.val : ℕ) : ZMod (p ^ (m + 1))) := by
    rw [hk, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_natCast_iff] at e
  exact Nat.modEq_zero_iff_dvd.1
    ((e.of_dvd (pow_dvd_pow p h)).trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)))

theorem w011503 {a : ℕ} (h : a ≤ m + 1) (b : ℕ) (c : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (p : ZMod (p ^ (m + 1))) ^ b * c ↔
      (p : ZMod (p ^ (m + 1))) ^ (a - b) ∣ c := by
  rcases le_or_gt a b with hab | hab
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => (pow_dvd_pow _ hab).mul_right c⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_pow p b, ← Nat.cast_mul, w041996 h,
    w041996 (by omega), show b + k + 1 - b = k + 1 by omega,
    add_assoc, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos v387606.pos b)]

theorem w267035 {e : ℕ} (h : e ≤ m) : (p : ZMod (p ^ (m + 1))) ^ e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right v387606.one_lt]
  omega

theorem one_ne_zero' : (1 : ZMod (p ^ (m + 1))) ≠ 0 := by
  simpa using w267035 (p := p) (Nat.zero_le m)

theorem w230817 {c : ZMod (p ^ (m + 1))} :
    w117678 p 0 c = 0 ↔ (p : ZMod (p ^ (m + 1))) ∣ c := by
  rw [w117678, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  simpa using (w041996 (p := p) (m := m) (a := 1) (by omega) c.val).symm

theorem w382320 {i : ℕ} (hi : i ≤ m + 1) :
    addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) = p ^ i := by
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ v387606.ne_zero),
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) v387606.pos,
    Nat.sub_sub_self hi]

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

theorem v936090 {a : w617383 p m} :
    a ∈ box g e ↔ ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l :=
  Iff.rfl

theorem w457169 {c : ZMod (p ^ (m + 1))} {l : ℕ} (h : (p : ZMod (p ^ (m + 1))) ^ e l ∣ c) :
    c • w080701.v099498 g l ∈ box g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hk : k = l
  · subst hk
    simpa using h
  · simp [Ne.symm hk]

theorem w827695 (g : w234091 p m) (a : w617383 p m) :
    a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • w080701.v099498 g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [← Finsupp.smul_single_one, map_smul]

theorem w205863 (h : ∀ l, e l ≤ m → (p : ZMod (p ^ (m + 1))) ^ e l • w080701.v099498 g l ∈ N) :
    box g e ≤ N := fun a ha => by
  rw [w827695 g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨k, hk⟩ := v936090.1 ha l
  rw [hk]
  by_cases hl : e l ≤ m
  · rw [mul_comm, mul_smul]
    exact N.smul_mem k (h l hl)
  · rw [v534788 (by omega), zero_mul, zero_smul]
    exact N.zero_mem

theorem w957646 (h : ∀ l, e' l ≤ e l) : box g e ≤ box g e' := fun _ ha =>
  v936090.2 fun l => (pow_dvd_pow _ (h l)).trans (v936090.1 ha l)

theorem w426821 : box g e ⊔ box g e' = box g fun l => min (e l) (e' l) := by
  refine le_antisymm
    (sup_le (w957646 fun l => min_le_left _ _) (w957646 fun l => min_le_right _ _))
    (w205863 fun l _ => ?_)
  rcases le_total (e l) (e' l) with hl | hl
  · rw [min_eq_left hl]
    exact Submodule.mem_sup_left (w457169 dvd_rfl)
  · rw [min_eq_right hl]
    exact Submodule.mem_sup_right (w457169 dvd_rfl)

theorem w208476 : box g e ⊓ box g e' = box g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (w957646 fun l => le_max_left _ _) (w957646 fun l => le_max_right _ _))
  dsimp only
  rcases le_total (e l) (e' l) with hl | hl
  · rw [max_eq_right hl]
    exact v936090.1 (Submodule.mem_inf.1 ha).2 l
  · rw [max_eq_left hl]
    exact v936090.1 (Submodule.mem_inf.1 ha).1 l

theorem w360789 (g : w234091 p m) : box g (fun _ => 0) = ⊤ :=
  eq_top_iff.2 fun _ _ => v936090.2 fun _ => by simp

theorem w514001 (g : w234091 p m) : box g (fun _ => m + 1) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => (Submodule.mem_bot _).2 ?_
  have h0 : g.1.symm a = 0 := Finsupp.ext fun l => w541646.1 (v936090.1 ha l)
  simpa using congrArg g.1 h0

open Classical in
theorem w933732 (g : w234091 p m) (S : Set ℕ) :
    (.span _ (w080701.v099498 g '' S) : w943200 p m) = box g fun l => if l ∈ S then 0 else m + 1 := by
  refine le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 fun l hl => ?_))
    (w205863 fun l hl => ?_)
  · have := w457169 (g := g) (e := fun l => if l ∈ S then 0 else m + 1) (c := 1) (l := l)
      (by simp [hl])
    rwa [one_smul] at this
  · by_cases hS : l ∈ S
    · simp only [hS, ite_true, pow_zero, one_smul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ hS)
    · simp [hS] at hl

theorem w975285 (g : w234091 p m) (S : Set ℕ) :
    IsCompl (.span _ (w080701.v099498 g '' S) : w943200 p m) (.span _ (w080701.v099498 g '' Sᶜ)) := by
  rw [w933732, w933732, isCompl_iff, disjoint_iff, codisjoint_iff, w208476, w426821,
    ← w514001 g, ← w360789 g]
  constructor <;> congr 1 <;> funext l <;> by_cases h : l ∈ S <;> simp [h]

theorem w342276 (g : w234091 p m) (d : ℕ) : w278090 g d = box g fun l => if l < d then m + 1 else 0 := by
  rw [w278090, w933732]
  congr 1
  funext l
  simp only [Set.mem_Ici]
  split_ifs <;> omega

theorem w941024 (g : w234091 p m) {d : ℕ} (j : Fin d → ℕ) :
    v930599 g j = box g fun l => if h : l < d then m + 1 - j ⟨l, h⟩ else m + 1 := by
  rw [v930599]
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2
    (w457169 (by simp [l.2]))) (w205863 fun l hl => ?_)
  by_cases h : l < d
  · simp only [h, dite_true]
    exact Submodule.mem_iSup_of_mem ⟨l, h⟩ (Submodule.mem_span_singleton_self _)
  · simp [h] at hl

theorem w719597 (g : w234091 p m) (d : ℕ) :
    (v930599 g fun _ : Fin d => m + 1) = .span _ (w080701.v099498 g '' Set.Iio d) := by
  rw [w941024, w933732]
  congr 1
  funext l
  by_cases h : l < d <;> simp [h]

theorem w484661 (s : ZMod (p ^ (m + 1))) :
    ∃ t : w234091 p m, w080701.v099498 t 0 = v663444 0 + s • v663444 1 ∧ ∀ l, l ≠ 0 → w080701.v099498 t l = v663444 l := by
  let u : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m := (Finsupp.lapply 0).smulRight (s • v663444 1)
  let f := LinearMap.id + u
  let f' := LinearMap.id - u
  have h1 : f ∘ₗ f' = LinearMap.id := LinearMap.ext fun x => by simp [f, f', u]
  have h2 : f' ∘ₗ f = LinearMap.id := LinearMap.ext fun x => by simp [f, f', u]
  let E : w617383 p m ≃ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
    { f with invFun := f', left_inv := LinearMap.congr_fun h2, right_inv := LinearMap.congr_fun h1 }
  have hE : ∀ l, E (v663444 l) = v663444 l + if l = 0 then s • v663444 1 else 0 := fun l => by
    by_cases h : l = 0 <;> simp [E, f, u, h]
  refine ⟨⟨E, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩, by simpa using hE 0,
    fun l hl => by simpa [hl] using hE l⟩
  simpa [show n ≠ 0 by omega] using hE n

end w357961.w560388.w389867
