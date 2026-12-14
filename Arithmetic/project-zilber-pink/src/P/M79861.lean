module

public import P.M33397
import P.M60539
import P.M13501

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w560388.w779380.w769042
open w322504 v747052

section w696799
variable {K : Type} [Field K] {M : w322504.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def w401587 : w743428 b a →ₐ[K] (M.w023390 b a h).tov747052.w775052 := (w462466 h).choose

open Classical in
def v089970 (f : M.tov747052.w775052) : (M.w023390 b a h).tov747052.w775052 :=
  if hf : f ∈ w743428 b a then w401587 h ⟨f, hf⟩ else 0

variable {h} {f g : M.tov747052.w775052}

theorem w411693 (hf : f ∈ w743428 b a) : v089970 h f = w401587 h ⟨f, hf⟩ := dif_pos hf

theorem v834731 : v089970 h 1 = 1 := (w411693 (one_mem _)).trans (map_one _)

theorem w237600 : v089970 h 0 = 0 := (w411693 (zero_mem _)).trans (map_zero _)

theorem w963817 (hf : f ∈ w743428 b a) (hg : g ∈ w743428 b a) :
    v089970 h (f * g) = v089970 h f * v089970 h g := by
  rw [w411693 hf, w411693 hg, w411693 (mul_mem hf hg), ← map_mul]; rfl

theorem w228837 (hf : f ∈ w743428 b a) (hg : g ∈ w743428 b a) :
    v089970 h (f + g) = v089970 h f + v089970 h g := by
  rw [w411693 hf, w411693 hg, w411693 (add_mem hf hg), ← map_add]; rfl

theorem w744018 (r : K) (hf : f ∈ w743428 b a) : v089970 h (r • f) = r • v089970 h f := by
  rw [w411693 hf, w411693 (Subalgebra.smul_mem _ hf r), ← map_smul]; rfl

theorem w234962 {ι : Type} (s : Finset ι) {F : ι → M.tov747052.w775052}
    (hF : ∀ i ∈ s, F i ∈ w743428 b a) :
    v089970 h (∑ i ∈ s, F i) = ∑ i ∈ s, v089970 h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w237600]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert hi, Finset.sum_insert hi, w228837 hF.1 (Subalgebra.sum_mem _ hF.2),
      ih hF.2]

theorem w949909 (hf : f ∈ w743428 b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (w991543 h Unit S).v945542 (v089970 h f) = w991543 h Unit (S.v945542 f) := by
  rw [w411693 hf]; exact (w462466 h).choose_spec.1 _ S hS

def w190600 (u : M.tov747052.w775052ˣ) (hu : u.1 ∈ w743428 b a) (hu' : u⁻¹.1 ∈ w743428 b a) :
    (M.w023390 b a h).tov747052.w775052ˣ :=
  Units.mk (v089970 h u.1) (v089970 h u⁻¹.1) (by rw [← w963817 hu hu', Units.mul_inv, v834731])
    (by rw [← w963817 hu' hu, Units.inv_mul, v834731])

variable (h)
theorem w448424 {S T : M.Sub Unit} :
    w991543 h Unit S ≤ w991543 h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  simp only [w122591, v747052.Sub.w972527]

theorem w746122 : w991543 h Unit a = ⊤ := by
  obtain ⟨S, hS⟩ := w738957 (ι := Unit) h ⊤
  rw [eq_top_iff, ← hS, w448424, inf_idem]
  exact le_sup_of_le_left inf_le_right

theorem w354963 (S : M.Sub Unit) : w991543 h Unit (S ⊓ a ⊔ b) = w991543 h Unit S :=
  le_antisymm ((w448424 h).2 inf_le_left)
    ((w448424 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem w785871 (S : M.Sub Unit) : w553964 (w991543 h Unit S) = w553964 (S ⊓ a) - w553964 (S ⊓ b) := by
  simp only [w188840, v747052.Sub.w972527]
end w696799

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem v616541 {A : Type} [Ring A] [Algebra (w646443 p) A]
    (T : w846893.v174850 (w088082 j) →₀ A) (V : Submodule (w646443 p) A)
    (h : ∀ ξ : w846893.w300491 p B (w646443 p), w165243 T ξ ∈ V) (I : w846893.v174850 (w088082 j)) :
    T I ∈ V :=
  w582013.v616541 (p := p) (N := V) (x := T) LinearMap.id h I

omit [Fintype B] [DecidableEq B] in
theorem w700694 {A ι : Type} [Ring A] [Algebra (w646443 p) A] (s : Finset ι)
    (T : ι → w846893.v174850 (w088082 j) →₀ A) (ξ : w846893.w300491 p B (w646443 p)) :
    w165243 (∑ i ∈ s, T i) ξ = ∑ i ∈ s, w165243 (T i) ξ :=
  map_sum (w582013.w161593 ξ) T s

omit [Fintype B] [DecidableEq B] in
theorem w019446 {M : w322504.{0} (w646443 p)} {b a : M.Sub Unit} (h : b ≤ a)
    (T : w846893.v174850 (w088082 j) →₀ M.tov747052.w775052)
    (hT : ∀ I, T I ∈ w743428 b a) (ξ : w846893.w300491 p B (w646443 p)) :
    w165243 (T.mapRange (v089970 h) w237600) ξ = v089970 h (w165243 T ξ) := by
  simp only [w165243, w846893.val]
  rw [Finsupp.sum_mapRange_index fun _ => smul_zero _, Finsupp.sum, Finsupp.sum,
    w234962 _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (w744018 _ (hT I)).symm

theorem w208539 {A : Type} [Ring A] [Algebra (w646443 p) A]
    {T T' : w846893.v174850 (w088082 j) →₀ A} {x y : A}
    (h : ∀ ξ : w846893.w300491 p B (w646443 p), x * w165243 T ξ * y = w165243 T' ξ)
    (I : w846893.v174850 (w088082 j)) : x * T I * y = T' I := by
  exact DFunLike.congr_fun (w582013.w703864 (p := p) (x := T.mapRange
    (LinearMap.mulRight (w646443 p) y ∘ₗ LinearMap.mulLeft (w646443 p) x) (map_zero _))
    fun ξ => by rw [← w582013.w306969]; exact h ξ) I

theorem w913582 {M : w322504.{0} (w646443 p)} {ι : Type} (G : w420888 M ι)
    (F : w846893.w300491 p B (w646443 p) → M.tov747052.w775052)
    (Q : w846893.v174850 (w088082 j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : w846893.v174850 (w088082 j) →₀ M.tov747052.w775052,
      (∀ I ∈ co.support, Q I h h') ∧ ∀ ξ, G.π h' * F ξ * G.π h = w165243 co ξ) :
    ∃ co : w846893.v174850 (w088082 j) →₀ M.tov747052.w775052, (∀ ξ, F ξ = w165243 co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co hQ w573381 using hF
  have hb : ∀ k k' I, G.π k' * co k k' I * G.π k = co k k' I := fun k k' =>
    w208539 fun ξ => by
      rw [← w573381 k k' ξ, ← mul_assoc, ← mul_assoc, G.idem, mul_assoc _ (G.π k), G.idem]
  refine ⟨∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h', fun ξ => ?_,
    fun I h h' w713276 => ?_⟩
  · rw [w582013.w529102 G (F ξ), w700694]
    exact Finset.sum_congr rfl fun h' _ => by
      rw [w700694]; exact Finset.sum_congr rfl fun h _ => w573381 h h' ξ
  · contrapose! w713276
    simp only [Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← hb k k' I]
    by_cases hk' : h' = k'
    · by_cases hk : h = k
      · subst hk hk'; simp [Finsupp.notMem_support_iff.1 (mt (hQ h h' I) w713276)]
      · simp [mul_assoc, G.w775305 k h (Ne.symm hk)]
    · simp [← mul_assoc, G.w775305 h' k' hk']
end Poly

end w357961.w560388.w779380.w769042
