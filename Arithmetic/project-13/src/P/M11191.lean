import P.M72764
import P.M44118
import P.M28137
import P.M67784

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

namespace w647922
open w357961.w560388.w846893.w360855
  (w333856 w957321 w715585 w778541 w263582 w014659)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem w772477 {S : Type} [CommRing S] {Φ : w548559.w560912 S} {g : ℤ} {a b : WittVector p S}
    (ha : w548559.w265716 Φ g m a) (hb : w548559.w265716 Φ g m b) : w548559.w265716 Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.v480196

theorem w048668 {S : Type} [CommRing S] [Algebra K S] {Φ : w548559.w560912 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p σ S} {g : ℤ} (hz : ∀ l, w548559.w265716 Φ g m (z l))
    (I : v174850 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (w731930 p I l : ℤ)) :=
  w566167 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem w726215 (g : ℤ) (I : v174850 (fun _ : σ => m + 1)) :
    ((g * ∑ l, (w731930 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * v957260 p 1 I := by
  rw [w723958]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem w267756 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : w300491 p σ (v129527 K dep)} {g : ℤ}
    (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l)) (I : v174850 (fun _ : σ => m + 1))
    (c : K) :
    ev K _ z (monomial I c) ∈ w271546 p dep K (w502878 T) (g * v957260 p 1 I) := by
  rw [← w726215]
  exact w957321 hn (w048668 (Φ := w100584 p dep K (m + 1) T) (w548559.w957124 _)
    (fun c => w548559.w789809 _ c) hz I c)

theorem w274507 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : w300491 p σ (v129527 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l)) {A : v129527 K (fun _ : σ => m + 1)}
    (hA : A ∈ w271546 p _ K 1 γ) : ev K _ z A ∈ w271546 p dep K (w502878 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => w333856 (fun _ => le_rfl) ?_ (w267756 hn hz a _)
  exact mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (by exact_mod_cast hg)

theorem w098810 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : w300491 p ι K}
    {z : w300491 p σ (v129527 K dep)}
    (hz : ∀ l, w548559.w265716 (w039200 dep K (m + 1) T y) (-1) m (z l)) {I : v174850 (fun _ : σ => m + 1)}
    (hI : γ < v957260 p 1 I) : ev K _ z (monomial I 1) ∈ w084218 dep K y (w502878 T) γ := by
  have h := w048668 (K := K) (Φ := w039200 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => w548559.w957124 _ hxy hP)
    (fun c => by
      show v159054 dep K y (algebraMap K _ c) ∈ (w548559.w178168 K _).F 0
      rw [AlgHom.commutes]
      exact w548559.w789809 _ c) hz I 1
  rw [neg_mul] at h
  have h' := w715585 hn h
  rw [w726215, Int.cast_one, one_mul] at h'
  exact w778541 hI h'
end gen

section w715738
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def w972207 (i : Fin s) : w300491 p ι (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) :=
  fun l => w660607 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def w790841 : w300491 p ι (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) :=
  fun l => w660607 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem w410994 (i : Fin s) : w972207 (ι := ι) (κ := κ) (φ := φ) (m := m) p i + w835798 (κ := κ) (φ := φ)
    (n := m + 1) p i =
    w790841 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, w972207, w790841, w835798]
  abel

theorem w198601 (C : v129527 (w080701.w702044 p) (fun _ : ι => m + 1)) :
    ev (w080701.w702044 p) (fun _ : ι => m + 1) (w790841 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (w080701.w702044 p) (fun _ : ι => m + 1)
      (w790841 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [w695311, v602423, rename_X]
    show (w317477 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [w317477, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < w198376 ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem w116994 (i : Fin s) (C : v129527 (w080701.w702044 p) (fun _ : ι => m + 1)) :
    ev (w080701.w702044 p) (fun _ : ι => m + 1) (w972207 (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      w402490 (κ := κ) (φ := φ) p i C := by
  have : ev (w080701.w702044 p) (fun _ : ι => m + 1) (w972207 (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      w402490 (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [w695311, w402490, rename_X]
    show (w317477 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [w317477, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < w198376 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

theorem w753978 (T : Finset (w534253 ι κ φ s)) (t : w534253 ι κ φ s) (ht : w198376 ι κ φ (m + 1) s t = m + 1) :
    w548559.w265716 (w100584 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (w660607 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (w278581 T t m).v712382 (by rw [ht, Nat.sub_self, pow_zero])

theorem w782118 (T : Finset (w534253 ι κ φ s)) (t : w534253 ι κ φ s)
    (ht : w198376 ι κ φ (m + 1) s t = m + 1) :
    w548559.w265716 (w100584 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) T) 1 m
      (w660607 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (w753978 T t ht).mono (w548559.w957124 _) (by split_ifs <;> norm_num)

theorem w473249 (T : Finset (w534253 ι κ φ s)) (i : Fin s) (l : ι) :
    w548559.w265716 (w100584 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) T) 1 m
      (w835798 (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  w772477 (w782118 T _ rfl) (w782118 T _ rfl)

theorem w145704 (i : Fin s) (l : ι) :
    w548559.w265716 (w100584 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) Finset.univ) 1 m
      (w972207 (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (w753978 Finset.univ _ rfl).v712382 (by simp)

theorem w605559 {i i' : Fin s} (hi : i' < i) (l : ι) :
    w548559.w265716 (w100584 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) (w591434 κ i')) 0 m
      (w972207 (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : w534253 ι κ φ s) ∉ w591434 κ i' := by
    simp [w591434, not_le.2 hi]
  exact (w753978 (w591434 κ i') _ rfl).v712382 (by simp [h])

theorem w306918 (i : Fin s) (l : ι) : (.inl l : w534253 ι κ φ s) ∈ w591434 κ i := by
  simp [w591434]

theorem w216464 (i : Fin s) (l : ι) :
    (.inr (.inr (.inr (.inl (i, l)))) : w534253 ι κ φ s) ∈ w591434 κ i := by
  simp [w591434]

end w715738

end w647922

end w439130.w949381
