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
open w357961.w560388.w846893.w360855 (w333856 w957321 w715585 w778541 w263582 w014659)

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
    (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l)) (I : v174850 (fun _ : σ => m + 1)) (c : K) :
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

theorem w098810 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : w300491 p ι K} {z : w300491 p σ (v129527 K dep)}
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

private theorem w989888 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : w722469 p dep (w080701.w702044 p) N} (x₀ : w689164 (w667447 ι V)) (l : List (w689164 (w667447 ι V)))
    (h0 : q ∈ w465421 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ w465421 p dep N y w) : q ∈ w465421 p dep N y (w689164.v350108 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ w465421 p dep N y a ⊓ w465421 p dep N y (w689164.v350108 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩


section w715738
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def w972207 (i : Fin s) : w300491 p ι (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) :=
  fun l => w660607 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def w790841 : w300491 p ι (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) :=
  fun l => w660607 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem w410994 (i : Fin s) : w972207 (ι := ι) (κ := κ) (φ := φ) (m := m) p i + w835798 (κ := κ) (φ := φ) (n := m + 1) p i =
    w790841 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, w972207, w790841, w835798]
  abel

theorem w198601 (C : v129527 (w080701.w702044 p) (fun _ : ι => m + 1)) :
    ev (w080701.w702044 p) (fun _ : ι => m + 1) (w790841 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (w080701.w702044 p) (fun _ : ι => m + 1) (w790841 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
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
    show (w317477 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [w317477, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < w198376 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

private theorem w718215 : ∀ t, w198376 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold w198376
  split <;> omega

theorem w753978 (T : Finset (w534253 ι κ φ s)) (t : w534253 ι κ φ s) (ht : w198376 ι κ φ (m + 1) s t = m + 1) :
    w548559.w265716 (w100584 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (w660607 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (w278581 T t m).v712382 (by rw [ht, Nat.sub_self, pow_zero])

theorem w782118 (T : Finset (w534253 ι κ φ s)) (t : w534253 ι κ φ s) (ht : w198376 ι κ φ (m + 1) s t = m + 1) :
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

theorem w216464 (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : w534253 ι κ φ s) ∈ w591434 κ i := by
  simp [w591434]

theorem w265298 (i : Fin s) (y : w534253 ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    w548559.w265716 (w039200 (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) (w591434 κ i) (w664217 p _ y)) (-1) m
      (w835798 (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := w651624 (dep := w198376 ι κ φ (m + 1) s) (K := w080701.w702044 p) (n := m + 1) (w591434 κ i)
    (w664217 p (w080701.w702044 p) y) (.inl l : w534253 ι κ φ s) (show m < w198376 ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := w651624 (dep := w198376 ι κ φ (m + 1) s) (K := w080701.w702044 p) (n := m + 1) (w591434 κ i)
    (w664217 p (w080701.w702044 p) y) (.inr (.inr (.inr (.inl (i, l)))) : w534253 ι κ φ s)
    (show m < w198376 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (w306918 i l)] at hm
  rw [if_pos (w216464 i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - w198376 ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - w198376 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [w300491.w117707] at hm hc
  have hE : w548559.w265716 (w039200 (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) (w591434 κ i) (w664217 p _ y)) (-1) m
      (w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inl l) -
        w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) (fun _ : w534253 ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      w049429 (hy l)
    have ht : WittVector.truncate (m + 1)
        (w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inl l) -
          w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : w835798 (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((w317477 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (.inl l) -
          w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inl l)) -
        (w317477 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (.inr (.inr (.inr (.inl (i, l))))) -
          w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inl l) -
        w664217 p (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [w835798, w660607]
    abel
  rw [key]
  exact (w772477 hm hc).add hE
end w715738

end w647922

open w357961.w560388.w846893.w360855 (w333856 w014659) in
theorem w538717 : w988078 := by
  intro w807248 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A w671894 w231127 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have w352566 : v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support,
        w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
          ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← w647922.w198601 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← w647922.w410994 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      v393700 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [w647922.w116994]
  have w795580 : ∀ J : v174850 (fun _ : ι => m + 1),
      w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
        ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        w271546 p _ _ 1 w671894 := by
    intro J
    have hB := w647922.w274507 (w647922.w718215 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (w647922.w145704 (p := p) i) (w780248 J hC)
    have hH := w647922.w267756 (w647922.w718215 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (w647922.w473249 (p := p) Finset.univ i) J 1
    rw [w647922.w116994, w357961.w560388.w846893.w360855.w263582] at hB
    rw [w357961.w560388.w846893.w360855.w263582] at hH
    exact w333856 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (w294710 hB hH)
  have hoff : ∀ J : v174850 (fun _ : ι => m + 1), v957260 p 1 J ≤ 2 * w864701 k s * N → ∀ i' : Fin s, i' < i →
      w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
        ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        w271546 p _ _ (w502878 (w591434 κ i')) (2 * w864701 k s * N) := by
    intro J w513829 i' hi'
    have hB := w647922.w274507 (w647922.w718215 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (w647922.w605559 (p := p) hi') (w780248 J hC)
    have hH := w647922.w267756 (w647922.w718215 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (w647922.w473249 (p := p) (w591434 κ i') i) J 1
    rw [w647922.w116994] at hB
    exact w333856 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact w513829)
      (w294710 hB hH)
  refine ⟨(w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N),
    fun J w513829 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 w513829).2
    exact ⟨hJ', w795580 J, hoff J hJ'⟩
  ·
    have hsplit : v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [w352566, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have w903384 : ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        w722469 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) N :=
      Submodule.sum_mem _ fun J _ => w516864.2 fun a ha => (w606670.1 (w294710 (w795580 J) hA) a ha).trans_lt hN
    have w167635 : ∀ g : ι → Fin (w067630 ι (m + 1) s k + 1),
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        w084218 (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (w664217 p _ (y' (.inr (.inr (i, g))))) (w502878 (w591434 κ i))
          (2 * w864701 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : w491099 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            w491099 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [w491099]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J w513829 => ?_
      have hJ' : 2 * w864701 k s * N < v957260 p 1 J := not_le.1 (Finset.mem_filter.1 w513829).2
      have hI := w647922.w098810 (w647922.w718215 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (w647922.w265298 (p := p) i _ hy) hJ'
      have := w270185 (w014659 _) hI (w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) * A)
      convert this using 1
      ring
    refine ⟨w903384, ?_⟩
    unfold w915440
    refine w647922.w989888 _ _ (w167635 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w167635 g

end w439130.w949381
