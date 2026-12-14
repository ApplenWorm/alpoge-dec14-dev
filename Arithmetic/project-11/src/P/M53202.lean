import P.M87160
import P.M44118
import P.M28137
import P.M67784
import P.M33131

section

noncomputable section
namespace w403962.v823908
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164)
open w357961.w560388.w846893.w360855 (w333856 w957321 w715585 w778541
  w263582 w014659)

section w562024
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem w191139 {S : Type} [CommRing S] {Φ : w548559.w560912 S} {g : ℤ} {a b : WittVector p S}
    (ha : w548559.w265716 Φ g m a) (hb : w548559.w265716 Φ g m b) : w548559.w265716 Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.v480196

private theorem w611047 [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : w548559.w560912 S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : w300491 p σ S} {g : ℤ} (hz : ∀ l, w548559.w265716 Φ g m (z l)) (I : v174850 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (w731930 p I l : ℤ)) :=
  w566167 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem w652782 [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : v174850 (fun _ : σ => m + 1)) :
    ((g * ∑ l, (w731930 p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * v957260 p 1 I := by
  rw [w723958]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem w496032 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : w300491 p σ (v129527 K dep)} {g : ℤ} (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l))
    (I : v174850 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ w271546 p dep K (w502878 T) (g * v957260 p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← w652782]
  exact w957321 hn (w611047 (Φ := w100584 p dep K (m + 1) T)
    (w548559.w957124 _) (fun c => w548559.w789809 _ c) hz I c)

theorem w720392 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : w300491 p σ (v129527 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) T) g m (z l)) {A : v129527 K (fun _ : σ => m + 1)}
    (hA : A ∈ w271546 p _ K 1 γ) :
    ev K _ z A ∈ w271546 p dep K (w502878 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => w333856 (fun _ => le_rfl) ?_
    (w496032 hn hz a _)
  exact mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (by exact_mod_cast hg)

theorem w054664 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : w300491 p L K} {z : w300491 p σ (v129527 K dep)}
    (hz : ∀ l, w548559.w265716 (w039200 dep K (m + 1) T y) (-1) m (z l)) {I : v174850 (fun _ : σ => m + 1)}
    (hI : γ < v957260 p 1 I) :
    ev K _ z (monomial I 1) ∈ w084218 dep K y (w502878 T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := w611047 (K := K) (Φ := w039200 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => w548559.w957124 _ hxy hP)
    (fun c => by
      change v159054 dep K y (algebraMap K _ c) ∈ (w548559.w178168 K _).F 0
      rw [AlgHom.commutes]
      exact w548559.w789809 _ c) hz I 1
  rw [neg_mul] at h
  have h' := w715585 hn h
  rw [w652782, Int.cast_one, one_mul] at h'
  exact w778541 hI h'

end w562024

private theorem w039775 {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : w722469 p dep (w080701.w702044 p) N}
    (x₀ : w689164 (w439130.w667447 L V)) (l : List (w689164 (w439130.w667447 L V)))
    (h0 : q ∈ w439130.w949381.w465421 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ w439130.w949381.w465421 p dep N y w) :
    q ∈ w439130.w949381.w465421 p dep N y (w689164.v350108 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def w094968 (i : Fin s) : w300491 p ι (v129527 (w080701.w702044 p) (w651953 ι κ φ (m + 1) s)) :=
  fun l => w510483 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def w419903 : w300491 p ι (v129527 (w080701.w702044 p) (w651953 ι κ φ (m + 1) s)) :=
  fun l => w510483 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem w564711 (i : Fin s) :
    w094968 (κ := κ) (φ := φ) (m := m) p i + w212192 (κ := κ) (φ := φ) (n := m + 1) p i =
      w419903 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, w094968, w419903, w212192]
  abel

theorem w363703 :
    ev (w080701.w702044 p) (fun _ : ι => m + 1) (w419903 (κ := κ) (φ := φ) (m := m) (s := s) p) =
      w928214 (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [w695311, w928214, rename_X]
  change (w317477 p (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [w317477, WittVector.coeff_mk,
    show v.1.2 < w651953 ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem w333933 (i : Fin s) :
    ev (w080701.w702044 p) (fun _ : ι => m + 1) (w094968 (κ := κ) (φ := φ) (m := m) p i) =
      w005523 (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [w695311, w005523, rename_X]
  change (w317477 p (w651953 ι κ φ (m + 1) s) (w080701.w702044 p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [w317477, WittVector.coeff_mk,
    show v.1.2 < w651953 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem w203595 [Finite (w988133 ι κ φ s)] (T : Finset (w988133 ι κ φ s))
    (t : w988133 ι κ φ s) (ht : w651953 ι κ φ (m + 1) s t = m + 1) :
    w548559.w265716 (w100584 p (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (w510483 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (w988133 ι κ φ s)
  (w278581 T t m).v712382 (by rw [ht, Nat.sub_self, pow_zero])

theorem w678259 [Finite (w988133 ι κ φ s)] (T : Finset (w988133 ι κ φ s))
    (i : Fin s) (l : ι) :
    w548559.w265716 (w100584 p (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) T) 1 m
      (w212192 (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : w651953 ι κ φ (m + 1) s t = m + 1) :=
    (w203595 (p := p) T t ht).mono (w548559.w957124 _) (by split_ifs <;> norm_num)
  w191139 (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem w979493 (i : Fin s) (l : ι) :
    w548559.w265716 (w100584 p (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) Finset.univ) 1 m
      (w094968 (κ := κ) (φ := φ) (m := m) p i l) :=
  (w203595 Finset.univ _ rfl).v712382 (by simp)

theorem w328168 {i i' : Fin s} (hi : i' < i) (l : ι) :
    w548559.w265716 (w100584 p (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) (w692926 κ i'))
      0 m (w094968 (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : w988133 ι κ φ s) ∉ w692926 κ i' := by
    simp [w692926, not_le.2 hi]
  exact (w203595 (w692926 κ i') _ rfl).v712382 (by simp [h])

theorem w782368 (i : Fin s) (y : w988133 ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    w548559.w265716 (w039200 (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) (w692926 κ i)
      (w664217 p _ y)) (-1) m (w212192 (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := v129527 (w080701.w702044 p) (w651953 ι κ φ (m + 1) s)
  set Φ := w039200 (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) (m + 1) (w692926 κ i)
    (w664217 p (w080701.w702044 p) y)
  have hmem (t : w988133 ι κ φ s) (ht : t ∈ w692926 κ i)
      (hd : w651953 ι κ φ (m + 1) s t = m + 1) :
      w548559.w265716 Φ (-1) m (w317477 p (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) t - w664217 p R y t) := by
    have h := w651624 (dep := w651953 ι κ φ (m + 1) s) (K := w080701.w702044 p)
      (n := m + 1) (w692926 κ i) (w664217 p (w080701.w702044 p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, w300491.w117707] at h
    exact h
  have hE :
      w548559.w265716 Φ (-1) m (w664217 p R y (.inl l) - w664217 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (w664217 p R y (.inl l) - w664217 p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, w049429 (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have w137697 := hmem (.inl l) (by simp [w692926]) rfl
  have w313408 := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [w692926]) rfl
  have key : w212192 (κ := κ) (φ := φ) (n := m + 1) p i l =
      (w317477 p _ (w080701.w702044 p) (.inl l) - w664217 p R y (.inl l) -
        (w317477 p _ (w080701.w702044 p) (.inr (.inr (.inr (.inl (i, l))))) -
          w664217 p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (w664217 p R y (.inl l) - w664217 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold w212192 w510483
    abel
  rw [key]
  exact (w191139 w137697 w313408).add hE

end points

theorem w366803 : w794577 := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A w671894 w231127 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have w578199 := w970017 (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set w551747 := 2 * w004386 k s * N
  set term : v174850 (fun _ : ι => m + 1) → v129527 (w080701.w702044 p) (w651953 ι κ φ (m + 1) s) := fun J =>
    w005523 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
      ev (w080701.w702044 p) (fun _ : ι => m + 1) (w212192 (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with w220495
  set S := (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support
  have w352566 : w928214 (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← w363703 (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← w564711 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      v393700 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [w333933]
  have w795580 (J : v174850 (fun _ : ι => m + 1)) : term J ∈ w271546 p _ _ 1 w671894 := by
    have hB := w720392 w578199 zero_le_one (w979493 (p := p) i) (w780248 J hC)
    have hH := w496032 w578199 (w678259 (p := p) Finset.univ i) J 1
    rw [w333933, w263582] at hB
    rw [w263582] at hH
    exact w333856 (fun _ => le_rfl) (by simp) (w294710 hB hH)
  have hoff (J : v174850 (fun _ : ι => m + 1)) (w513829 : v957260 p 1 J ≤ w551747) (i' : Fin s) (hi' : i' < i) :
      term J ∈ w271546 p _ _ (w502878 (w692926 κ i')) w551747 := by
    have hB := w720392 w578199 le_rfl (w328168 (p := p) hi') (w780248 J hC)
    have hH := w496032 w578199 (w678259 (p := p) (w692926 κ i') i) J 1
    rw [w333933] at hB
    exact w333856 (fun _ => le_rfl) (by simpa using w513829) (w294710 hB hH)
  refine ⟨S.filter (fun J => v957260 p 1 J ≤ w551747), fun J w513829 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 w513829).2
    exact ⟨hJ', w795580 J, hoff J hJ'⟩
  have hsplit : w928214 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => v957260 p 1 J ≤ w551747), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ v957260 p 1 J ≤ w551747), term J * A := by
    rw [w352566, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => v957260 p 1 J ≤ w551747)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have w167635 (g : ι → Fin (w300870 ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ v957260 p 1 J ≤ w551747), term J * A ∈
        w084218 (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) (w664217 p _ (y' (.inr (.inr (i, g)))))
          (w502878 (w692926 κ i)) w551747 := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [w193424, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J w513829 => ?_
    have hI := w054664 w578199 (w782368 (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 w513829).2)
    have e : term J * A = ev (w080701.w702044 p) (fun _ : ι => m + 1)
        (w212192 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (w005523 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) * A) := by
      simp only [w220495]
      ring
    rw [e]
    exact w270185 (w014659 _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => w516864.2 fun a ha =>
    (w606670.1 (w294710 (w795580 J) hA) a ha).trans_lt hN, ?_⟩
  exact w039775 _ _ (w167635 _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w167635 g

end w403962.v823908
