import P.M31250
import P.M31552

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w576900

namespace w877358
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def w057773 (l : L) (h : 0 < dep l) : v973332 dep := ⟨(l, 0), h⟩

theorem w390454 (l : L) (h : 0 < dep l) : (w317477 p dep K l).coeff 0 = X (w057773 l h) := by
  simp only [w317477, WittVector.coeff_mk]
  exact dif_pos h

theorem w128763 (y : L → ℤ) (l : L) (h : 0 < dep l) :
    v159054 dep K (w664217 p K y) (X (w057773 l h)) = (y l : v129527 K dep) + X (w057773 l h) := by
  rw [v159054, w300491.w117707, w695311]
  show ((w664217 p (v129527 K dep) y + w317477 p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, w657135, w390454 l h]

theorem w950222 {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* v129527 K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : v129527 K dep) ∈ w360719 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : v129527 K dep) ∈ w360719 p dep K ω 1 := by
  have mul : ∀ {Q : v129527 K dep} (R : v129527 K dep), Q ∈ w360719 p dep K ω 1 → Q * R ∈ w360719 p dep K ω 1 := fun R hQ => by
    simpa using w262550 hQ (w910113.2 fun a _ => w073840 hω a : R ∈ w360719 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : v129527 K dep) =
        (ψ F - ((eval g F : ℤ) : v129527 K dep)) * ψ (X l) + (ψ (X l) - (g l : v129527 K dep)) * ((eval g F : ℤ) : v129527 K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))

theorem w382667 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (w057773 l h) ^ p ^ m) ^ j : v129527 K dep) ∈ w548977 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := w270500.w236240 (p := p) (K := K) (ω := ω) (w057773 l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * w269440 p (w057773 l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact w595802 (e ▸ h1) j

theorem w260367 [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : w300491 p L K} {Q : v129527 K dep} (h : v159054 dep K y Q ∈ w360719 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : v129527 K dep) : R * Q ^ a * R' ∈ w084218 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine w270185 hω ?_ _
  rw [w084218, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact w270500.w778541 (w034142 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

theorem w743630 {T : Finset (w534253 ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : w534253 ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    v159054 (w198376 ι κ φ (m + 1) s) _ (w664217 p _ y) (v602423 p (m + 1) (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) ∈ w360719 p _ _ (w502878 T) 1 := by
  refine w950222 (w270500.w014659 T)
    ((((v159054 (w198376 ι κ φ (m + 1) s) _ (w664217 p _ y)).comp ((v602423 p (m + 1)).comp
      (w199037 p (fun _ : ι => m + 1) (w080701.w702044 p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < w198376 ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) ((w317477 p (fun _ : ι => m + 1) (w080701.w702044 p) l).coeff 0) =
      X (w057773 _ h0) := by
    rw [w390454 l (Nat.succ_pos m)]
    exact rename_X _ _
  have w694113 : ((y (.inl l) : ℤ) : v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) p m) _
  show v159054 (w198376 ι κ φ (m + 1) s) _ (w664217 p _ y) (v602423 p (m + 1) (w199037 p (fun _ : ι => m + 1) (w080701.w702044 p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, w199037, aeval_X, map_pow, map_pow, e2, w128763, Nat.add_sub_cancel, add_pow_char_pow, w694113,
    add_sub_cancel_left]
  have := w270500.w215250 (w382667 (p := p) (K := w080701.w702044 p) (ω := w502878 T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, w502878, if_pos (hT l)] at this
end w877358
open w877358

theorem w798603 : w366746 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ w905775 w383179 _ z ρ u p _ N y' hu _ _ hy i f gg E A w231127 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have w602365 : ∀ v l, w491099 (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ w198376 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold w198376; split <;> omega))
  have w116464 := (w039961 ι κ φ (m + 1) s k (fun _ => 0) u p w905775 (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : w534253 ι κ φ s → ℤ => w743630 (p := p) (m := m) (T := w591434 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [w591434]) y (u i f)
  generalize v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at w116464 iU ⊢
  have h0 : 0 < w198376 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have w517820 := fun y => w128763 (p := p) (K := w080701.w702044 p) y _ h0
  have w442854 := fun ω j => w382667 (p := p) (K := w080701.w702044 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at w442854
  generalize (X (w057773 _ h0) : v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) = π at w517820 w442854
  have w155840 : π ∈ w271546 p _ _ 1 k := by
    have := w270500.w123060 (w442854 1 1)
    rw [pow_one] at this
    exact w288042 (by simpa using hk) this
  refine w423702.1 ?_
  have w094317 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [w443535, w094317, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have w618255 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have w903384 : π ^ j * (U - π) ^ (E - j) * A ∈ w722469 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) N :=
    w270500.w521463 (w294710 (w294710 (w539713 w155840 j) (w539713 (Submodule.sub_mem _ w116464 w155840) _)) hA) (by
      rw [Nat.cast_sub w618255]
      linarith)
  by_cases hj' : (gg + w864701 k s) * N < j
  · refine Submodule.mem_sup_right (w423702.2 ⟨w903384, h1f p _ _ _ _ _ _ (fun l _ => w602365 (.inl ()) l) subset_rfl ?_⟩)
    have e : w664217 p (w080701.w702044 p) (w491099 (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, w290997, mul_assoc]
    refine w270500.w451970 (w270500.w014659 _)
      (w270500.w778541 (w270500.w215250 (w442854 _ j)) ?_) _
    rwa [w502878, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : w534253 ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ w084218 (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (w664217 p (w080701.w702044 p) y)
          (w502878 (w591434 κ i)) (2 * w864701 k s * N) := fun y e => by
      have h1 := w270500.w215250 (w442854 (w502878 (w591434 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, w502878, if_pos (by simp [w591434])] at h1
      refine w260367 (w270500.w014659 _) ?_ ?_ _ _
      · rw [map_sub, w517820, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub w618255]
        linarith
    have w623496 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ w617383 p (w198376 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (w591434 κ i) (2 * w864701 k s))) := fun g =>
      w423702.2 ⟨w903384, h1f p _ _ _ _ _ _ (fun l _ => w602365 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [w491099]))⟩
    refine Submodule.mem_sup_left (w206870 (w623496 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w623496 g

end w439130.w949381
