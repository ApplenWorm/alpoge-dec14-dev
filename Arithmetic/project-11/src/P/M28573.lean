import P.M42359
import P.M99057
import P.M81211

section

noncomputable section
namespace w403962.v823908
open scoped NNReal BigOperators
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def w553746 (l : L) (h : 0 < dep l) : v973332 dep := ⟨(l, 0), h⟩

omit [Fact p.Prime] in
private theorem w390454 (l : L) (h : 0 < dep l) :
    (w317477 p dep K l).coeff 0 = X (w553746 l h) := by
  simp [w317477, WittVector.coeff_mk, h, w553746]

theorem w916777 (y : L → ℤ) (l : L) (h : 0 < dep l) :
    v159054 dep K (w664217 p K y) (X (w553746 l h)) = (y l : v129527 K dep) + X (w553746 l h) := by
  rw [v159054, w300491.w117707, w695311]
  change ((w664217 p (v129527 K dep) y + w317477 p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, w657135, w390454 l h]

private theorem w275236 {ι : Type} (hω : ∀ l, 0 ≤ ω l)
    (ψ : MvPolynomial ι ℤ →+* v129527 K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : v129527 K dep) ∈ w360719 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : v129527 K dep) ∈ w360719 p dep K ω 1 := by
  have mul {Q : v129527 K dep} (R : v129527 K dep) (hQ : Q ∈ w360719 p dep K ω 1) : Q * R ∈ w360719 p dep K ω 1 := by
    simpa using w262550 hQ (w910113.2 fun a _ => w073840 hω a : R ∈ w360719 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact add_mem hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : v129527 K dep) =
        (ψ F - ((eval g F : ℤ) : v129527 K dep)) * ψ (X l) +
          (ψ (X l) - (g l : v129527 K dep)) * ((eval g F : ℤ) : v129527 K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact add_mem (mul _ hF) (mul _ (h l))

theorem w951820 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1)
    (j : ℕ) : ((X (w553746 l h) ^ p ^ m) ^ j : v129527 K dep) ∈ w548977 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * w269440 p (w553746 l h)) = ω l := by
    change ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact w595802 (e ▸ w270500.w236240 (p := p) (K := K) (ω := ω) (w553746 l h) (p ^ m)) j

theorem w050847 [Finite L] (hω : ∀ l, 0 ≤ ω l)
    {y : w300491 p L K} {Q : v129527 K dep} (h : v159054 dep K y Q ∈ w360719 p dep K ω 1) {a : ℕ} {θ : ℝ}
    (hθ : θ < a) (R R' : v129527 K dep) : R * Q ^ a * R' ∈ w084218 dep K y ω θ := by
  classical
  have := Fintype.ofFinite L
  rw [mul_comm R, mul_assoc]
  refine w270185 hω ?_ _
  rw [w084218, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact w270500.w778541 (w034142 h a) (by rwa [mul_one])

variable {ι κ φ : Type} {m s : ℕ}

theorem w623593 {T : Finset (w988133 ι κ φ s)}
    (hT : ∀ l, Sum.inl l ∈ T) (y : w988133 ι κ φ s → ℤ) (F : MvPolynomial ι ℤ) :
    v159054 (w651953 ι κ φ (m + 1) s) _ (w664217 p _ y) (w928214 p (m + 1)
             (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : v129527 (w080701.w702044 p) (w651953 ι κ φ (m + 1) s)) ∈
        w360719 p _ _ (w502878 T) 1 := by
  refine w275236 (w270500.w014659 T)
    ((((v159054 (w651953 ι κ φ (m + 1) s) _ (w664217 p _ y)).comp ((w928214 p (m + 1)).comp
      (w199037 p (fun _ : ι => m + 1) (w080701.w702044 p)))).toRingHom).comp
        (MvPolynomial.map (Int.castRingHom _))) _ (fun l => ?_) F
  have h0 : 0 < w651953 ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : w928214 (κ := κ) (φ := φ) (s := s) p (m + 1)
      ((w317477 p (fun _ : ι => m + 1) (w080701.w702044 p) l).coeff 0) = X (w553746 _ h0) := by
    rw [w390454 l (Nat.succ_pos m)]
    exact rename_X _ _
  have w694113 : ((y (.inl l) : ℤ) : v129527 (w080701.w702044 p) (w651953 ι κ φ (m + 1) s)) ^ p ^ m =
      y (.inl l) :=
    map_intCast (iterateFrobenius (v129527 (w080701.w702044 p) (w651953 ι κ φ (m + 1) s)) p m) _
  change v159054 (w651953 ι κ φ (m + 1) s) _ (w664217 p _ y) (w928214 p (m + 1)
    (w199037 p (fun _ : ι => m + 1) (w080701.w702044 p)
      (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, w199037, aeval_X, map_pow, map_pow, e2, w916777, Nat.add_sub_cancel,
    add_pow_char_pow, w694113, add_sub_cancel_left]
  have := w270500.w215250
    (w951820 (p := p) (K := w080701.w702044 p) (ω := w502878 T) h0 rfl 1)
  simpa [w502878, hT l] using this

theorem w749011 : w819789 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hu hy i f gg E A w231127 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have w602365 : ∀ v l, w193424 (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ w651953 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold w651953; split <;> omega))
  have w116464 := (w373627 ι κ φ (m + 1) s k (fun _ => 0) u p hn (fun _ => by simp)
    hu).1 i i.2 f
  have iU := fun y : w988133 ι κ φ s → ℤ => w623593 (p := p) (m := m)
    (T := w692926 (ι := ι) (φ := φ) κ i) (fun l => by simp [w692926]) y (u i f)
  generalize w928214 (κ := κ) (φ := φ) (s := s) p (m + 1)
    (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U at w116464 iU ⊢
  have h0 : 0 < w651953 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have w517820 := fun y => w916777 (p := p) (K := w080701.w702044 p) y _ h0
  have w442854 := fun ω j => w951820 (p := p) (K := w080701.w702044 p) (ω := ω) (m := 0)
    h0 rfl j
  simp only [pow_zero, pow_one] at w442854
  generalize (X (w553746 _ h0) : v129527 (w080701.w702044 p) (w651953 ι κ φ (m + 1) s)) = π at w517820 w442854
  have w155840 : π ∈ w271546 p _ _ 1 k := by
    have := w270500.w123060 (w442854 1 1)
    rw [pow_one] at this
    exact w804917 (by simpa using hk) this
  refine w853577.1 ?_
  rw [w201616, ← add_sub_cancel π U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have w618255 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have w903384 : π ^ j * (U - π) ^ (E - j) * A ∈ w722469 p (w651953 ι κ φ (m + 1) s) (w080701.w702044 p) N :=
    w270500.w521463 (w294710 (w294710 (w539713 w155840 j) (w539713 (sub_mem w116464 w155840) _)) hA) (by
      rw [Nat.cast_sub w618255]
      linarith)
  by_cases hj' : (gg + w004386 k s) * N < j
  · refine Submodule.mem_sup_right (w853577.2 ⟨w903384, hmono p _ _ _ _ _ _
      (fun l _ => w602365 (.inl ()) l) subset_rfl ?_⟩)
    have e : w664217 p (w080701.w702044 p)
        (w193424 (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    change π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, w290997, mul_assoc]
    refine w270500.w451970 (w270500.w014659 _)
      (w270500.w778541 (w270500.w215250 (w442854 _ j)) ?_) _
    simpa [w502878] using hj'
  · have idx (y : w988133 ι κ φ s → ℤ)
        (e : y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f)) :
        π ^ j * (U - π) ^ (E - j) * A ∈ w084218 (w651953 ι κ φ (m + 1) s) (w080701.w702044 p)
          (w664217 p (w080701.w702044 p) y) (w502878 (w692926 κ i)) (2 * w004386 k s * N) := by
      have h1 : π ∈ w360719 p _ _ (w502878 (w692926 κ i)) 1 := by
        simpa [w502878, w692926] using w270500.w215250 (w442854 (w502878 (w692926 κ i)) 1)
      refine w050847 (w270500.w014659 _) ?_ ?_ _ _
      · rw [map_sub, w517820, ← sub_sub, e]
        exact sub_mem (iU y) h1
      · rw [Nat.cast_sub w618255]
        linarith
    have w623496 (g) : π ^ j * (U - π) ^ (E - j) * A ∈ w217893 p (w651953 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (w692926 κ i) (2 * w004386 k s))) :=
      w853577.2 ⟨w903384, hmono p _ _ _ _ _ _ (fun l _ => w602365 (.inr (.inr (i, g))) l)
        subset_rfl (idx _ (by simp only [w193424]))⟩
    refine Submodule.mem_sup_left (w647864 (w623496 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w623496 g

end w403962.v823908
