module
public import P.M93703

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w897838 (j : Fin g) : w574215 g := ⟨(j, j), le_rfl⟩

def w249429 (m : w574215 g → ℤ) : Prop :=
  ∀ p : w574215 g, 2 * |m p| ≤ m (w897838 p.1.1) + m (w897838 p.1.2)

def w474517 (m : w574215 g → ℤ) : ℤ := ∑ j, m (w897838 j)

def w410844 (M d : ℕ) (m : w574215 g → ℤ) (x : w594081 g → ℂ) : ℂ :=
  x none ^ d * exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * x (some p) / (M : ℂ) ^ 2)

def w528260 (M : ℕ) : Subfield ℂ := (IntermediateField.adjoin ℚ {w794249 M}).toSubfield

def w395818 (L : Subfield ℂ) (M : ℕ) (F : w034115 g) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (m : I → w574215 g → ℤ) (a : I → ℂ),
    (∀ i, a i ∈ L) ∧ (∀ i, w249429 (m i)) ∧
    (∀ D B : ℕ, {i | d i ≤ D ∧ w474517 (m i) ≤ B}.Finite) ∧
    ∀ x : w144373 g, HasSum (fun i => a i * w410844 M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * w410844 M (d i) (m i) x.1‖

theorem w177965 {m : w574215 g → ℤ} (h : w249429 m) : 0 ≤ w474517 m := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 2 * |m (w897838 j)| ≤ m (w897838 j) + m (w897838 j) := h (w897838 j)
  have h2 := abs_nonneg (m (w897838 j))
  linarith

theorem w249429.add {m m' : w574215 g → ℤ} (h : w249429 m)
    (h' : w249429 m') : w249429 (m + m') := by
  intro p
  have h1 := h p
  have h2 := h' p
  have h3 := abs_add_le (m p) (m' p)
  simp only [Pi.add_apply]
  linarith

theorem w395818.mono {L L' : Subfield ℂ} {M : ℕ} {F : w034115 g} (h : L ≤ L') (hF : w395818 L M F) :
    w395818 L' M F := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  exact ⟨I, d, m, a, fun i => h (ha i), hm, hfin, hs⟩

private theorem w533146 : w249429 (0 : w574215 g → ℤ) := by
  intro p
  simp

private theorem w302111 (M d : ℕ) (x : w594081 g → ℂ) :
    w410844 M d (0 : w574215 g → ℤ) x = x none ^ d := by
  simp [w410844]

theorem w995490 {L : Subfield ℂ} (M : ℕ) {a : ℂ} (ha : a ∈ L) :
    w395818 L M (algebraMap ℂ (w034115 g) a) := by
  refine ⟨Unit, fun _ => 0, fun _ => 0, fun _ => a, fun _ => ha, fun _ => w533146,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have w573381 : (algebraMap ℂ (w034115 g) a).1 x = a := rfl
  rw [w573381]
  convert hasSum_fintype (fun _ : Unit => a * w410844 M 0 (0 : w574215 g → ℤ) x.1) using 1
  simp [w302111]

theorem w509163 (L : Subfield ℂ) (M : ℕ) : w395818 L M (w969531 g) := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => L.one_mem, fun _ => w533146,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have w573381 : (w969531 g).1 x = x.1 none := rfl
  rw [w573381]
  convert hasSum_fintype (fun _ : Unit => 1 * w410844 M 1 (0 : w574215 g → ℤ) x.1) using 1
  simp [w302111]

theorem w395818.add {L : Subfield ℂ} {M : ℕ} {F G : w034115 g} (hF : w395818 L M F)
    (hG : w395818 L M G) : w395818 L M (F + G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  obtain ⟨J, d', m', a', ha', hm', w539228, hs'⟩ := hG
  refine ⟨I ⊕ J, Sum.elim d d', Sum.elim m m', Sum.elim a a', ?_, ?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [ha i, ha' j]
  · rintro (i | j)
    exacts [hm i, hm' j]
  · intro D B
    refine (((hfin D B).image Sum.inl).union ((w539228 D B).image Sum.inr)).subset ?_
    rintro (i | j) hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hi, rfl⟩
  · have w573381 : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [w573381]
    exact ⟨HasSum.sum (hs x).1 (hs' x).1, Summable.sum _ (hs x).2 (hs' x).2⟩

theorem w395818.smul {L : Subfield ℂ} {M : ℕ} {F : w034115 g} (hF : w395818 L M F) {a : ℂ}
    (ha : a ∈ L) : w395818 L M (a • F) := by
  obtain ⟨I, d, m, b, hb, hm, hfin, hs⟩ := hF
  refine ⟨I, d, m, fun i => a * b i, fun i => L.mul_mem ha (hb i), hm, hfin, fun x => ?_⟩
  have w573381 : (a • F).1 x = a * F.1 x := rfl
  rw [w573381]
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hs x).1.mul_left a
  · simpa only [mul_assoc, norm_mul] using (hs x).2.mul_left ‖a‖

private theorem w462638 {M : ℕ} (hM : M ≠ 0) (d : ℕ) (m : w574215 g → ℤ)
    (x : w594081 g → ℂ) (p : w574215 g) :
    w410844 M d m (x + ((M : ℂ) ^ 2) • Pi.single (some p) 1) = w410844 M d m x := by
  set y : w594081 g → ℂ := x + ((M : ℂ) ^ 2) • Pi.single (some p) 1 with hy
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM)
  have w220495 : ∀ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + if p = q then (m p : ℂ) else 0 := by
    intro q
    by_cases hq : p = q
    · subst hq
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
      field_simp
    · have hq' : (some q : w594081 g) ≠ some p := fun e => hq (Option.some.inj e).symm
      simp [hy, hq, hq']
  have hsum : ∑ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      ∑ q, (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + (m p : ℂ) := by
    rw [Finset.sum_congr rfl fun q _ => w220495 q, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hnone : y none = x none := by
    simp [hy]
  have w354342 : exp (2 * Real.pi * I * (m p : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m p : ℂ) = (m p : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I (m p)
  unfold w410844
  rw [hnone, hsum, mul_add, exp_add, w354342, mul_one]

theorem w395818.v684303 {L : Subfield ℂ} {M : ℕ} {F : w034115 g} (hF : w395818 L M F)
    (x : w144373 g) (p : w574215 g) (hx : x.1 + ((M : ℂ) ^ 2) • Pi.single (some p) 1 ∈ w144373 g) :
    F.1 ⟨_, hx⟩ = F.1 x := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hxx : (⟨_, hx⟩ : w144373 g) = x := Subtype.ext (by simp)
    rw [hxx]
  obtain ⟨I, d, m, a, -, -, -, hs⟩ := hF
  have h1 := (hs ⟨_, hx⟩).1
  have h2 := (hs x).1
  simp only [w462638 hM] at h1
  exact h1.unique h2

end w439130.w611278
