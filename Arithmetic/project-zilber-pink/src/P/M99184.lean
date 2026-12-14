module
public import P.M67439
public import P.M31066
public import P.M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w083008
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

private theorem w100366 (s : Finset ℕ) (g : ℕ → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ i, NumberField.house ((g i : 𝓞 L) : L) ≤ H) :
    NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (((∏ i ∈ (∅ : Finset ℕ), g i : 𝓞 L)) : L) = ((1 : ℤ) : L) := by simp
    rw [h1, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hm : (((g a * ∏ i ∈ s, g i : 𝓞 L)) : L) = ((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L) := by
      push_cast
      rfl
    rw [hm]
    calc NumberField.house (((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L))
        ≤ NumberField.house ((g a : 𝓞 L) : L) * NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) :=
          NumberField.house_mul_le _ _
      _ ≤ H * H ^ s.card := mul_le_mul (hg a) ih (NumberField.house_nonneg _) hH
      _ = H ^ s.card * H := by ring

variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w995463 {j k : ℕ} (hj : j < G.N) (hk : k < G.n) :
    v780494 (fun ω => w136914 b (w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω))) ≠ w136914 b (G.X k ω) + G.v911147 k * w136914 b (G.w007812 j ω)) ≤
      1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n)
      (fun i : Fin G.n => w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀))).prodCongr
      (Equiv.refl (w778835 D G.B₀ × w778835 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → w778835 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × w778835 D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have w494636 : w369767 fun ω => e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.w007812 i ω, G.w065886 i ω)) := w063112.w523873 G.w405995 e
  obtain ⟨w123109, -, hind⟩ := (w250976
    (E := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.w007812 i ω, G.w065886 i ω))).1)
    (E' := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.w007812 i ω, G.w065886 i ω))).2)).mp w494636
  have hF : w704569 (fun ω => G.v911147 k * w136914 b (G.w007812 j ω)) (fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω,
      G.R ω, fun i : Fin G.N => (G.w007812 i ω, G.w065886 i ω))).2) := by
    intro ω ω' h
    have h2 := congrArg (fun p => (p.2.2.2 ⟨j, hj⟩).1) h
    have hR : G.w007812 j ω = G.w007812 j ω' := h2
    show G.v911147 k * w136914 b (G.w007812 j ω) = G.v911147 k * w136914 b (G.w007812 j ω')
    rw [hR]
  have w389562 : w369767 (G.X k) := w123109
  have w418712 : Indep (G.X k) (fun ω => G.v911147 k * w136914 b (G.w007812 j ω)) := hind.mono (fun _ _ h => h) hF
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.w990750 k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have w643909 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have w612669 : 0 ≤ G.w212115 := by linarith [G.w992280]
  have hPi : NumberField.house ((G.v911147 k : 𝓞 L) : L) ≤ G.w212115 ^ (G.n - k) := by
    have := w100366 (Finset.Ico k G.n) G.π w612669 G.w671160
    rw [Nat.card_Ico] at this
    exact this
  have hK0 : 0 ≤ c ^ 3 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ) :=
    mul_nonneg (mul_nonneg hc3 (pow_nonneg w612669 _)) (Nat.cast_nonneg _)
  have hB : ∀ ω, w154501 b (G.v911147 k * w136914 b (G.w007812 j ω)) ≤ ⌊c ^ 3 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ)⌋₊ := by
    intro ω
    apply Nat.le_floor
    have hlt : (w154501 b (w136914 b (G.w007812 j ω)) : ℝ) ≤ (G.w005243 : ℝ) := by
      exact_mod_cast (w861661 b (G.w007812 j ω)).le
    calc (w154501 b (G.v911147 k * w136914 b (G.w007812 j ω)) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.v911147 k : 𝓞 L) : L) * w154501 b (w136914 b (G.w007812 j ω)) :=
          G.law.w387984 _ _
      _ ≤ c ^ 3 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPi hc3) hlt (Nat.cast_nonneg _)
            (mul_nonneg hc3 (pow_nonneg w612669 _))
  have hKu : c ^ 4 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ) * (G.u : ℝ) ≤ (G.w990750 k : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, G.n - k = m + 1 := ⟨G.n - k - 1, by omega⟩
    have hm' : G.n - k - 1 = m := by omega
    have w624311 : (G.w990750 k : ℝ) = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by
      simp only [w865716.w990750, w865716.u, w865716.s]
      rw [hm']
      push_cast
      ring
    have hle : c ^ 4 * G.w212115 * (G.w005243 : ℝ) ≤ (G.B₀ : ℝ) := G.w761746
    have w774246 : G.w212115 ≤ (G.u : ℝ) := by
      have h4 : 1 ≤ c ^ 4 := one_le_pow₀ hc1
      have h5 : c ^ 4 * G.w212115 ≤ (G.u : ℝ) := G.le_u
      nlinarith
    have hus : (G.u : ℝ) ≤ (G.s : ℝ) := by
      have w905690 : (G.s : ℝ) = (G.u : ℝ) * (G.u : ℝ) := by
        simp only [w865716.s, w865716.u]
        push_cast
        ring
      have hu1 : (1 : ℝ) ≤ (G.u : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
      rw [w905690]
      nlinarith
    have w462571 : G.w212115 ^ m ≤ (G.s : ℝ) ^ m := pow_le_pow_left₀ w612669 (w774246.trans hus) m
    rw [w624311, hm, pow_succ]
    calc c ^ 4 * (G.w212115 ^ m * G.w212115) * (G.w005243 : ℝ) * (G.u : ℝ)
        = (c ^ 4 * G.w212115 * (G.w005243 : ℝ)) * (G.w212115 ^ m * (G.u : ℝ)) := by ring
      _ ≤ (G.B₀ : ℝ) * ((G.s : ℝ) ^ m * (G.u : ℝ)) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_right w462571 hu.le)
            (mul_nonneg (pow_nonneg w612669 _) hu.le) (Nat.cast_nonneg _)
      _ = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by ring
  refine (w155340 b w389562 w418712 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ)⌋₊ : ℝ) ≤ c ^ 3 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ) :=
    Nat.floor_le hK0
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ)⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ)) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul w643909 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.w212115 ^ (G.n - k) * (G.w005243 : ℝ) * (G.u : ℝ) := by ring
    _ ≤ (G.w990750 k : ℝ) := hKu
    _ = 1 * (G.w990750 k : ℝ) := by ring

end w883580.Field.w083008
