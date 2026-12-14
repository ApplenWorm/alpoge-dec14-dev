import P.M64002

noncomputable section

namespace w439130.v917244.w306963

open MvPolynomial w439130.V.w618655

namespace v999155

variable {ι κ μ ν F : Type} [Field F] (D : v999155 ι κ μ ν F)

def v908891 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.T := ⟨.inl (a, b), by simp [v952775, den, ha, hb]⟩

def v489398 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) : D.T :=
  ⟨.inr (.inl ((j, k), b)), by simp [v952775, den, hk, hb]⟩

theorem w899924 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.x (D.v908891 a b ha hb) = D.y a / D.y b := by
  simp [x, v908891, v952775, den]

theorem w900453 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    D.x (D.v489398 j k b hk hb) = aeval D.y (D.p j k) / D.y b ^ D.e j := by
  simp [x, v489398, v952775, den]

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (hom : ∀ c, (D.v952775 c).IsHomogeneous (D.v957260 c) ∧ (D.den c).IsHomogeneous (D.v957260 c)) {g : ℕ}
  (V : D.T → F) (hV : w718181 g D.x V) (hrel : ∀ l, v992012 g (D.rel l))
include hom hV hrel

theorem w259688 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) :
    V (D.v908891 a b ha hb) = (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 := by
  have h := D.v466447 hom V hV hrel (D.v908891 a b ha hb)
  rw [show (D.v908891 a b ha hb).1 = .inl (a, b) from rfl, show D.v952775 (.inl (a, b)) = X a from rfl,
    show D.den (.inl (a, b)) = X b from rfl, w760681, w760681, aeval_X, aeval_X] at h
  exact h

theorem w462114 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    V (D.v489398 j k b hk hb) / D.x (D.v489398 j k b hk hb) =
      v680926 D.y (D.v V) (D.p j k) / aeval D.y (D.p j k) - D.e j * D.v V b / D.y b := by
  have h := D.v466447 hom V hV hrel (D.v489398 j k b hk hb)
  rw [show (D.v489398 j k b hk hb).1 = .inr (.inl ((j, k), b)) from rfl,
    show D.v952775 (.inr (.inl ((j, k), b))) = D.p j k from rfl,
    show D.den (.inr (.inl ((j, k), b))) = X b ^ D.e j from rfl, map_pow, aeval_X] at h
  have hd := w755715 D.y (D.v V) b (D.e j)
  rw [eq_div_of_mul_eq hb hd] at h
  rw [D.w900453, h]
  field_simp

theorem w263750 : D.v204373 V D.b₀ = 0 := by
  have h := D.w259688 hom V hV hrel D.b₀ D.b₀ D.hb₀ D.hb₀
  rw [D.w610308 V _ D.hb₀]
  have e : D.v455516 D.b₀ D.hb₀ = D.v908891 D.b₀ D.b₀ D.hb₀ D.hb₀ := rfl
  rw [e, h]
  ring

theorem v918387 (w713276 : ∃ a, D.v204373 V a ≠ 0) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (w : AbsoluteValue F ℝ)
    (b : ι) (k : κ → μ) (hb : ∀ a, w (D.y a) ≤ w (D.y b))
    (hk : ∀ j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k j)))) :
    ∃ l : D.T, 0 < w (V l / D.x l) ∧
      ((w564015 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l) * w (D.x l) ∧ w (D.x l) ≤ 1) ∨
        (∃ j, l.1 = .inr (.inl ((j, k j), b)) ∧
          w564015 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l))) := by
  have hyb : D.y b ≠ 0 := fun h => by
    have h1 := hb D.b₀
    rw [h, map_zero] at h1
    exact absurd (w.pos D.hb₀) (not_lt.mpr h1)
  haveI : Nonempty ι := ⟨b⟩
  set S1 : ι → F := fun a => (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 with hS1
  set w649985 : κ → F := fun j => v680926 D.y (D.v V) (D.p j (k j)) / aeval D.y (D.p j (k j)) - D.e j * D.v V b / D.y b
    with hS2
  have hsize : w564015 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = max (⨆ a, w (S1 a)) (⨆ j, w (w649985 j)) := rfl
  have w961853 : D.v V D.b₀ = 0 := by
    show D.y D.b₀ * D.v204373 V D.b₀ = 0
    rw [D.w263750 hom V hV hrel, mul_zero]
  have w483633 : ∀ a, D.y a = 0 → D.v V a = 0 := fun a h => by
    show D.y D.b₀ * D.v204373 V a = 0
    rw [D.w548850 V a h, mul_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, S1 a ≠ 0 := by
    by_contra w264725
    push_neg at w264725
    obtain ⟨a, ha⟩ := w713276
    have key : ∀ a, D.v V a * D.y b - D.y a * D.v V b = 0 := fun a => by
      have h := w264725 a
      simp only [hS1] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hyb)
    have w091031 := key D.b₀
    have hvb : D.y D.b₀ * D.v V b = 0 := by linear_combination -w091031 + D.y b * w961853
    have w649318 : D.v V b = 0 := (mul_eq_zero.mp hvb).resolve_left D.hb₀
    have w488808 := key a
    have hva : D.v V a * D.y b = 0 := by linear_combination w488808 + D.y a * w649318
    have w544177 : D.y D.b₀ * D.v204373 V a = 0 := (mul_eq_zero.mp hva).resolve_right hyb
    exact ha ((mul_eq_zero.mp w544177).resolve_left D.hb₀)
  have hA : 0 < ⨆ a, w (S1 a) :=
    (w.pos ha₁).trans_le (le_ciSup (f := fun a => w (S1 a)) (Finite.bddAbove_range _) a₁)
  rcases le_total (⨆ j, w (w649985 j)) (⨆ a, w (S1 a)) with hle | hle
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => w (S1 a))
    have w873088 : S1 a ≠ 0 := fun h => by
      simp only [h, map_zero] at ha
      exact absurd hA (not_lt.mpr ha.ge)
    have hya : D.y a ≠ 0 := fun h => w873088 (by simp only [hS1, h, w483633 a h]; ring)
    have hVl : V (D.v908891 a b hya hyb) = S1 a := D.w259688 hom V hV hrel a b hya hyb
    have hVx : V (D.v908891 a b hya hyb) = V (D.v908891 a b hya hyb) / D.x (D.v908891 a b hya hyb) *
        D.x (D.v908891 a b hya hyb) := (div_mul_cancel₀ _ (D.v750773 _)).symm
    have hV0 : V (D.v908891 a b hya hyb) ≠ 0 := by rw [hVl]; exact w873088
    refine ⟨D.v908891 a b hya hyb, w.pos (div_ne_zero hV0 (D.v750773 _)), Or.inl ⟨?_, ?_⟩⟩
    · rw [hsize, max_eq_left hle, ← ha, ← map_mul, ← hVx, hVl]
    · rw [D.w899924, map_div₀]
      exact (div_le_one (w.pos hyb)).mpr (hb a)
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Real.iSup_of_isEmpty (fun j => w (w649985 j))] at hle
      exact absurd hA (not_lt.mpr hle)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (w649985 j))
    have hpj : aeval D.y (D.p j (k j)) ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := hD j
      intro h
      have h1 := hk j k₀
      rw [h, map_zero] at h1
      exact absurd (w.pos hk₀) (not_lt.mpr h1)
    have hr : V (D.v489398 j (k j) b hpj hyb) / D.x (D.v489398 j (k j) b hpj hyb) = w649985 j :=
      D.w462114 hom V hV hrel j (k j) b hpj hyb
    have hB : 0 < ⨆ j, w (w649985 j) := hA.trans_le hle
    refine ⟨D.v489398 j (k j) b hpj hyb, ?_, Or.inr ⟨j, rfl, ?_⟩⟩
    · rw [hr, hj]
      exact hB
    · rw [hsize, max_eq_right hle, ← hj, hr]

end Fin

end v999155

end w439130.v917244.w306963
