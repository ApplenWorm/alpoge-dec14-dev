import P.M80970

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

theorem w531218 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : v174850 dep) :
    v957260 p (fun l => ω₁ l + ω₂ l) a = v957260 p ω₁ a + v957260 p ω₂ a := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem w639172 {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ w502878 T l := by
  unfold w502878; split_ifs <;> norm_num

theorem w035753 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : v129527 K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ w271546 p dep K ω γ) {a : v174850 dep} (ha : a ∈ Q.support) : v957260 p ω a ≤ γ := h ha

theorem w398313 (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem w025386 : w161220 := by
  intro p _ r s l m w300491 hr hl h1 h2 h3 h4 h5
  constructor
  · rw [w606670]
    intro a ha
    have e1 := w035753 h1 ha
    have e2 := w035753 h2 ha
    have w694113 := w035753 h3 ha
    have w033666 := w035753 h4 ha
    have w574061 := w035753 h5 ha
    have hw : ∀ y : v574918 r, (1 : v574918 r → ℝ) y ≤
        w502878 {v574918.v604374} y + w502878 {v574918.w277002} y + w502878 {v574918.v599770} y + w502878 {v574918.v641011} y +
          w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) y := by
      intro y
      have n1 := w639172 ({v574918.v604374} : Finset (v574918 r)) y
      have w570428 := w639172 ({v574918.w277002} : Finset (v574918 r)) y
      have w074350 := w639172 ({v574918.v599770} : Finset (v574918 r)) y
      have w809400 := w639172 ({v574918.v641011} : Finset (v574918 r)) y
      have w888237 := w639172 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ : Finset (v574918 r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011} : Finset (v574918 r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : w502878 ({v574918.v604374} : Finset (v574918 r)) v574918.v604374 = 1 := by simp [w502878]
          linarith
        · have : w502878 ({v574918.w277002} : Finset (v574918 r)) v574918.w277002 = 1 := by simp [w502878]
          linarith
        · have : w502878 ({v574918.v599770} : Finset (v574918 r)) v574918.v599770 = 1 := by simp [w502878]
          linarith
        · have : w502878 ({v574918.v641011} : Finset (v574918 r)) v574918.v641011 = 1 := by simp [w502878]
          linarith
      · have : w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ : Finset (v574918 r)) y = 1 := by
          unfold w502878; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := w946431 (p := p) hw a
    rw [w531218, w531218, w531218, w531218] at hm
    have hA := w398313 r s l (w355979 m) hr hl
    have hA' : ((w355979 m * (l + s) : ℕ) : ℝ) + ((w355979 m * (l + s) : ℕ) : ℝ) + ((w355979 m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((w355979 m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * w355979 m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [w606670]
    intro a ha
    have e1 := w035753 h1 ha
    have e2 := w035753 h2 ha
    have hw : ∀ y : v574918 r, w502878 ({v574918.v604374, v574918.w277002} : Finset (v574918 r)) y ≤ w502878 {v574918.v604374} y + w502878 {v574918.w277002} y := by
      intro y
      have n1 := w639172 ({v574918.v604374} : Finset (v574918 r)) y
      have w570428 := w639172 ({v574918.w277002} : Finset (v574918 r)) y
      by_cases hy : y ∈ ({v574918.v604374, v574918.w277002} : Finset (v574918 r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : w502878 ({v574918.v604374} : Finset (v574918 r)) v574918.v604374 = 1 := by simp [w502878]
          have : w502878 ({v574918.v604374, v574918.w277002} : Finset (v574918 r)) v574918.v604374 = 1 := by simp [w502878]
          linarith
        · have : w502878 ({v574918.w277002} : Finset (v574918 r)) v574918.w277002 = 1 := by simp [w502878]
          have : w502878 ({v574918.v604374, v574918.w277002} : Finset (v574918 r)) v574918.w277002 = 1 := by simp [w502878]
          linarith
      · have : w502878 ({v574918.v604374, v574918.w277002} : Finset (v574918 r)) y = 0 := by
          unfold w502878; rw [if_neg hy]
        linarith
    have hm := w946431 (p := p) hw a
    rw [w531218] at hm
    have hA' : ((w355979 m * (l + s) : ℕ) : ℝ) + ((w355979 m * (l + s) : ℕ) : ℝ) = ((2 * w355979 m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end w439130.A
