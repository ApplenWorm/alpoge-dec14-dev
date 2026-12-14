import P.M99558
import P.M21260

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388 (w689164 w213904 w816080 w850890)
open w357961.w560388.w779380 (w704127 w342987 w478944 v974137 v352836 w957165 v834982 w344779 w527905 w940095 w363813 w922516 w756867 w935253
  w548518)

structure w018541 : Prop where
  w224430 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ} {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
    (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : w816080} {P : w478944}, Nonempty (w036615 dep) → P.A = s.A * σ →
      (w816080.M dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ) = d.w281695.M P
  w156008 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ} {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
    (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : w816080} {P : w478944}, Nonempty (w036615 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (w816080.v129527 dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ) = d.w281695.v129527 P
  w707343 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ} {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
    (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : w816080} {P : w478944}, Nonempty (w036615 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (w816080.S dep s (.t z T θ)).eval (w616971 ζ E σ) =
        d.w281695.M P ⊓ d.w281695.Y (fun β => ((z β.1.1).val : ℤ)) (w344779 (v834982 dep T)) 0
          ((v834982 dep T).card * P.A - θ * P.N) ⊔ d.w281695.v129527 P
  w229157 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ} {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
    (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : w816080} {P : w478944}, Nonempty (w036615 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (w816080.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (w616971 ζ E σ) =
        d.w281695.M P ⊓ d.w281695.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.w281695.v129527 P
  w053617 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      w560388.w846893.w084218 dep (w080701.w702044 p) (w560388.w846893.w664217 p (w080701.w702044 p) y) w θ =
        w560388.w846893.w084218 dep (w080701.w702044 p)
          (w560388.w846893.w664217 p (w080701.w702044 p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

private theorem w865349 {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)} (d : w704127 ζ κ (w957165 dep) E) {P : w478944}

private theorem w662444 (ok : P.v364617 (w957165 dep) κ) (w469651 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : v974137 d.w281695 P D), Nonempty (v352836 p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.w717544 hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (w363813 d.w281695 ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.w641148)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.w339360 ▸ hΔ)
  exact ⟨D, m, w922516 (dep := dep) m.a.rep (fun I β => m.v036057 w469651 I β) (by linarith [ok.w492416])⟩

variable (ok : P.v364617 (w957165 dep) κ) (w469651 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : v974137 d.w281695 P D}
  (h : v352836 p (dep := dep) m.a.T D P.N)
abbrev w502557 : w342987 dep := ⟨p, W.M, κ, d.w281695, P, ok, D, m, w469651, h⟩

private theorem w514168 (hB : w018541) (w578199 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : w816080} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : w667447 ι V) (ha : a.v364617 k) :
    (w502557 d ok w469651 h).Pair ((w816080.S dep s (w984794 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (w616971 ζ E σ))
      (w439130.w124998 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (w578199 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.w707343 d ⟨⟨(l, 0), (w578199 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change w560388.w846893.w181772 p dep _ P.N _ = w560388.w846893.w181772 p dep _ P.N _
    rw [hB.w053617 (n := n) (fun l => (w578199 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (w578199 l).1⟩, hl⟩, hB.w229157 d ⟨⟨(l, 0), (w578199 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem w959022 (hB : w018541) : w322656 w560388.w095491 := by
  intro ι _ _ dep n k V 𝒲 η _hne w578199 w112801 hη
  have hne' : Nonempty (w036615 dep) := ⟨⟨(_hne.some, 0), (w578199 _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := w527905 dep
  set kw : ℝ := (𝒲.map fun q => ((w756867 q.1 : ℝ) + w756867 q.2)).sum with w368782
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((w756867 q.1 : ℝ) + w756867 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have w649193 : ∀ q ∈ 𝒲, ((w756867 q.1 : ℝ) + w756867 q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (w560388.w846893.v973332 dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have w326978 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have w453812 : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, w573381, par⟩ := w940095 (w957165 dep) εpos w326978
  obtain ⟨σ₁, w249129⟩ := w865349 (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex w405995 hσ hp
  obtain ⟨P, w282952, w006770, w238084, w834049, ok, w907786⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := w249129 σ ((le_max_right _ _).trans hσ)
  have w376122 : P.Δ = ε * P.N := w834049 ▸ ok.w339360
  have w469651 : P.R + P.Δ + 3 ≤ p := by
    rw [w238084, w376122, w006770, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : w560388.v307400 ζ (σ ^ 2) := ex
  have lt : ∀ β : w560388.w846893.v973332 dep, w957165 dep β < n := fun β => lt_of_lt_of_le β.2 (w578199 β.1.1).2
  obtain ⟨w283160⟩ := ex'.blocks (w957165 dep) E lt w405995
  let d : w704127 ζ (σ ^ 2) (w957165 dep) E := ⟨ex', lt, w405995, w283160⟩
  obtain ⟨D, m, ⟨h⟩⟩ := w662444 d ok w469651 hp2
  let S := w502557 d ok w469651 h
  have w702372 : w845683 ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.w702372 S.P :=
    congrArg₂ w919496.rel (hB.w224430 d hne' w282952) (hB.w156008 d hne' w282952 w006770 w376122)
  refine ⟨?_, fun q hq => ?_⟩
  · have w305471 := (abs_le.1 S.w391641).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [w834049]; nlinarith
    have pos : 0 ≤ P.r * volume.real (w560388.w779380.w790592 (w560388.w846893.v973332 dep) P.N) := w573381.le.trans w907786
    rw [w702372]
    change -(10 * b * P.ε * (P.r * volume.real (w560388.w779380.w790592 _ P.N))) ≤
      S.X.w702372 S.P - P.r * volume.real (w560388.w779380.w790592 _ P.N) at w305471
    nlinarith
  · have pr := w514168 d ok w469651 h hB w578199 (s := ⟨A, ε, hA, εpos⟩) w282952 w006770 w376122 (k := k) y
    have key := H S (w834049.le.trans (min_le_left _ _)) (w667447 ι V)
      (fun a => (w816080.S dep ⟨A, ε, hA, εpos⟩ (w984794 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (w616971 ζ E σ))
      (w439130.w124998 p dep P.N y) q.1 q.2
      ((w112801 q hq).1.mono fun a ha => pr a ha) ((w112801 q hq).2.mono fun a ha => pr a ha)
    have w069046 : w816080.N ⟨A, ε, hA, εpos⟩ * σ = P.N := w006770.symm
    simp only [w634623, w560388.w689164.w979088]
    rw [w069046, w702372]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.w309776.le)
    change C * _ * P.ε ≤ η
    rw [w834049]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w649193 q hq) hC) εpos.le).trans w453812

end w439130.G
