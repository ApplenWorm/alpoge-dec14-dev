module

public import P.M61107
public import P.M71008
public import P.M61225
public import P.M83425
public import P.M66472

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w779380

private theorem w660168 {α β : Type} {q : β → Prop} {f : α → β} {x : w689164 α} (h : x.v783589 fun a => q (f a)) :
    (x.map f).v783589 q := w689164.v783589.v011456 (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem w514791 {V V' : Type} (f : V → V') {a : w667447 V} (h : a.v364617) : (a.map f).v364617 := by
  cases a <;> exact h

private theorem w865349 {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {σ : ℝ}
  {E : w536022 n → w080701.w131897 → ZMod (p ^ n)} (d : w704127 ζ (σ ^ 2) (w957165 (w560388.w846893.w949607 n)) (w040559 E)) {P : w478944}

private theorem w662444 (ok : P.v364617 (w957165 (w560388.w846893.w949607 n)) (σ ^ 2)) (w469651 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : v974137 d.w281695 P D), Nonempty (v352836 p (dep := w560388.w846893.w949607 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.w717544 hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (w363813 d.w281695 ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.w641148)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.w339360 ▸ hΔ)
  exact ⟨D, m, w922516 (dep := w560388.w846893.w949607 n) m.a.rep (fun I β => m.v036057 w469651 I β) (by linarith [ok.w492416])⟩

variable (ok : P.v364617 (w957165 (w560388.w846893.w949607 n)) (σ ^ 2)) (w469651 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : v974137 d.w281695 P D}
  (h : v352836 p (dep := w560388.w846893.w949607 n) m.a.T D P.N)
abbrev w779380.w702583 : w342987 (w560388.w846893.w949607 n) := ⟨p, W.M, σ ^ 2, d.w281695, P, ok, D, m, w469651, h⟩

private theorem v908891 (hn : 0 < n) {s : w816080} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : w667447 (w300491 (ZMod (p ^ n)))) (ha : a.v364617) :
    (w702583 d ok w469651 h).Pair ((s.S n a).eval (w616971 ζ E σ)) (w124998 p (w080701.w702044 p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, w236209 hn ha.1, w707343 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := w926859 hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, w229157 d hA hN hΔ ω γ, rfl⟩
end Prime

theorem w318025 : w664789 w095491 w375464 := by
  intro n V 𝒲 η hn w112801 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := w527905 (w846893.w949607 n)
  set k : ℝ := (𝒲.map fun q => ((w756867 q.1 : ℝ) + w756867 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((w756867 q.1 : ℝ) + w756867 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have w649193 : ∀ q ∈ 𝒲, ((w756867 q.1 : ℝ) + w756867 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (w846893.v973332 (w846893.w949607 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have w326978 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have w453812 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, w573381, par⟩ := w940095 (w957165 (w846893.w949607 n)) εpos w326978
  obtain ⟨σ₁, w249129⟩ := w865349 (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex w405995 hσ hp val w046085
  obtain ⟨P, w282952, w006770, w238084, w834049, ok, w907786⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := w249129 σ ((le_max_right _ _).trans hσ)
  have w376122 : P.Δ = ε * P.N := w834049 ▸ ok.w339360
  have w469651 : P.R + P.Δ + 3 ≤ p := by
    rw [w238084, w376122, w006770, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨w283160⟩ := v307400.blocks ex (w957165 (w560388.w846893.w949607 n)) (w040559 E) (w039972 hn) (w820936 w405995)
  let d : w704127 ζ (σ ^ 2) (w957165 (w560388.w846893.w949607 n)) (w040559 E) := ⟨ex, w039972 hn, w820936 w405995, w283160⟩
  obtain ⟨D, m, ⟨h⟩⟩ := w662444 d ok w469651 hp2
  let S := w702583 d ok w469651 h
  have w702372 : w046085 = S.X.w702372 S.P := congrArg₂ w919496.rel (w224430 d w282952) (w156008 d w282952 w006770 w376122)
  have pair := v908891 d ok w469651 h hn (s := ⟨A, ε, hA, εpos⟩) w282952 w006770 w376122
  refine ⟨?_, fun q hq => ?_⟩
  · have w305471 := (abs_le.1 S.w391641).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [w834049]; nlinarith
    have pos : 0 ≤ P.r * volume.real (w790592 (w560388.w846893.v973332 (w560388.w846893.w949607 n)) P.N) := w573381.le.trans w907786
    rw [w702372]
    change -(10 * b * P.ε * (P.r * volume.real (w790592 _ P.N))) ≤ S.X.w702372 S.P - P.r * volume.real (w790592 _ P.N) at w305471
    nlinarith
  · have key := H S (w834049.le.trans (min_le_left _ _)) _ (fun a => (w816080.S ⟨A, ε, hA, εpos⟩ n a).eval (w616971 ζ E σ))
      (w124998 p (w080701.w702044 p) n P.N) (q.1.map (w667447.map y)) (q.2.map (w667447.map y))
      (w660168 ((w112801 q hq).1.mono fun a ha => pair _ (w514791 y ha)))
      (w660168 ((w112801 q hq).2.mono fun a ha => pair _ (w514791 y ha)))
    have w069046 : w816080.N ⟨A, ε, hA, εpos⟩ * σ = P.N := w006770.symm
    simp only [val, w689164.w979088]
    rw [w069046, w702372]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.w309776.le)
    rw [w935253, w935253]
    change C * _ * P.ε ≤ η
    rw [w834049]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w649193 q hq) hC) εpos.le).trans w453812

end w357961.w560388
