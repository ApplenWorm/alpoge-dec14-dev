import P.M09089

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w497490
open w357961 w357961.w075803
open w439130.G
open w357961.w560388 (w689164 w213904 w816080 w850890)
open w357961.w560388.w779380 (w704127 w342987 w478944 v974137 v352836 w957165 v834982 w344779 w363813 w922516 w756867)

theorem w389570 {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)} (d : w704127 ζ κ (w957165 dep) E) {P : w478944}

theorem w985120 (ok : P.v364617 (w957165 dep) κ) (w469651 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : v974137 d.w281695 P D), Nonempty (v352836 p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.w717544 hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (w363813 d.w281695 ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.w641148)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.w339360 ▸ hΔ)
  exact ⟨D, m, w922516 (dep := dep) m.a.rep (fun I β => m.v036057 w469651 I β) (by linarith [ok.w492416])⟩

variable (ok : P.v364617 (w957165 dep) κ) (w469651 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : v974137 d.w281695 P D}
  (h : v352836 p (dep := dep) m.a.T D P.N)

theorem w563633 (hB : w018541) (w578199 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : w816080} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : w667447 ι V) (ha : a.v364617 k) :
    (w439130.G.w502557 d ok w469651 h).Pair ((w816080.S dep s (w984794 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (w616971 ζ E σ))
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

theorem w756784 : w582479 := by
  intro hB ι _ _ dep n k w713276 w578199 w651975 C ε hε hC w414210 w316566 w326978 w839977 A ρ v₀ σ₀ hA w573381 par
  have hne' : Nonempty (w036615 dep) := ⟨⟨(w713276.some, 0), (w578199 w713276.some).1⟩⟩
  set b : ℝ := (Fintype.card (w560388.w846893.v973332 dep) : ℝ) with hb
  have w676305 : 100 * (b + 1) * ε ≤ 1 := w326978
  intro p _ _ W ζ σ E V y ex w405995 hσ hp
  obtain ⟨P, w282952, w006770, w238084, w834049, ok, w907786⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := w389570 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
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
  obtain ⟨D, m, ⟨h⟩⟩ := w985120 d ok w469651 hp2
  let S := w439130.G.w502557 d ok w469651 h
  have w702372 : w845683 ⟨A, ε, hA, hε⟩ ζ E σ = S.X.w702372 S.P :=
    congrArg₂ w919496.rel (hB.w224430 d hne' w282952) (hB.w156008 d hne' w282952 w006770 w376122)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have w305471 := (abs_le.1 S.w391641).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [w834049]; nlinarith
    have pos : 0 ≤ P.r * volume.real (w560388.w779380.w790592 (w560388.w846893.v973332 dep) P.N) := w573381.le.trans w907786
    rw [w702372]
    change -(10 * b * P.ε * (P.r * volume.real (w560388.w779380.w790592 _ P.N))) ≤
      S.X.w702372 S.P - P.r * volume.real (w560388.w779380.w790592 _ P.N) at w305471
    nlinarith
  · have pr := w563633 d ok w469651 h hB w578199 (s := ⟨A, ε, hA, hε⟩) w282952 w006770 w376122 (k := k) y
    have key := w414210 S ((le_of_eq w834049).trans w316566) (w667447 ι V)
      (fun a => (w816080.S dep ⟨A, ε, hA, hε⟩ (w984794 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (w616971 ζ E σ))
      (w439130.w124998 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have w069046 : w816080.N ⟨A, ε, hA, hε⟩ * σ = P.N := w006770.symm
    simp only [w634623, w560388.w689164.w979088]
    rw [w069046, w702372]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.w309776.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [w834049]
    have hw' : ((w756867 x : ℝ) + w756867 x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans w839977

end w439130.E.w497490
