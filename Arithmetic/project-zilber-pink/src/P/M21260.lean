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

private theorem w660168 {α β : Type} {q : β → Prop} {f : α → β} {x : w689164 α}
    (h : x.v783589 fun a => q (f a)) :
    (x.map f).v783589 q :=
  w689164.v783589.v011456 (q := fun a => q (f a)) (g := fun a => .atom (f a)) (fun _ ha => ha) h
private theorem w514791 {V V' : Type} (f : V → V') {a : w667447 V} (h : a.v364617) : (a.map f).v364617 := by
  cases a <;> exact h
private theorem w865349 {ρ a : ℝ} :
    ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨|ρ| + |a| + 3, fun σ hσ => ?_⟩
  have h3 : 3 ≤ σ := by linarith [abs_nonneg ρ, abs_nonneg a]
  have sq := mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ σ)
  have w778835 : σ * σ ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith [le_abs_self ρ, le_abs_self a]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}
  {ζ : w075803.w745122 W n} {σ : ℝ}
  {E : w536022 n → w080701.w131897 → ZMod (p ^ n)}
  (d : w704127 ζ (σ ^ 2) (w957165 (w560388.w846893.w949607 n)) (w040559 E)) {P : w478944}

private theorem w662444 (ok : P.v364617 (w957165 (w560388.w846893.w949607 n)) (σ ^ 2))
    (w469651 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : v974137 d.w281695 P D),
      Nonempty (v352836 p (dep := w560388.w846893.w949607 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.w717544 hp
  obtain ⟨D, hD, hw⟩ := ((w363813 d.w281695 ok c).and hc).exists
  obtain ⟨m⟩ := hD hw
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.w641148]) ok.ε_pos.le
  have hN : 0 < P.N := pos_of_mul_pos_right (by rw [← ok.w339360]; exact hΔ) ok.ε_pos.le
  exact ⟨D, m, w922516 m.a.rep (fun I β hI => m.v036057 w469651 I β hI) (by linarith [ok.w492416])⟩
variable (ok : P.v364617 (w957165 (w560388.w846893.w949607 n)) (σ ^ 2)) (w469651 : P.R + P.Δ + 3 ≤ p)
  {D : ℕ} {m : v974137 d.w281695 P D}
  (h : v352836 p (dep := w560388.w846893.w949607 n) m.a.T D P.N)
abbrev w779380.w702583 : w342987 (w560388.w846893.w949607 n) :=
  ⟨p, W.M, σ ^ 2, d.w281695, P, ok, D, m, w469651, h⟩

private theorem v908891 (hn : 0 < n) {s : w816080} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
    (hΔ : P.Δ = s.ε * P.N)
    (a : w667447 (w300491 (ZMod (p ^ n)))) (ha : a.v364617) :
    (w702583 d ok w469651 h).Pair ((s.S n a).eval (w616971 ζ E σ)) (w124998 p (w080701.w702044 p) n P.N a) := by
  cases a with
  | t z T θ =>
    obtain ⟨hT, -⟩ := ha
    exact Or.inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, w236209 hn hT,
      w707343 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨h1, ⟨l, hl⟩, -⟩ := ha
    obtain ⟨β, rfl⟩ := w926859 hn l
    exact Or.inr ⟨ω, γ * P.N, h1, ⟨β, hl⟩, w229157 d hA hN hΔ ω γ, rfl⟩
end Prime

theorem w318025 : w664789 w095491 w375464 := by
  intro n V 𝒲 η hn w112801 hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := w527905 (w846893.w949607 n)
  obtain ⟨K, hK, w834004⟩ : ∃ K : ℝ, 0 ≤ C * K ∧ ∀ q ∈ 𝒲, (w756867 q.1 : ℝ) + w756867 q.2 ≤ K :=
    ⟨Nat.cast (𝒲.map fun q => w756867 q.1 + w756867 q.2).sum, mul_nonneg hC (Nat.cast_nonneg _),
      fun q hq => by
        rw [← Nat.cast_add, Nat.cast_le]
        exact List.le_sum_of_mem (List.mem_map_of_mem hq)⟩
  set b : ℝ := Nat.cast (Fintype.card (w846893.v973332 (w846893.w949607 n)))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * K + 1)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (div_pos one_pos (by linarith)) (div_pos hη (by linarith)))
  have hε₁ : 100 * (b + 1) * ε ≤ 1 :=
    (le_div_iff₀' (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂ : ε * (C * K + 1) ≤ η :=
    (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A, ρ, v₀, σ₀, hA, hv₀, w484628⟩ := w940095 (w957165 (w846893.w949607 n)) hε hε₁
  obtain ⟨σ₁, w249129⟩ := w865349 (ρ := ρ) (a := ε * (ε / A))
  let s : w816080 := ⟨A, ε, hA, hε⟩
  refine ⟨s, v₀ / 2, max σ₀ σ₁, half_pos hv₀, ?_⟩
  intro p _ _ W ζ σ E y hX hU hσ hp3
  obtain ⟨P, w239323, hPN, hPR, hPε, ok, w573381⟩ := w484628 σ ((le_max_left _ _).trans hσ)
  have hl := w249129 σ ((le_max_right _ _).trans hσ)
  have hN : P.N = s.N * σ := hPN
  have hΔ : P.Δ = s.ε * P.N := by rw [ok.w339360, hPε]
  have w469651 : P.R + P.Δ + 3 ≤ p := by
    have e : ε * (ε / A * σ) = ε * (ε / A) * σ := by ring
    rw [ok.w339360, hPR, hPε, hPN, e]
    linarith [hl.1]
  have hp2 : p ≠ 2 := by
    have : (2 : ℝ) < p := hl.2.trans_le hp3
    rintro rfl
    norm_num at this
  have hX' : v307400 ζ (σ ^ 2) := hX
  have d : w704127 ζ (σ ^ 2) (w957165 (w846893.w949607 n)) (w040559 E) :=
    ⟨hX', w039972 hn, w820936 hU, (hX'.blocks _ _ (w039972 hn) (w820936 hU)).some⟩
  obtain ⟨D, m, ⟨hd⟩⟩ := w662444 d ok w469651 hp2
  let S := w702583 d ok w469651 hd
  have w308160 : w919496.rel ((s.M n).eval (w616971 ζ E σ)) ((s.v129527 n).eval (w616971 ζ E σ)) = S.X.w702372 S.P := by
    rw [w224430 (s := s) d w239323, w156008 d w239323 hN hΔ] <;> rfl
  have w961853 : v₀ / 2 ≤ S.X.w702372 S.P := by
    have h := (abs_le.1 S.w391641).1
    have hv' : v₀ ≤ S.P.r * volume.real (w790592 _ S.P.N) := w573381
    rw [show S.P.ε = ε from hPε] at h
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 10 * b * ε ≤ 1 / 2) (hv₀.le.trans hv')]
  have hW : ∀ x : w689164 (w667447 V), x.v783589 w667447.v364617 → (x.map (w667447.map y)).v783589 fun a =>
      S.Pair ((s.S n a).eval (w616971 ζ E σ)) (w124998 p (w080701.w702044 p) n P.N a) :=
    fun x hx => w660168 (hx.mono fun a ha =>
      v908891 (s := s) d ok w469651 hd hn w239323 hN hΔ _ (w514791 y ha))
  dsimp only
  rw [w308160, ← hN]
  refine ⟨w961853, fun q hq => ?_⟩
  have hw := w834004 q hq
  rw [← w935253 (w667447.map y) q.1, ← w935253 (w667447.map y) q.2] at hw
  rw [w689164.w979088, w689164.w979088]
  refine (H S (hPε.trans_le (min_le_left _ _)) _ _ _ _ _ (hW _ (w112801 q hq).1)
    (hW _ (w112801 q hq).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [show S.P.ε = ε from hPε]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hε.le]
end w357961.w560388
