module
public import P.M46938
public import P.M24412

@[expose] public section

noncomputable section
namespace w387988.w898504.w735119
open Finset NumberField IsDedekindDomain w944816
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

def w055047 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : Set K := {y | y - x ∈ w944816.w775179 q k}

def w364845 (Δ : ℕ) : ℤ := ((Δ : ℤ) + 2) / 3

def lift (Δ : ℕ) : ℤ := Δ - w364845 Δ + 1

def v538031 (q : HeightOneSpectrum (𝓞 K)) (m : K → ℤ) (Δ : ℕ) (c : K) : ℤ :=
  m c + w364845 Δ * ((v121985 q c - m c) / w364845 Δ)

theorem w278067 {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < w364845 Δ := by
  unfold w364845; omega

theorem w048757 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : v538031 q m Δ c ≤ v121985 q c := by
  have h := w278067 hΔ
  unfold v538031
  have := Int.mul_ediv_add_emod (v121985 q c - m c) (w364845 Δ)
  have := Int.emod_nonneg (v121985 q c - m c) h.ne'
  linarith

theorem w211541 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : v121985 q c < v538031 q m Δ c + w364845 Δ := by
  have h := w278067 hΔ
  unfold v538031
  have := Int.mul_ediv_add_emod (v121985 q c - m c) (w364845 Δ)
  have := Int.emod_lt_of_pos (v121985 q c - m c) h
  linarith

theorem w071636 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₀ c₁ : K} (h₀ : c₀ ≠ 0)
    (h : c₁ - c₀ ∈ w775179 q (lift Δ + v538031 q m Δ c₀)) :
    c₀ = c₁ ∨ (Δ : ℤ) ≤ 3 * v121985 q (c₁ / c₀ - 1) := by
  by_cases he : c₁ = c₀
  · exact Or.inl he.symm
  right
  rcases h with h | h
  · exact absurd (sub_eq_zero.1 h) he
  have := w961434 q h₀ he h
  have := w211541 q m hΔ c₀
  unfold lift w364845 at *
  omega

theorem w636703 {t t₀ u₀ c : K} {n g e : ℤ} (ht : t ≠ 0) (hn : v121985 q t = n) (hg : 1 ≤ g)
    (hc : c ≠ 0) (he : e ≤ v121985 q c) (ht₀ : t₀ - t ∈ w775179 q (n + g))
    (w407711 : u₀ - t * c ∈ w775179 q (n + g + e)) : c - u₀ / t₀ ∈ w775179 q (g + e) := by
  have w381486 : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at ht₀
    rcases ht₀ with h | h
    · exact ht (neg_eq_zero.1 h)
    · rw [v755959] at h; omega
  have w417522 : v121985 q t₀ = n := by
    by_cases hd : t₀ - t = 0
    · rw [sub_eq_zero.1 hd, hn]
    rcases ht₀ with h | h
    · exact absurd h hd
    have h1 : t₀ = (t₀ - t) + t := by ring
    have hle := w219087 q hd ht (by rw [← h1]; exact w381486)
    rw [← h1] at hle
    have h2 : t = t₀ + -(t₀ - t) := by ring
    have w400025 := w219087 q w381486 (neg_ne_zero.2 hd) (by rw [← h2]; exact ht)
    rw [← h2, v755959] at w400025
    omega
  have hnum : c * t₀ - u₀ ∈ w775179 q (n + g + e) := by
    have h1 : c * t₀ - u₀ = (t₀ - t) * c - (u₀ - t * c) := by ring
    rw [h1]
    refine (w775179 q (n + g + e)).sub_mem ?_ w407711
    exact w534520 q (by omega) (w368736 q ht₀ hc)
  have h2 : c - u₀ / t₀ = (c * t₀ - u₀) * t₀⁻¹ := by field_simp
  rw [h2]
  have := w368736 q hnum (inv_ne_zero w381486)
  rw [w926864, w417522] at this
  exact w534520 q (by omega) this

end w387988.w898504.w735119
