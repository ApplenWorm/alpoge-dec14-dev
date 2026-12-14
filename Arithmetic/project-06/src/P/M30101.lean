module
public import P.M04412
public import P.M35996
public import P.M02223

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704 w439130.V.v621234
open w439130.w966260.Core (v827334)

namespace w505106

theorem v468783 {G : ℕ → ℕ} (hG : w767388 G) {g s n : ℕ} (hs : s ≤ g) :
    g + n + 2 * (s + 1) * n ≤ G^[3] (g + n) := by
  have h₂ : 2 * (s + 1) ≤ G^[1] (g + n) := by
    have hb := hG.2 (g + n)
    have h2 : 2 * (s + 1) ≤ (g + n + 2) ^ (g + n + 2) :=
      calc 2 * (s + 1) ≤ (g + n + 2) ^ 2 := by rw [sq]; nlinarith [Nat.zero_le (g + n), Nat.zero_le s]
        _ ≤ (g + n + 2) ^ (g + n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h2.trans hb
  have hn : n ≤ G^[1] (g + n) := (by omega : n ≤ g + n).trans (hG.w016201 1 _)
  have h₁ : 2 * (s + 1) * n ≤ G^[2] (g + n) := hG.v904578 h₂ hn
  exact hG.v707039 (hG.w016201 2 _) h₁

theorem w688582 {G : ℕ → ℕ} (hG : w767388 G) {g n k a D' : ℕ} (hD : D' ≤ G^[4] (g + n)) :
    a * k + D' ≤ G^[5] (g + n + k + a) := by
  have hak : a * k ≤ G^[4] (g + n + k + a) :=
    hG.up (hG.v904578 (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)) (by norm_num)
  have hD' : D' ≤ G^[4] (g + n + k + a) := hD.trans (hG.w324033 le_rfl (by omega))
  exact hG.v707039 hak hD'

theorem w980085 {G : ℕ → ℕ} (hG : w767388 G) {g s n k a : ℕ} (hs : s ≤ g) :
    s + n + a * k ≤ G^[2] (g + n + k + a) := by
  have h₀ : s + n ≤ G^[1] (g + n + k + a) := (by omega : s + n ≤ g + n + k + a).trans (hG.w016201 1 _)
  have h₁ : a * k ≤ G^[1] (g + n + k + a) := hG.v904578 (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)
  exact hG.v707039 h₀ h₁

end w505106

open w505106 in
theorem w947217 : w505106 := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hG : w767388 G := hL.1
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', w935196, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have w229152 : D' ≤ G^[4] (g + n) := by
    have := hG.v073861 (v468783 hG (n := n) hs)
    exact w935196.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨D', hL.le w229152 (by norm_num), fun k a => ?_⟩
  obtain ⟨e₀, w951656, he₀⟩ := elim s n (a * k) hn
  have w836312 : e₀ ≤ G^[3] (g + n + k + a) := by
    have := hG.v073861 (w980085 hG (n := n) (k := k) (a := a) hs)
    exact w951656.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨max e₀ (a * k + D'), hL.le (max_le (hG.up w836312 (by norm_num)) (w688582 hG w229152)) (by norm_num),
    fun p _ hp c hc Q₀ w686030 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, w795580, w640775, w817069⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (w080701.w702044 p)
    (Q₀ ^ a) (pow_ne_zero a w686030) (w256765 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, w795580.trans (le_max_left _ _), w640775, fun i =>
    ⟨w282860 (w817069 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (w256765 hR₀ a) (w327504 𝓜 κ hF a) (J i) (w817069 i).1
  exact ⟨R', w282860 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end w439130.V.w618655.v477383
