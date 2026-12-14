module

public import P.M97387
public import P.M21962
public import P.M37888
public import P.M36795
public import P.M13429
public import P.M27479

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}
  (S : w379801 h c p)

theorem w248824 {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : w354531 v642603) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (w003997 : (y, u) ∈ 𝒢) (w328037 : w521195 y) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : w131897 → Γ} {T' : w131897 → Δ}
    (hT : w369767 (v908891 T T')) (w083031 : v050344 T y) (w270907 : v050344 T' z) (hz : z.v463997 = 0) (v : S.R.F) (w573381 : v050344 T' v)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (w080981 : 2 * N * (w225675 y + w225675 z) ≤ ρ)
    (w163894 : w682062 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (w184270 : w682062 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    w530770 (S.v040221 (y ⊞₂ z)) v ≤ w530770 (S.v040221 z) v + w225675 v * (w225675 y / √N + 4 * N * √(N * γ)) := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := w894829.w731748 (w115140.w882778 hT)
  have hy' : w964890 I (g • y) := (w083031.smul g).w658189 hI
  have hz' : w964890 I' (g • z) := (w270907.smul g).w658189 hI'
  have hv' : w964890 I' (g • v) := (w573381.smul g).w658189 hI'
  have w073579 : ∀ {r o : ℝ} {x : h.W.M.F}, w682062 h.toExt r o x → w682062 h.toExt r o (g • x) := by
    rintro r o x ⟨x₀, h1, h2⟩
    refine ⟨g • x₀, ?_, ?_⟩
    · rw [w058570.v050755 h.W]; exact w553956.w714998 h.toExt g h1
    · rw [_root_.dist_smul]; exact h2
  have w917482 : (g • z).v463997 = 0 := by rw [w058570.v050755 h.W, w058570.w882102]; exact hz
  have w867565 : w225675 (g • v) = w225675 v := by
    unfold w225675
    conv_lhs => rw [← w834850 (X := S.R.F) g]
    exact _root_.dist_smul g v 0
  have key := w704844.w245020 S hS h𝒢 (h𝒢 g y u w003997) (w328037.g g) hd hy' hz' (g • v) hv' w917482 N hN hγ
    (by rw [w052195.w960837, w052195.w960837]; exact w080981) (w073579 w163894) (w073579 w184270)
  rw [← w497732, w136935 S, w136935 S, w446982, w446982, w867565, w052195.w960837] at key
  exact key

end w920300.w379801
