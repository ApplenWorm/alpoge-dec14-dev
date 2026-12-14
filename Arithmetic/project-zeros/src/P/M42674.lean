module
public import P.M29038
public import P.M61046
public import P.M63174
public import P.M92525
public import P.M69342
public import P.M59830
public import P.M39321
public import P.M83686
public import P.M13290
public import P.M79874
public import P.M04166
public import P.M95040
public import P.M63296
public import P.M12329

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 w920300.w296662

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

namespace w134856

omit [W.IsDense] in
theorem w557952 (ι : ℕ ↪ ℕ) (m r : ℕ) :
    w369767 (fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω) := by
  have h := w536483 (p := p) (ι := ι) (1 : w234091 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
      fun ω α => w223371 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [w223371]
    rw [w151609.w981806]
  rwa [e] at h

theorem w844664 [NeZero p] {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ v383305 p) {lam : ℝ≥0} (ok : v364617 p (w868153 U) lam)
    {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
    {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) {η : w250134 p W.M}
    (hη : w365845.w752289 S ι hφ (X := X) (U := U) ξ c η) :
    w769085 S (m + 1) U (fun ω α => w223371 (m := m) ι r α ω) 0 c η := by
  obtain ⟨hcon, w423081, w254702, hfix, hpos, hneg⟩ := w365845.w238327 S ι hφ hU hUI ok hξ hX hc hη
  have hinf := w365845.w361879 S ι hφ hU hUI ok hξ hX hc hη
  have w264725 := w365845.w821050 S ι hφ hU hUI ok hξ hX hc hη
  have h0 : v617641.v749107 p (some (0 : ℤ)) = ((0 : w702044 p) : OnePoint (w702044 p)) := by
    simp [v617641.v749107, v617641.v500975, v343061]
  refine ⟨hη.w361703, hfix, hpos, hneg, w254702, fun y hy hg => ?_, fun hg => ?_, fun hf => (hinf hf).1,
    fun hf => (hinf hf).2.1, fun hf => (hinf hf).2.2.1, fun hf => (hinf hf).2.2.2, fun hi => (w264725 hi).1,
    fun hi => (w264725 hi).2⟩
  · rw [h0]
    exact hcon y hy hg
  · rw [h0]
    exact w423081 hg

end w134856

theorem w915471 (hW : w883580.w356041) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ v383305 p) {lam : ℝ≥0}
    (ok : v364617 p (w868153 U) lam) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (hn : 1 ≤ n) :
    ∃ η : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → w250134 p W.M,
      (∀ v₀ c, w228431 n c → w769085 S n U Z v₀ c (η v₀ c)) ∧
      ∀ v₀ c w641753 c', w228431 n c → w228431 n c' → w948984 p (w908345 c' U) →
        w530770 (η v₀ c) (η w641753 c') = w183652 p n (w908345 c U) (w908345 c' U) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ι⟩ : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.w308583 hU hUI ok m ι
  obtain ⟨ξ, hξ⟩ := w920300.w296662.w224895 p W D S U lam m hU hUI ok
  have hN : ∀ c : Fin (r + 1) → ℕ → ℝ≥0, ∃ η : w250134 p W.M,
      w228431 (m + 1) c → w365845.w752289 S ι hφ (X := X) (U := U) ξ c η := by
    intro c
    by_cases hc : w228431 (m + 1) c
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · obtain ⟨η, h⟩ := w359119.w745448 S ι hφ hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
      · obtain ⟨η, h⟩ := w365845.w483057 S ι hφ hr hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
    · exact ⟨w628217.w220534 _ 0, fun h => absurd h hc⟩
  choose w009972 w604525 using hN
  have hL := w134856.w557952 (p := p) ι m r
  have hG : ∀ v₀ : ℤ, ∃ g : w328301, w205776 g (fun ω α => w223371 (m := m) ι r α ω) =
      fun ω => w786356 (v₀ : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v₀ => w080701.w352282.w855205 hL (w137077.w954222 w512847 _)
  choose g hg using hG
  refine ⟨fun v₀ c => w628217.w091073 (w365845.w068121 (-(v₀ : w702044 p)))
      (w628217.hom (W.act.hom (g v₀)) (W.w610832 (g v₀) Unit) (w009972 c)), fun v₀ c hc => ?_,
    fun v₀ c w641753 c' hc hc' hi => ?_⟩
  · exact w365845.w227960 S hW hU hUI w512847 hc
      (w365845.w462831 S hU.measurableSet hUI hL (hg v₀) hc (w134856.w844664 S hU hUI ok ι hφ hξ hX hc (w604525 c hc)))
  · exact w365845.w408525 S ι hφ hU hUI ok hξ hX hc hc' hi (w604525 c hc) (w604525 c' hc') w512847 (hg v₀) (hg w641753)

end w920300.w047857
