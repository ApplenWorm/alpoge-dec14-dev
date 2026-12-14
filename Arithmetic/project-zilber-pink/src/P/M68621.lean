module
public import P.M52273
public import P.M59638
public import P.M90161
public import P.M28661
public import P.M27058
public import P.M69642
public import P.M26030
public import P.M57945
public import P.M13953
public import P.M36795
public import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

open Classical in
theorem w242183 {w809109 : ℝ} {m0 : ℕ} (hL : v602443 h w809109 m0) {Γ Δ : Type} {W₀ : w131897 → Γ} {Z : w131897 → Δ}
    (hW : Loc W₀) (w512847 : Loc Z) (w067157 : Indep W₀ Z) (ν : h.v001272) {P₁ P₂ : Finset (v921748 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : v921748 L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.v485645 p).v885041 (t p))
    (ht : ∀ p ∈ ν.supp, w521195 (t p) ∧ w950391 h (t p) ∧ v050344 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (w196744 : F'.v463997 = 0) (w829534 : w521195 F')
    (w766141 : v050344 W₀ F') {Λ : ℝ} (hΛ : w225675 F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : w748083 y) (w904691 : dist y ŷ ≤ E)
    (w634933 : w521195 ŷ) (w394973 : ŷ.v463997 = 0) (w949878 : v050344 W₀ ŷ) (hU : h.w664959 ν y ≤ U)
    (w619914 : w521195 S) (hS0 : S.v463997 = 0) (w329909 : v050344 Z S)
    (w873088 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ w748083 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ w748083 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (w169478 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.w866283 p * (h.v485645 p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.w866283 p * (a * (w530770 (ŷ ⊞₂ S) F' + w225675 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * w809109 ^ 3 * R * Real.log (100 * w809109 * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * w809109 * (E + κ) * h.w606687 ν := by
  obtain ⟨g, I₀, J₀, hIJ, w694585, w781847⟩ := w894829.w731748 w067157
  have w254702 : ∀ x : h.W.M.F, w225675 (g • x) = w225675 x := fun x => by
    unfold w225675
    conv_lhs => rw [← w834850 g]
    exact _root_.dist_smul g x 0
  have w775088 : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ w748083 (g • x) := fun hx =>
    ⟨w843088 h hx g, Ext.w152852.w590214 (w843088 h hx g).fin⟩
  have w167635 : ∀ p ∈ ν.supp, w521195 (g • t p) ∧ w950391 h (g • t p) ∧ v050344 (w205776 g W₀) (g • t p) := by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (w515599 (W := h.W) g hx).symm
  have w882816 : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp => by
    rw [hP₂ p hp, smul_comm]
  have w609979 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ w748083 S₁ ∧ dist S₁ (g • S) ≤ κ := by
    obtain ⟨S₁, h1, -, h3⟩ := w873088
    exact ⟨g • S₁, (w775088 h1).1, (w775088 h1).2, by rw [_root_.dist_smul]; exact h3⟩
  have w206081 : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ w748083 f ∧ dist f (ρ • (g • F')) ≤ κ := by
    obtain ⟨f, h1, -, h3⟩ := hFa
    exact ⟨g • f, (w775088 h1).1, (w775088 h1).2, by rw [← smul_comm, _root_.dist_smul]; exact h3⟩
  have key := w324896 h hL (hW.w205776 g) (w512847.w205776 g) (w067157.w205776 g) w694585 w781847 hIJ (w883594 h ν t g)
    hdisj hsupp (fun p => g • t p) (fun p _ => rfl) w167635 w882816 ((w099116 g F').2.trans w196744) (w829534.g g)
    (w766141.smul g) ((w254702 F').trans_le hΛ) (w775088 hy).1 (w775088 hy).2 ((_root_.dist_smul g y ŷ).trans_le w904691)
    (w634933.g g) ((w099116 g ŷ).2.trans w394973) (w949878.smul g) ((w329731 h ν t hn g hy.fin).trans_le hU)
    (w619914.g g) ((w099116 g S).2.trans hS0) (w329909.smul g) w609979 w206081 hR hB hB₁ hE hκ w169478 hρ
  have e1 : ∀ p ∈ P₁, h.w866283 p * (h.v485645 p).b (g • ŷ ⊞₂ g • S) ((w883594 h ν t g).n p) =
      h.w866283 p * (h.v485645 p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_left _ hp
    rw [← w497732]
    show _ * (h.v485645 p).b (g • (ŷ ⊞₂ S)) ((h.v485645 p).v885041 (g • t p)) = _
    rw [w571548, hn p hp']
  have e2 : ∀ p ∈ P₂, h.w866283 p * (a * (w530770 (g • ŷ ⊞₂ g • S) (g • F') + w225675 (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.w866283 p * (a * (w530770 (ŷ ⊞₂ S) F' + w225675 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← w497732, w446982, w254702]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, w180613 h ν t hn g] at key
  exact key

end w883580.Field.v690086.w456370
