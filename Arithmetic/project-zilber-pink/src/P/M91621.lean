module
public import P.M95603

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w883580.w768344
open w357961 w357961.w080701 w357961.w080701.w063112

def w990048 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : w131897 → ZMod r) (F : w131897 → Γ) : w131897 → Γ :=
  fun ω => if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

theorem w762365 {r : ℕ} {Γ : Type} {s u : ℕ} {ψ : ℕ → Γ} {X : w131897 → ZMod r} {F : w131897 → Γ} {ω : w131897}
    (h : (X ω).val < s * u) : w990048 s u ψ X F ω = ψ ((X ω).val % s) := by
  simp [w990048, h]

theorem w384650 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) {X : w131897 → ZMod r} {F : w131897 → Γ}
    {I J : Finset v642603} (hX : DependsOn X (I : Set v642603)) (hF : DependsOn F (J : Set v642603)) :
    DependsOn (w990048 s u ψ X F) ((I ∪ J : Finset v642603) : Set v642603) := by
  intro x y h
  have hx : X x = X y := hX fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
  have hf : F x = F y := hF fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
  simp only [w990048, hx, hf]

theorem w751670 {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ] (hs : Fintype.card Γ = s)
    (w905690 : s * u ≤ r) {ψ : ℕ → Γ} (hψ : ∀ c, ∃ v, v < s ∧ ψ v = c ∧ ∀ v', v' < s → ψ v' = c → v' = v)
    {X : w131897 → ZMod r} {F : w131897 → Γ} (hX : w369767 X) (hF : w369767 F) (w983376 : Indep X F) :
    w369767 (w990048 s u ψ X F) := by
  have hloc : Loc (v908891 X F) := hX.1.v908891 hF.1
  have hs0 : 0 < s := by
    obtain ⟨v, w573381, _⟩ := hψ (F (fun _ => 0))
    omega
  refine ⟨hloc.w966344 fun ω ω' h => ?_, fun c => ?_⟩
  · simp only [v908891, Prod.mk.injEq] at h
    simp only [w990048, h.1, h.2]
  obtain ⟨v₀, hv₀, w939345, huniq⟩ := hψ c
  have hB : Loc fun ω => s * u ≤ (X ω).val ∧ F ω = c :=
    hloc.w966344 fun ω ω' h => by simp only [v908891, Prod.mk.injEq] at h; simp only [h.1, h.2]
  have hsplit : v780494 (fun ω => w990048 s u ψ X F ω = c) =
      v780494 (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) +
        v780494 (fun ω => s * u ≤ (X ω).val ∧ F ω = c) := by
    rw [← w847696 hB fun ω h h' => by omega]
    apply w262259
    intro ω
    simp only [w990048]
    split_ifs with h
    · constructor
      · intro e
        exact Or.inl ⟨h, huniq _ (Nat.mod_lt _ hs0) e⟩
      · rintro (⟨_, e⟩ | ⟨h', _⟩)
        · rw [e, w939345]
        · omega
    · constructor
      · intro e
        exact Or.inr ⟨by omega, e⟩
      · rintro (⟨h', _⟩ | ⟨_, e⟩)
        · exact absurd h' h
        · exact e
  have h1 : v780494 (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) = u / r := by
    rw [w832242 hX (fun v => v < s * u ∧ v % s = v₀)]
    congr 2
    rw [show (Finset.range r).filter (fun v => v < s * u ∧ v % s = v₀) =
        (Finset.range (s * u)).filter (fun v => v % s = v₀) by ext v; simp; omega]
    exact w963146 hv₀
  have h2 : v780494 (fun ω => s * u ≤ (X ω).val ∧ F ω = c) = ((r - s * u : ℕ) : ℝ) / r * (1 / s) := by
    rw [w880111 w983376 (fun x => s * u ≤ x.val) (· = c), w647084 hX w905690, hF.2 c, hs]
  rw [hsplit, h1, h2, hs, Nat.cast_sub w905690]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  field_simp
  push_cast
  ring

end w883580.w768344
