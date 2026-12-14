module
public import P.M22455
public import P.M19182
public import P.M60849

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.v690086
open w357961

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w063380 {g : w566519} {Lp : ℕ} (t : v298554 g Lp) (σ : L ≃ₐ[ℚ] L) {n iA w563421 : ℕ}
    (hK : g.K ≤ 2 * Lp) (w467514 : Lp ≤ iA) (w571671 : iA ≤ w563421) (w858620 : w563421 ≤ g.K)
    (w313712 : ∀ i, iA ≤ i → i < w563421 → t.w785716 i = 1) (w579418 : ∀ i, w563421 ≤ i → t.w785716 i = 0)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : v887503 g n (t.n + 1) 1 σ (Real.exp ((Lp : ℝ) * g.η)),
      ∀ τ', (C.S (t.n + 1) τ').f = (w148808 σ (g.w368565 iA w563421) (t.w924992 iA) τ').f := by
  classical
  have hft : ∀ i, t.w785716 i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.w785716 i ≤ r := fun r => ⟨g.K, by rw [t.zero g.K le_rfl]; exact Nat.zero_le r⟩
  choose h hspec w159613 using fun r => (⟨Nat.find (hex r), Nat.find_spec (hex r),
    fun j hj => Nat.find_min (hex r) hj⟩ : ∃ m, t.w785716 m ≤ r ∧ ∀ j < m, ¬ t.w785716 j ≤ r)
  have hlt : ∀ r i, r < t.w785716 i ↔ i < h r := by
    intro r i
    constructor
    · intro hi
      by_contra hc
      have h2 := t.anti (not_lt.mp hc)
      have h3 := hspec r
      omega
    · intro hi
      have := w159613 r i hi
      omega
  have w635146 : ∀ r, (if r < t.n then min (h r) iA - (h r - Lp) else w563421 - iA) ≤ Lp := by
    intro r
    split_ifs <;> first | omega | simp_all
  refine ⟨⟨fun r τ' => ⟨fun _ => 1,
      fun i => (if τ' = 1 then (if t.n < r then (if iA ≤ i ∧ i < w563421 then 1 else 0) else 0) else 0) +
        (if τ' = σ then (if i < iA then min (t.w785716 i) r - min (t.w785716 (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else w563421 - iA,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r τ' i
    have a1 := hft i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro τ' i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro r _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.w890138.le
    exact_mod_cast w635146 r
  · intro r hr i
    have a1 := hft i
    have a2 := hft (i + Lp)
    have a3 := t.anti (Nat.le_add_right i Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have w833458 : w974472 (t.n + 1) 1 σ r = σ := by
        rw [w974472, if_neg (by omega)]
      rw [w833458]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      by_cases a : i < h r <;> by_cases b : i + Lp < h r <;>
        simp only [a, b, iff_true, iff_false, not_lt] at e1 e2 <;> split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have w833458 : w974472 (t.n + 1) 1 σ t.n = 1 := by
        rw [w974472, if_pos rfl]
      rw [w833458]
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro r hr τ' hτ
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have w833458 : w974472 (t.n + 1) 1 σ r = σ := by
        rw [w974472, if_neg (by omega)]
      rw [w833458] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have w833458 : w974472 (t.n + 1) 1 σ t.n = 1 := by
        rw [w974472, if_pos rfl]
      rw [w833458] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro τ'
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [w148808, w566519.w368565, v298554.w924992, v298554.w721853]
    split_ifs <;> first | omega | simp_all

end w883580.Field.v690086
