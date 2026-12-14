module

public import P.M41141
public import P.M80661
import P.M80052
import P.M01645
import P.M90789
public import P.M98154
public import P.M42432
public import P.M43049
public import P.M21123

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem w024942 {n : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0) (hg : ∀ k ∈ s, w883580.w849085 n (g k)) :
    w883580.w849085 n (fun j μ => s.sup fun k => g k j μ) := by
  classical
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · have e : (fun μ => s.sup fun k => g k j μ) = s.sup (fun k => g k j) := by
      funext μ
      exact (Finset.sup_apply s (fun k => g k j) μ).symm
    show Measurable (fun μ => s.sup fun k => g k j μ)
    rw [e]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sup_empty]
      exact measurable_const
    · rw [← Finset.sup'_eq_sup hs]
      exact Finset.measurable_sup' hs fun k hk => (hg k hk).1 j
  · let B : ℕ → ℝ≥0 := fun k => if h : k ∈ s then (hg k h).2.1.choose else 0
    refine ⟨s.sup B, fun j μ => Finset.sup_le fun k hk => ?_⟩
    have hB : g k j μ ≤ B k := by
      simp only [B, dif_pos hk]
      exact (hg k hk).2.1.choose_spec j μ
    exact hB.trans (Finset.le_sup hk)
  · exact Finset.sup_mono_fun fun k hk => (hg k hk).2.2.1 j μ
  · show (fun μ => s.sup fun k => g k j μ) = 0
    funext μ
    refine le_antisymm (Finset.sup_le fun k hk => ?_) zero_le
    rw [(hg k hk).2.2.2 j hj]

theorem w510778 (hf : w533285 p n ϖ f) : w192414 n (w313887 r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold w313887
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold w313887
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold w313887
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem w538664 : w948984 p (w313887 r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold w313887
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold w313887
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem w803240 {a : w228079 m} (ha : w192414 n a) : w192414 n (w687120 r k a) := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m
  · have e : w687120 r k a i = a ⟨(i : ℕ) - k, by omega⟩ := by
      funext j μ
      simp only [w687120, dif_pos h]
    rw [e]
    exact ha _
  · have e : w687120 r k a i = fun _ _ => 0 := by
      funext j μ
      simp only [w687120, dif_neg h]
    rw [e]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w801971 (hf : w533285 p n ϖ f) : w192414 n (w208470 r k f) := by
  intro i
  exact w024942 (Finset.range (k + 1)) (fun k' => w687120 r k' (w313887 r (r - k') k' f) i)
    fun k' _ => w803240 (w510778 hf) i

theorem w813479 (hf : w533285 p n ϖ f) : w192414 n (w229600 r f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((6 * r : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if j < t then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - t) : ℕ) : ℝ≥0) else 0)).comp
        hf.measurable
  · unfold w229600
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold w229600
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold w229600
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem w556301 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : w533285 p n ϖ f)
    (w062960 : m + k = r) {Z : w131897 → Fin (m + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    w183652 p n (w313887 r m k f) (w313887 r m k f) ≤ w530770 (v475459 S n ϖ m k f Z) (w085783 S n (w313887 r m k f) Z 0) :=
  w983857.w556301 S hW hp hn hϖ hf w062960 w512847

theorem w894252 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : w533285 p n ϖ f)
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    w530770 (v475459 S n ϖ r 0 f Z) (w851296 W Z) = 5 * r * (r + 1) * w883580.Cone.v296260 p n (v777704 f) :=
  w618502.w894252 S hW hp hn hϖ hf w512847

theorem w845786 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : w533285 p n ϖ f) :
    Eqv (v475459 S n ϖ m k f) :=
  w618502.w845786 S hW hp hn hϖ hf

theorem w577208 (hW : w883580.w356041) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : w533285 p n ϖ f) :
    w838105 0 (v475459 S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • w851296 W Z :=
  w618502.w577208 S hW hp hn hϖ hf

theorem w216873 (hf : w533285 p n ϖ f) : w790473 p n (w229600 r f) = 5 * r * (r + 1) * w883580.Cone.v296260 p n (v777704 f) :=
  w321098.w216873 hf

theorem w573327 (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) : w208470 r r f i j μ = w229600 r f i j μ := by
  have hi := i.isLt
  have key : ∀ k' ∈ Finset.range (r + 1), w687120 r k' (w313887 r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0 := by
    intro k' hk'
    rw [Finset.mem_range] at hk'
    unfold w687120 w313887
    by_cases h1 : k' ≤ (i : ℕ)
    · rw [dif_pos ⟨h1, by omega⟩]
      simp only [h1, true_and, Fin.val_mk]
      split_ifs with h2
      · norm_cast
        omega
      · rfl
    · rw [dif_neg (by omega)]
      simp [h1]
  unfold w208470
  rw [Finset.sup_congr rfl key]
  by_cases hj : j < f μ
  · apply le_antisymm
    · apply Finset.sup_le
      intro k' _
      split_ifs with h
      · unfold w229600
        rw [if_pos hj]
        exact_mod_cast (by omega)
      · exact zero_le
    · have hmem : (i : ℕ) + j + 1 - f μ ∈ Finset.range (r + 1) := by
        rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup (f := fun k' => if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then
        ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0) hmem)
      rw [if_pos ⟨by omega, by omega⟩]
      unfold w229600
      rw [if_pos hj]
      exact_mod_cast (by omega)
  · unfold w229600
    rw [if_neg hj]
    exact le_antisymm (Finset.sup_le fun k' _ => by rw [if_neg (by omega)]) zero_le

theorem w887146 (hf : w533285 p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ v383305 p, w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        w208470 r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ v383305 p, min (w208470 r k f i j μ) (c i μ) ≤
        min (w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) :=
  w784944.w887146 hf hk

end w920300.v795985
