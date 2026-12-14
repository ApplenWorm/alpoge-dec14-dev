module
public import P.M27275
public import P.M05742
public import P.M44948
public import P.M13273
public import P.M94857
public import P.M12329
public import P.M75375
public import P.M10674
public import P.M82133
public import P.M33825
public import P.M81277
public import P.M75316

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace w920300.w047857.w515101
open w357961 w357961.w080701 w357961.w560388 w903466

variable {p m : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem w103036 (v : w617383 p m) : w357961.w560388.v642264 v (m + 1) = v657442 v := by
  unfold w357961.w560388.v642264
  simp

omit [Fact p.Prime] in
theorem w232462 (v : w617383 p m) : w357961.w560388.v642264 v 0 = ⊥ := by
  unfold w357961.w560388.v642264
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

omit [Fact p.Prime] in
theorem w184679 (l : ℕ) : v265048 (1 : w234091 p m) (v657442 (v663444 l : w617383 p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold v930599
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [w151609.w981806, w103036]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, w151609.w981806, w103036]
    · simp [h, w232462]

theorem w502178 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : w786356 (0 : R) Z = Z := by
  funext i
  simp only [w786356, w846005, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem w935995 {X : Type*} [MetricSpace X] [w903466 X] (z : X) : w530770 z (0 : X) = 0 := by
  simp [w530770, w225675]

theorem v523829 {r : ℕ} (b : Fin (r + 1) → ℕ) (l : ℕ) :
    (∑ i : Fin (r + 1), Finsupp.single (i : ℕ) (b i : ℤ)) l =
      ∑ i : Fin (r + 1), if (i : ℕ) = l then (b i : ℤ) else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem w297091 {R : Type} [CommRing R] {M N : w322504.{0} R} (φ : M.tov747052.Hom N.tov747052)
    (h : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) {σ : Type} (s : Finset σ)
    (u : σ → M.F) : w322504.w842033 φ h (w381257 s u) = w381257 s fun l => w322504.w842033 φ h (u l) := by
  unfold w381257
  induction s.toList with
  | nil => simp [w322504.w608777]
  | cons l L ih => simp [w322504.w127528, ih]

end w920300.w047857.w515101

namespace w920300.w047857.w508392
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

theorem w163965 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (b : Fin (r + 1) → ℕ) :
    w085783 S (m + 1) (fun i => b i • w883580.Cone.w398937 (m + 1) (w868153 U)) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 0 =
      w322504.w842033 φ (hφ Unit) (X.v945348 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ))).up := by
  classical
  have hpf : w727035 p (w868153 U) := ok.pf
  have w209780 := S.w720872 ok (ι := ι) (1 : w234091 p m)
  have hmem : ∀ (c : ℝ≥0) (l : ℕ), c • S.w966821 (w868153 U) lam ι (v657442 (v663444 l : w617383 p m)) ∈
      {y | Cone (S.w966821 (w868153 U) lam ι '' {N | v265048 (1 : w234091 p m) N}) y} := fun c l =>
    Cone.smul c (Cone.gen ⟨_, w515101.w184679 l, rfl⟩)
  have w150941 : ∀ α : Fin (r + 1), w883580.w255659 S (m + 1) (b α • w883580.Cone.w398937 (m + 1) (w868153 U))
      (fun ω => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) = ((b α : ℕ) : ℝ≥0) • S.w966821 (w868153 U) lam ι (v657442 (v663444 (α : ℕ) : w617383 p m)) := by
    intro α
    have hE : w369767 (fun ω => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) := w575947
    have htop : S.G (w883580.v036057 p ((b α • w883580.Cone.w398937 (m + 1) (w868153 U)) m -
        (b α • w883580.Cone.w398937 (m + 1) (w868153 U)) (m + 1))) (m + 1) (m + 1) (fun ω => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) =
        ((b α : ℕ) : ℝ≥0) • S.w966821 (w868153 U) lam ι (v657442 (v663444 (α : ℕ) : w617383 p m)) := by
      have e1 : w883580.v036057 p ((b α • w883580.Cone.w398937 (m + 1) (w868153 U)) m -
          (b α • w883580.Cone.w398937 (m + 1) (w868153 U)) (m + 1)) = ((b α : ℕ) : ℝ≥0) • w868153 U := by
        funext μ
        by_cases hμ : μ ∈ U
        · simp [w883580.v036057, w883580.Cone.w398937, Set.indicator_of_mem (hUI hμ), nsmul_eq_mul]
        · have h0 : w868153 U μ = 0 := Set.indicator_of_notMem hμ _
          simp [w883580.v036057, w883580.Cone.w398937, Set.indicator_apply, h0]
      rw [e1, S.w501587 hpf _ le_rfl hE, ← S.w930692 hpf w884232 le_rfl, w515101.w103036,
        S.w530185 (Submodule.fg_span_singleton _)]
    unfold w883580.w255659
    rw [w209780.w191323 (a := m) (Finset.self_mem_range_succ m) (by rw [htop]; exact hmem _ _)
      (fun j hj hjm => ?_)]
    · exact htop
    · have hj' : j < m := by
        have := Finset.mem_range.1 hj
        omega
      have e0 : w883580.v036057 p ((b α • w883580.Cone.w398937 (m + 1) (w868153 U)) j -
          (b α • w883580.Cone.w398937 (m + 1) (w868153 U)) (j + 1)) = (0 : ℝ≥0) • w868153 U := by
        funext μ
        simp [w883580.v036057, w883580.Cone.w398937, hj', hj'.le, show j + 1 < m + 1 by omega]
      rw [e0, S.w501587 hpf _ (by omega) hE, w903466.zero_smul']
  have hL : w085783 S (m + 1) (fun i => b i • w883580.Cone.w398937 (m + 1) (w868153 U))
      (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 0 =
      w381257 Finset.univ fun α : Fin (r + 1) => ((b α : ℕ) : ℝ≥0) • S.w966821 (w868153 U) lam ι (v657442 (v663444 (α : ℕ) : w617383 p m)) := by
    unfold w085783 w883580.Cone.v896483
    simp only [Int.cast_zero, w515101.w502178]
    exact congrArg _ (funext w150941)
  set k : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ) with w082246
  have hk : ∀ l, 0 ≤ k l := by
    intro l
    rw [w082246, w515101.v523829]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR : w322504.w842033 φ (hφ Unit) (X.v945348 k).up =
      w381257 k.support fun l => ((k l).toNat : ℝ≥0) • S.w966821 (w868153 U) lam ι (v657442 (v663444 l : w617383 p m)) := by
    rw [w066176 X hk, w515101.w297091]
    refine w660159 fun l _ => ?_
    rw [w322504.w919229, hX _ (Or.inl (Submodule.fg_span_singleton _))]
  rw [hL, hR]
  refine w209780.ext (w209780.w298875 fun α _ => hmem _ _) (w209780.w298875 fun l _ => hmem _ _) fun z hz => ?_
  rw [w209780.w667358 hz fun α _ => hmem _ _, w209780.w667358 hz fun l _ => hmem _ _]
  have hkv : ∀ l, k l = if h : l < r + 1 then (b ⟨l, h⟩ : ℤ) else 0 := by
    intro l
    rw [w082246, w515101.v523829]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e
        exact hi (Fin.ext e)
      · simp
    · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hsub : k.support ⊆ Finset.range (r + 1) := by
    intro l hl
    rw [Finsupp.mem_support_iff, hkv] at hl
    rw [Finset.mem_range]
    by_contra h
    exact hl (dif_neg h)
  rw [Finset.sum_subset hsub ?_, Finset.sum_range]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [hkv, dif_pos α.isLt]
    simp
  · intro l _ hl
    rw [Finsupp.notMem_support_iff.1 hl]
    simp [w903466.zero_smul', w515101.w935995]

end w920300.w047857.w508392
