module

public import P.M63071
public import P.M05345
public import P.M66666
public import P.M21336
public import P.M56625
public import P.M01560
public import P.M17403
public import P.M99832
public import P.M58953

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w480042 {w : w883580.w178017} {sc : w816080} {g : w566519} {κ m k d Q q' i₀ kl w202795 : ℕ} [NeZero Q]
    [NeZero q'] (w453312 : k + (d + 1) = m) (hmn : m ≤ sc.n) (hK : i₀ + w202795 ≤ g.K) (hT : w648824.w841544 sc)
    (w080981 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (w034466 : w332475 w sc g i₀ kl w202795 m Q) (hsq : w332475 w sc g i₀ kl w202795 m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (ζ₁ : ∀ α : w536022 κ m, w551197 w sc Q (w958551 g i₀ kl w202795 m d α.2))
    (ζ₂ : ∀ β : w536022 κ k, w551197 w sc q' (w437361 g i₀ kl w202795 β))
    (ζ : ∀ α : w536022 κ m, w551197 w sc Q (w958551 g i₀ kl w202795 m (d + 1) α.2))
    (h₁ : ∀ α, w648824.w464626 (ζ₁ α)) (h₂ : ∀ β, w648824.w464626 (ζ₂ β)) (h : ∀ α, w648824.w464626 (ζ α)) :
    v477383.w623087 (w213313 (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ₁ α).tow889322))
        (v477383.add (w889322.w780036 ((m - k : ℕ) : ℝ≥0)) (w889322.smul ((4 * m + k : ℕ) : ℝ≥0) (w889322.v361912 fun β => (ζ₂ β).tow889322))))
      (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))
      (5 * m * (w648824.v670591 sc 6 * √((κ * (m + 1) : ℕ) : ℝ))) := by
  have w815056 : k ≤ m := by omega
  obtain ⟨w585435, ha, hb⟩ := w398332.w868868 w453312
  obtain ⟨w775733, w251178, he0⟩ := w398332.w544415 hT
  have key := w398332.w644079 (w := w) (Q := Q) (q' := q') w815056 (5 * m : ℝ≥0)
    ((m - k : ℕ) : ℝ≥0) ((4 * m + k : ℕ) : ℝ≥0) (w559094 m k) (1 - w559094 m k) ha hb
    (F := fun α => (ζ₁ α).tow889322) (H := fun α => (ζ α).tow889322) (G := fun β => (ζ₂ β).tow889322)
    (e := fun _ => w648824.v670591 sc 6) (fun _ => he0) ?_ ?_
  · intro X hX
    refine le_trans (key X hX) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (w536022 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
      simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [hc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he0]
    push_cast
    ring
  · intro β Z X' w437781
    have w908846 : ((w398332.up w815056 β).2 : ℕ) ≤ k := Nat.le_of_lt_succ β.2.isLt
    obtain ⟨hs1, w344415, hle, hbase, w313712⟩ := w606187 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) w453312 w908846
    obtain ⟨w199431, w163874, w371273, w686547⟩ := w398332.w149304 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795)
      (n := sc.n) hK hmn w453312 w908846
    obtain ⟨w499060, htS, w936026⟩ := w036835 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) hK (n := sc.n) (k := k)
      (row := (w398332.up w815056 β).2) (by omega)
    obtain ⟨w340073, w266924, w766883⟩ := w036835 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) hK (n := sc.n) (k := m)
      (row := (w398332.up w815056 β).2) hmn
    obtain ⟨-, -, w551013⟩ := w002319 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) hK hmn d (w398332.up w815056 β).2
    have htop : ∀ j μ, w570461 m k (w958551 g i₀ kl w202795 m d) (w398332.up w815056 β).2 j μ +
        (1 - w559094 m k) * w847949 (w958551 g i₀ kl w202795 m d) (w398332.up w815056 β).2 j μ ≤
        w298231 g i₀ kl w202795 m (w398332.up w815056 β).2 j μ := fun j μ => by
      have h := w551013 j μ
      rw [hs1] at h
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have w011961 : ∀ j μ, w847949 (w958551 g i₀ kl w202795 m d) (w398332.up w815056 β).2 j μ = 0 ∨
        w847949 (w958551 g i₀ kl w202795 m d) (w398332.up w815056 β).2 j μ = 1 := fun j μ => by
      unfold w847949
      split_ifs <;> simp
    have gen : ∀ (a₁ a₀ : ℕ → ℝ → ℝ≥0), a₁ = w958551 g i₀ kl w202795 m d (w398332.up w815056 β).2 →
        a₀ = w958551 g i₀ kl w202795 m (d + 1) (w398332.up w815056 β).2 →
        ∀ (z₁ : w551197 w sc Q a₁) (z : w551197 w sc Q a₀), w648824.w464626 z₁ → w648824.w464626 z →
        dist (w831599 Z ((z₁.Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ (1 - w559094 m k) • (ζ₂ β).Y X') ⊞₂
          w559094 m k • w851296 w.A.tow058570 X')) (z.Y Z) ≤ w648824.v670591 sc 5 := by
      intro a₁ a₀ h1 h0 z₁ z hz₁ hz
      rw [hs1] at h1
      rw [w344415] at h0
      subst h1 h0
      exact v193216.w523470.w342253 w585435 hT w080981 ⟨w199431, w499060, w163874, w340073⟩ ⟨w371273, htS, w686547, w266924⟩ w936026 w011961
        w766883 hle hbase w313712 htop (w398332.w202314 hmn hK w034466 hsq _) hq hQ hz₁ (h₂ β) hz w437781
    exact le_trans (gen _ _ rfl rfl (ζ₁ _) (ζ _) (h₁ _) (h _)) w775733
  · intro α hα X hX
    exact le_trans (w398332.w338688 hT w080981 hmn hK w034466 hQ d α.2 rfl
      (w595808 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) w453312 hα) (ζ₁ α) (ζ α) X hX) w251178

end w920300.v193216.w058697
