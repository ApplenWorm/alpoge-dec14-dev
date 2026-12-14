module
public import P.M61046
public import P.M28524
public import P.M42304
public import P.M56411
public import P.M06778
public import P.M31885
public import P.M63025
public import P.M50574

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem w636958 : w369767 (fun ω α => w223371 (p := p) (m := m) ι r α ω) := by
  have h := w536483 (p := p) (m := m) (ι := ι) (1 : w234091 p m) (r + 1)
  simpa [w223371, w080701.v099498] using h

private theorem w068519 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • w883580.Cone.w398937 n (w868153 U)) =
      w908345 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [w908345, w883580.Cone.w398937, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem w383242 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    w228431 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem w663626 (n : ℕ) (U : Set ℝ) :
    w768741 p (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 n (w868153 U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

theorem w361879 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    {η : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ c η) (hfc : w518834 p (w908345 c U)) :
    η.v201174 ≤ w852782 p (m + 1) (w908345 c U) ∧
    (∀ x : ℝ≥0, x ≤ 1 → x * w183652 p (m + 1) (v993865 r (m + 1) (w868153 U)) (w908345 c U) ≤
      w628217.v748064 OnePoint.infty (x • w541456 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω)) η) ∧
    (∀ y, w228431 (m + 1) y → w518834 p (w908345 y U) → w118923 p (w868153 U) (w908345 y U) →
      w183652 p (m + 1) (w908345 y U) (w908345 c U) ≤ w628217.v748064 OnePoint.infty (w541456 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω)) η) ∧
    ∀ y, w228431 (m + 1) y → w518834 p (w908345 y U) → ∀ v : v617641,
      w530770 (w628217.w220534 _ (w497057 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) v)) η = w362081 p (m + 1) (w908345 y U) (w908345 c U) := by
  classical
  have w512847 : w369767 (fun ω α => w223371 (p := p) (m := m) ι r α ω) := w636958 ι
  have w262958 : MeasurableSet U := hU.measurableSet
  have ha : w192414 (m + 1) (w908345 c U) := w925054.w786595 hc w262958 hUI
  have w822694 : w192414 (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) := by
    rw [w068519 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U]
    exact w925054.w786595 (w383242 _ _) w262958 hUI
  have hdn : w530770 (w225003 hφ (X := X) r).w807418 (w229661 (U := U) (m := m) S ι c) =
      w183652 p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) (w908345 c U) := by
    rw [(w136110 S ι hφ hU hUI ok hX).1, w229661, ← w294078 S w822694 (w663626 (m + 1) U) w512847 1]
    exact w157749 S w822694 ha w512847 (some 1)
  have w974735 := w644876.w956444 S ι hφ hU hUI ok hX hc hfc
  have w795580 := w644876.w066037 (r := r) w262958 hUI hc
  refine ⟨?_, ?_, w644876.w339652 S ι hφ hU hUI ok hξ hX hc hη hfc, ?_⟩
  · have := hη.dg
    linarith
  · intro x hx
    have hcon : w628217.v748064 OnePoint.infty (w541456 S (m + 1) (v993865 r (m + 1) (w868153 U))
        (fun ω α => w223371 (m := m) ι r α ω)) η = w183652 p (m + 1) (v993865 r (m + 1) (w868153 U)) (w908345 c U) := by
      rw [← (w136110 S ι hφ hU hUI ok hX).2, hη.w171322, w974735, neg_neg]
    have h1 := w628217.w508263 η OnePoint.infty 0 (w541456 S (m + 1) (v993865 r (m + 1) (w868153 U))
      (fun ω α => w223371 (m := m) ι r α ω)) (x : ℝ) ⟨x.2, by exact_mod_cast hx⟩
    dsimp only at h1
    rw [w628217.w831344, w357961.w903466.w539883.w976422 _ hx, hcon] at h1
    simpa using h1
  · intro y hy hfy v
    haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
    have key : ∀ t : w702044 p, t ≠ 0 → t ≠ 1 → t ≠ ((v.getD 0 : ℤ) : w702044 p) →
        w530770 (w497057 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) v) (η.v892529 (t : OnePoint (w702044 p))) =
          w362081 p (m + 1) (w908345 y U) (w908345 c U) := by
      intro t w846707 w038255 htv
      have hf := hη.fib (Units.mk0 t w846707) (by simpa using w038255)
      simp only [Units.val_mk0] at hf
      rw [hf]
      cases v with
      | none => exact w644876.w999815 (Z := w223371 (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy w512847 _
      | some k =>
        simp only [Option.getD_some] at htv
        refine w307697 (Z := w223371 (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy w512847 ?_
        apply WittVector.isUnit_of_coeff_zero_ne_zero
        have h0 : (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (w702044 p))).coeff 0 = t - (k : w702044 p) := by
          change WittVector.constantCoeff (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (w702044 p))) = _
          rw [map_sub, map_intCast]
          change (WittVector.teichmuller p t).coeff 0 - _ = _
          rw [WittVector.teichmuller_coeff_zero]
        rw [h0]
        exact sub_ne_zero.2 htv
    have hfin : ({OnePoint.infty, ((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p)),
        (((v.getD 0 : ℤ) : w702044 p) : OnePoint (w702044 p))} : Set (OnePoint (w702044 p))).Finite := by
      simp
    have w000881 : ∀ᶠ s in cofinite,
        w530770 (w497057 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) v) (η.v892529 s) =
          w362081 p (m + 1) (w908345 y U) (w908345 c U) := by
      refine Filter.eventually_cofinite.2 (hfin.subset ?_)
      intro s hs
      induction s using OnePoint.rec with
      | infty => simp
      | coe t =>
        by_contra hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
          OnePoint.coe_injective.eq_iff, not_or] at hF
        exact hs (key t hF.1 hF.2.1 hF.2.2)
    have hlim := w628217.w784594 (w628217.w220534 _ (w497057 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) v)) η
    simp only [w628217.w714518] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (w000881.mono fun s h => h.symm))

end w920300.w047857.w365845
