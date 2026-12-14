module
public import P.M61046
public import P.M42304
public import P.M37931
public import P.M54352
import P.M12329
import P.M21425

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w365845.w595896
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem w779843 : w369767 fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω := by
  have h := w536483 (ι := ι) (1 : w234091 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
      fun ω α => w223371 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [w223371]
    rw [w151609.w981806]
  rwa [e] at h

omit [NeZero p] in
private theorem w647575 {P : OnePoint (w702044 p) → Prop}
    (h : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 → P ((s : w702044 p) : OnePoint (w702044 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p))} :
    Set (OnePoint (w702044 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

private theorem w406056 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • w883580.Cone.w398937 n (w868153 U)) =
      w908345 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [w908345, w883580.Cone.w398937, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem w021815 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    w228431 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem w571300 (n : ℕ) (U : Set ℝ) :
    w768741 p (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 n (w868153 U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

private theorem w274162 {n : ℕ} {a b b' : w228079 r} (ha : w192414 n a) (hb : w192414 n b)
    (hb' : w192414 n b') : w183652 p n (b + b') a = w183652 p n b a + w183652 p n b' a := by
  unfold w183652
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => w883580.w492283 (hb i) (hb' i) (ha i)

theorem w175322 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    {η : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ c η) :
    ∀ y, w228431 (m + 1) y → w118923 p (w868153 U) (w908345 y U) →
      w183652 p (m + 1) (w908345 y U) (w908345 c U) ≤
        w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) (w085783 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) 0) η := by
  classical
  intro y hy hgy
  have w512847 : w369767 fun ω (α : Fin (r + 1)) => w223371 (p := p) (m := m) ι r α ω := w779843 ι
  have w262958 : MeasurableSet U := hU.measurableSet
  have hk : w228431 (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := w021815 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have w941877 : (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) = w908345 (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U := w406056 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hy2 : w228431 (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := by
    refine ⟨fun i => (hy.1 i).add (hk.1 i), fun i j hj => ?_⟩
    simp [hy.2 i j hj, not_lt.2 hj]
  have hsum : w908345 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U = (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) := by
    rw [w941877]
    funext i j μ
    simp only [w908345, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [add_mul]
  have w083031 : w192414 (m + 1) (w908345 y U) := w925054.w786595 hy w262958 hUI
  have w236722 : w192414 (m + 1) (w908345 c U) := w925054.w786595 hc w262958 hUI
  have hTi : w192414 (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) := by
    rw [w941877]
    exact w925054.w786595 hk w262958 hUI
  have hTs : w192414 (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) := by
    rw [← hsum]
    exact w925054.w786595 hy2 w262958 hUI
  have w052073 : w768741 p (w908345 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U) := by
    intro i j μ hμ
    have hg := hgy i j μ hμ
    simp only [w908345, Pi.smul_apply, smul_eq_mul] at hg ⊢
    split_ifs with hj
    · rw [← NNReal.coe_le_coe] at hg ⊢
      push_cast [Fin.coe_castSucc, Fin.val_succ] at hg ⊢
      nlinarith [hg]
    · simp [hy.2 _ j (not_lt.1 hj)]
  have w698157 : w768741 p (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) := by
    rw [← hsum]
    exact w052073
  have w109373 : w085783 S (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (fun ω α => w223371 (m := m) ι r α ω) 0 =
      w085783 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) 0 ⊞₂ w085783 S (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0 :=
    w758648 S w083031 hTi w512847 (some 0)
  have w517582 := (w136110 S ι hφ (r := r) hU hUI ok hX).1
  have w028350 := w381245.w986498 S ι hφ hU hUI ok hX hy
  have w597482 : (w225003 hφ (X := X) r).up ⊞₂ w085783 S (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (fun ω α => w223371 (m := m) ι r α ω) 0 =
      w085783 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) 0 := by
    have hcan := (w225003 hφ (X := X) r).w224517.symm.w527326 w028350.symm
    rw [w109373, ← w517582, w661912]
    exact hcan
  have w324701 : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 →
      w530770 (w085783 S (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (fun ω α => w223371 (m := m) ι r α ω) 0) (η.v892529 ((s : w702044 p) : OnePoint (w702044 p))) =
        w183652 p (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (w908345 c U) := by
    intro s hs
    rw [hη.fib s hs, ← hsum]
    exact w040211.w862686 S hU hUI ok hξ hc hy2 w052073 w512847
      (s.isUnit.map (WittVector.teichmuller p)) 0
  have hlim := w628217.w784594 (w628217.w220534 _ (w085783 S (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (fun ω α => w223371 (m := m) ι r α ω) 0)) η
  simp only [w628217.w714518] at hlim
  have w000881 : ∀ᶠ t in Filter.cofinite,
      w530770 (w085783 S (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (fun ω α => w223371 (m := m) ι r α ω) 0) (η.v892529 t) = w183652 p (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (w908345 c U) :=
    w647575 w324701
  have w786343 : w530770 (w628217.w220534 _ (w085783 S (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (fun ω α => w223371 (m := m) ι r α ω) 0)) η = w183652 p (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (w908345 c U) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (w000881.mono fun s h => h.symm))
  have hdn : w530770 (w225003 hφ (X := X) r).w807418 (w229661 (U := U) (m := m) S ι c) = w183652 p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) (w908345 c U) := by
    rw [w517582, w229661, ← w294078 S hTi (w571300 (m + 1) U) w512847 1]
    exact w157749 S hTi w236722 w512847 (some 1)
  have w259753 := w274162 (p := p) w236722 w083031 hTi
  have w046396 := w628217.w935685 η ((0 : w702044 p) : OnePoint (w702044 p)) (w225003 hφ (X := X) r).up
    (w085783 S (m + 1) (w908345 y U + (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U))) (fun ω α => w223371 (m := m) ι r α ω) 0)
  rw [w597482, hη.w175322, w786343, hdn, w259753] at w046396
  linarith

end w920300.w047857.w365845.w595896
