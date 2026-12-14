module

public import P.M61046
public import P.M14801
public import P.M18713
public import P.M37931
public import P.M42304
public import P.M17602

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w644876.w439725.w418820
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w365845

namespace w650556

section w775258

variable {p : ℕ} [Fact p.Prime]

private theorem w618279 {M : w322504.{0} (w702044 p)} (N : w816164 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.w746031 (u α)) : N.w746031 (w381257 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.w746031 (u α)) → N.w746031 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.w224517.w426290 N.w224517.w472739 0
    | cons a l ih =>
      intro hl
      exact N.w224517.w867545 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem w922720 {Ω M : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom M.tov747052} (hφ : w322504.w289513 φ)
    {σ : Type} (s : Finset σ) (u : σ → Ω.F) :
    w322504.w842033 φ (hφ Unit) (w381257 s u) = w381257 s fun i => w322504.w842033 φ (hφ Unit) (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp [w322504.w608777]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, w322504.w127528, ih]

private theorem w690234 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : w131897) :
    w080701.v489398 q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * w080701.v489398 q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w080701.v489398]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, w080701.w964112, w080701.w246463]
    simp only [ih]

private def w150298 (p r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) : w617383 p m :=
  ∑ l : Fin (r + 1), w846005 r s α l • (v663444 (l : ℕ) : w617383 p m)

private theorem w592281 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    w150298 p r m s α (α : ℕ) = 1 := by
  unfold w150298
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [w846005, v663444]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [v663444, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem w187821 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    w820074 (w150298 p r m s α) := by
  rw [w201716]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [w135277, Finsupp.mapRange_apply, w592281, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [w117678] at h1

private theorem w153543 (ι : ℕ ↪ ℕ) (r m : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m) ω) α) =
      w357546 ι (w150298 p r m (v : ZMod (p ^ (m + 1))) α) := by
  funext ω
  simp only [w357546, w150298, w690234, w786356, Matrix.mulVec, dotProduct]

private theorem w922041 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ v383305 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    w883580.v036057 p (w908345 c U α j - w908345 c U α (j + 1)) = (c α j - c α (j + 1)) • w868153 U := by
  funext μ
  simp only [w883580.v036057, w908345, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [w357961.w560388.w868153, hμ]

private def w147896 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem w259332 (r : ℕ) (l : Fin (r + 1)) : w147896 r (l : ℕ) = r := by
  unfold w147896
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem w993384 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    w150298 p r m s α ∈ w796965 p m (w147896 r) (r : ℤ) := by
  unfold w150298 w796965
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (w259332 r l)

private theorem w815622 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) (i : ℕ) :
    w735106 (w147896 r) (v642264 (w150298 p r m s α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => v642264 (w150298 p r m s α) i ⊓ w796965 p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (w993384 r m s α)))

theorem w582252 {R : Type*} [CommRing R] (r : ℕ) : w846005 r (0 : R) = 1 := by
  ext i l
  simp only [w846005, Matrix.one_apply]
  by_cases h : i = l
  · subst h
    simp
  · rw [if_neg h]
    have w713276 : (i : ℕ) ≠ l := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne w713276 with hl | hl
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hl), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simp

theorem w109106 {W : w630197 p} {D : v873289 W} (S : w911996 D) {r n : ℕ} (a : w228079 r)
    (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) : w085783 S n a Z 0 = w883580.Cone.v896483 S n a Z := by
  simp only [w085783, w786356, Int.cast_zero, w582252, Matrix.one_mulVec]

theorem w965094 {W : w630197 p} {D : v873289 W} (S : w911996 D) {r n : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0)
    (U : Set ℝ) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) :
    w541456 S n (w908345 y U) Z = w085783 S n (w908345 (fun i => y (Fin.rev i)) U) Z 0 := by
  rw [w109106]
  rfl

end w775258

theorem w068519 {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • w883580.Cone.w398937 n (w868153 U)) =
      w908345 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [w908345, w883580.Cone.w398937, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem w383242 {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) :
    w228431 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem w623839 {r n : ℕ} {c d : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 n c) (hd : w228431 n d) :
    w228431 n (c + d) :=
  ⟨fun i => (hc.1 i).add (hd.1 i), fun i j hj => by simp [hc.2 i j hj, hd.2 i j hj]⟩

theorem w065782 {r : ℕ} (c d : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : w908345 (c + d) U = w908345 c U + w908345 d U := by
  funext i j
  simp [w908345, add_smul]

theorem w097333 {r : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    w908345 (fun i j => if j < n then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U +
             (w908345 y U + w908345 (fun i j => if j < n then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) =
      w908345 y U + w908345 (fun _ j => if j < n then ((r : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have hri : (((r - (i : ℕ) : ℕ)) : ℝ≥0) + ((i : ℕ) : ℝ≥0) = (r : ℝ≥0) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simp only [w908345, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← hri]
    ring
  · simp

end w650556

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

namespace w650556

theorem w557952 : w369767 (fun ω α => w223371 (p := p) (m := m) ι r α ω) := by
  have h := w536483 (p := p) (m := m) (ι := ι) (1 : w234091 p m) (r + 1)
  simpa [w223371, w080701.v099498] using h

theorem w549399 (hU : IsOpen U) (hUI : U ⊆ v383305 p)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    ∃ y : Ω.F, (X.v945348 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).w746031 y ∧
      w169362 hφ y = w085783 S (m + 1) (w908345 c U) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) v := by
  classical
  have hγ : w727035 p (w868153 U) := w018765 hU.measurableSet hUI
  refine ⟨w381257 Finset.univ fun α : Fin (r + 1) => w381257 (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (v642264 (w150298 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)), ?_, ?_⟩
  · exact w618279 _ _ _ fun α _ => w618279 _ _ _ fun j _ =>
      (X.v945348 _).w224517.w426290 (X.w834862 (.inl (w616680 _ _)) (w815622 r m _ α (j + 1))) _
  · show w322504.w842033 φ (hφ Unit) _ = _
    rw [w922720]
    unfold w085783 w883580.Cone.v896483
    congr 1
    funext α
    rw [w922720]
    unfold w883580.w255659 w381257
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (v642264 (w150298 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : w820074 (w150298 p r m (v : ZMod (p ^ (m + 1))) α) := w187821 r m _ α
    have hE := w153543 (p := p) ι r m v α
    rw [w322504.w919229, hX (v642264 (w150298 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)) (Or.inl hN), S.w530185 hN,
      S.w930692 hγ hu hj', w922041 hUI, ← S.w501587 hγ _ hj' (w308142 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

theorem w924541 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    w560912.w746031 (w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0)
      (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up)
      (w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 (m := m) ι r α ω) v) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have w778637 : w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0 =
      w322504.w842033 φ (hφ Unit) (X.v945348 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact w508392.w163965 S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up =
      w322504.w842033 φ (hφ Unit) (X.v945348 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).w807418 := by
    rw [w154551, X.w439379]
    rfl
  obtain ⟨y, hy, hyΦ⟩ := w549399 S ι hφ (c := c) hU hUI hX v
  have w167635 : w085783 S (m + 1) (w908345 c U) (fun ω α => w223371 (m := m) ι r α ω) v = w169362 hφ y := hyΦ.symm
  rw [w778637, hneg, w167635]
  exact (w080701.w391645 φ (hφ Unit)).2 hy

end w650556

theorem w202069 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : w228431 (m + 1) y) (hfy : w518834 p (w908345 y U)) :
    w541456 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) =
        (w225003 hφ (X := X) r).w807418 ⊞₂
          ((w541456 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) ⊞₂
              w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0) ⊞₂
            (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up)) ∧
      (w225003 hφ (X := X) r).w746031
        ((w541456 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) ⊞₂
            w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0) ⊞₂
          (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up)) := by
  classical
  have w512847 : w369767 (fun ω α => w223371 (p := p) (m := m) ι r α ω) := w650556.w557952 ι
  have w262958 : MeasurableSet U := hU.measurableSet
  have hyr : w228431 (m + 1) (fun i => y (Fin.rev i)) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hu := w650556.w383242 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1)
  have hd := w650556.w383242 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have w573381 := w650556.w383242 (fun _ : Fin (r + 1) => r) (m + 1)
  have hUT : v993865 r (m + 1) (w868153 U) =
      w908345 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U :=
    w650556.w068519 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) U
  have w778637 : w978905 r (m + 1) (w868153 U) = w908345 (fun _ j => if j < m + 1 then ((r : ℕ) : ℝ≥0) else 0) U :=
    w650556.w068519 (fun _ : Fin (r + 1) => r) (m + 1) U
  have w432260 : (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 (m + 1) (w868153 U)) =
      w908345 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U :=
    w650556.w068519 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hdn : (w225003 hφ (X := X) r).w807418 =
      w085783 S (m + 1) (w908345 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => w223371 (m := m) ι r α ω) 0 := by
    rw [(w136110 S ι hφ hU hUI ok hX).1, w432260]
  have w698479 := w645679.w188091 S ι hφ (r := r) hU hUI ok hX
  have w188252 := w650556.w924541 S ι hφ (r := r) (c := fun i => y (Fin.rev i)) hU hUI ok hX 0
  have w395157 := w650556.w924541 S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) hU hUI ok hX 0
  have w988487 := w650556.w924541 S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) hU hUI ok hX 0
  have w393421 := w925054.w786595 hyr w262958 hUI
  have w410407 := w925054.w786595 hu w262958 hUI
  have w757562 := w925054.w786595 hd w262958 hUI
  have tV := w925054.w786595 w573381 w262958 hUI
  have w128025 : w192414 (m + 1) (w908345 (fun i => y (Fin.rev i)) U +
      w908345 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) := by
    rw [← w650556.w065782]
    exact w925054.w786595 (w650556.w623839 hyr hu) w262958 hUI
  have a1 := w758648 S w393421 w410407 w512847 (some 0)
  have a2 := w758648 S w757562 w128025 w512847 (some 0)
  have a3 := w758648 S w393421 tV w512847 (some 0)
  simp only [w497057] at a1 a2 a3
  have e1 : w085783 S (m + 1) (w908345 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => w223371 (m := m) ι r α ω) 0 ⊞₂
        (w085783 S (m + 1) (w908345 (fun i => y (Fin.rev i)) U) (fun ω α => w223371 (m := m) ι r α ω) 0 ⊞₂
          w085783 S (m + 1) (w908345 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U)
            (fun ω α => w223371 (m := m) ι r α ω) 0) =
      w085783 S (m + 1) (w908345 (fun i => y (Fin.rev i)) U) (fun ω α => w223371 (m := m) ι r α ω) 0 ⊞₂
        w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0 := by
    rw [← a1, ← a2, w650556.w097333, w778637, a3]
  have kY := w381245.w986498 S ι hφ hU hUI ok hX hyr
  have w435535 := w381245.w986498 S ι hφ hU hUI ok hX hu
  have w806917 : w560912.w746031 (w225003 hφ (X := X) r).up (w225003 hφ (X := X) r).w807418
      (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up) :=
    (w080701.w391645 φ (hφ Unit)).2 (X.w929397 _ _).1
  rw [w650556.w965094, hUT, hdn]
  refine ⟨?_, (w225003 hφ (X := X) r).w224517.w867545 ((w225003 hφ (X := X) r).w224517.w867545 kY w435535) w806917⟩
  calc _ = w085783 S (m + 1) (w908345 (fun i => y (Fin.rev i)) U) (fun ω α => w223371 (m := m) ι r α ω) 0 ⊞₂
          w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0 ⊞₂
          w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up := (w698479.w527326 w188252).symm
    _ = _ := by rw [← e1]
    _ = _ := w698479.symm.w184614 w988487.symm (w698479.w867545 w188252 w395157).symm

end w920300.w047857.w644876.w439725.w418820
