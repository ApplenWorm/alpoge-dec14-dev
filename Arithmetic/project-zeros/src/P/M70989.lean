module

public import P.M59365
public import P.M92688
public import P.M28359
public import P.M07097
public import P.M19127
public import P.M53369
public import P.M99878
public import P.M10674
public import P.M89781
public import P.M28661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w139509

open w883580 w357961 w357961.w080701 w903466
open v477383

variable {w : w883580.w178017}

theorem w632172 (R : ℕ) (a b : w.A.M.F) :
    dist (w904492.w381057 R a) (w904492.w381057 R b) ≤ dist a b + 2 := by
  have hm : Real.sqrt (v296260 (w.A.M.Sub Unit)) = 1 := by rw [w280452]; simp
  have ha := w560912.w756577 (δ := 1) (θ := 0) one_pos (a.v311397 (R : ℝ≥0))
  have hb := w560912.w756577 (δ := 1) (θ := 0) one_pos (b.v311397 (R : ℝ≥0))
  have hc : dist (a.v311397 (R : ℝ≥0)) (b.v311397 (R : ℝ≥0)) ≤ dist a b := by
    simpa using (w560912.w743507 (L := w.A.M.Sub Unit) (R : ℝ≥0)).dist_le_mul a b
  rw [hm, mul_one] at ha hb
  unfold w904492.w381057
  refine (dist_triangle4 _ (a.v311397 (R : ℝ≥0)) (b.v311397 (R : ℝ≥0)) _).trans ?_
  rw [dist_comm _ (a.v311397 (R : ℝ≥0))]
  linarith

theorem w520984 {J : Finset v642603} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, v747052.v968609 (w127576 w142571.v818032 w.A.F J) Unit (u.step t)) (t : ℝ) :
    v747052.v968609 (w127576 w142571.v818032 w.A.F J) Unit ((w904492.w381057 R u).step t) := by
  rw [(w904492.w179018 R u).1 t, w072085.w408450]
  split_ifs
  · exact v747052.v968609.top Unit
  · exact hu _
  · exact v747052.v968609.bot Unit

theorem w690242 {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (w167635 : w318935 ν pt) {A : w131897 → Γ} {X : w131897 → Δ} (w611673 : w369767 (v908891 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, w904492.w327685 (y v) R) (hy' : ∀ v, w904492.w327685 (y' v) R')
    (hs : ∀ v, w904492.w327685 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, v050344 A (y v)) (hX : ∀ v, v050344 X (y' v)) {I I' : Finset v642603}
    (hAI : DependsOn A (I : Set v642603)) (hXI : DependsOn X (I' : Set v642603)) (hd : Disjoint I I') :
    dist ((w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y R hy).v565840.v892529
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y' R' hy').v565840.v892529
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hyI : ∀ v, w964890 I (y v) := fun v => (hA v).w658189 hAI
  have w312149 : ∀ v, w964890 I' (y' v) := fun v => (hX v).w658189 hXI
  choose J u hu w513829 hw using fun v =>
    w528406.w690412 (w := w) (A := I') (hyI v) (ε := 1 / 4) (by norm_num)
  set J₁ := Finset.univ.biUnion J with hJ₁
  choose J' u' hu' hJ' hw' using fun v =>
    w528406.w690412 (w := w) (A := I ∪ J₁) (w312149 v) (ε := 1 / 4) (by norm_num)
  set J₂ := Finset.univ.biUnion J' with w328581
  have w592629 : ∀ n ∈ J₁, n ∉ I' := by
    intro n hn w890199
    obtain ⟨v, -, w573381⟩ := Finset.mem_biUnion.1 hn
    exact Finset.disjoint_left.1 (w513829 v) w573381 (Finset.mem_sdiff.2 ⟨w890199, Finset.disjoint_right.1 hd w890199⟩)
  have w779771 : Disjoint J₁ J₂ := by
    refine Finset.disjoint_left.2 fun n hn hn₂ => ?_
    obtain ⟨v, -, w573381⟩ := Finset.mem_biUnion.1 hn₂
    exact Finset.disjoint_left.1 (hJ' v) w573381
      (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hn, w592629 n hn⟩)
  have hw₁ : ∀ v t, v747052.v968609 (w127576 w142571.v818032 w.A.F J₁) Unit ((u v).step t) := fun v t =>
    v747052.v968609.mono (fun U hU => v747052.v968609.gen (w345894 (Finset.subset_biUnion_of_mem J (Finset.mem_univ v)) hU))
      (hw v t)
  have hw₂ : ∀ v t, v747052.v968609 (w127576 w142571.v818032 w.A.F J₂) Unit ((u' v).step t) := fun v t =>
    v747052.v968609.mono (fun U hU => v747052.v968609.gen (w345894 (Finset.subset_biUnion_of_mem J' (Finset.mem_univ v)) hU))
      (hw' v t)
  set z : Fin k → w.A.M.F := fun v => w904492.w381057 R (u v) with w287964
  set z' : Fin k → w.A.M.F := fun v => w904492.w381057 R' (u' v) with w544824
  have hz : ∀ v, w904492.w327685 (z v) R := fun v => w904492.w179018 R (u v)
  have hz' : ∀ v, w904492.w327685 (z' v) R' := fun v => w904492.w179018 R' (u' v)
  have hzs : ∀ v, w904492.w327685 (z v ⊞₂ z' v) (R + R') := fun v => (hz v).box (hz' v)
  have w441784 : ∀ v, dist (y v) (z v) ≤ 9 / 4 := fun v => by
    have h := w632172 R (y v) (u v)
    rw [(hy v).w381057] at h
    linarith [hu v]
  have w540080 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := w632172 R' (y' v) (u' v)
    rw [(hy' v).w381057] at h
    linarith [hu' v]
  set p : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with w008784
  have hp : p ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have := w167635.1
    rw [e1, e2] at this
    simp at this
  set E := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) z R hz with hE
  set E' := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) z' R' hz' with w745764
  set E'' := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
    (fun v => z v ⊞₂ z' v) (R + R') hzs with w005286
  have w081924 : E''.v565840.v892529 p = E.v565840.v892529 p ⊞₂ E'.v565840.v892529 p :=
    v746865.w379865 w.A E E' E'' J₁ J₂ w779771 (fun v a => w520984 R (hw₁ v) a)
      (fun v a => w520984 R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
    (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set w157196 := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y R hy with w215061
  set w452373 := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y' R' hy' with w641330
  have h1 : dist (D.v565840.v892529 p) (E''.v565840.v892529 p) ≤ k * (9 / 2) := by
    refine (w904492.w477901 D E'' rfl p hp).trans ?_
    calc ∑ v, dist (D.z v) (E''.z v) ≤ ∑ _v : Fin k, (9 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (y v ⊞₂ y' v) (z v ⊞₂ z' v) ≤ 9 / 2
          linarith [w903466.w933315 (y v) (y' v) (z v) (z' v), w441784 v, w540080 v]
      _ = k * (9 / 2) := by simp
  have h2 : dist (E.v565840.v892529 p) (w157196.v565840.v892529 p) ≤ k * (9 / 4) := by
    refine (w904492.w477901 E w157196 rfl p hp).trans ?_
    calc ∑ v, dist (E.z v) (w157196.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z v) (y v) ≤ 9 / 4
          rw [dist_comm]; exact w441784 v
      _ = k * (9 / 4) := by simp
  have h3 : dist (E'.v565840.v892529 p) (w452373.v565840.v892529 p) ≤ k * (9 / 4) := by
    refine (w904492.w477901 E' w452373 rfl p hp).trans ?_
    calc ∑ v, dist (E'.z v) (w452373.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z' v) (y' v) ≤ 9 / 4
          rw [dist_comm]; exact w540080 v
      _ = k * (9 / 4) := by simp
  have h4 := w903466.w933315 (E.v565840.v892529 p) (E'.v565840.v892529 p) (w157196.v565840.v892529 p) (w452373.v565840.v892529 p)
  have h5 := dist_triangle (D.v565840.v892529 p) (E''.v565840.v892529 p) (w157196.v565840.v892529 p ⊞₂ w452373.v565840.v892529 p)
  rw [w081924] at h1 h5
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  show dist (D.v565840.v892529 p) (w157196.v565840.v892529 p ⊞₂ w452373.v565840.v892529 p) ≤ 10 * k
  linarith

end w920300.w139509
