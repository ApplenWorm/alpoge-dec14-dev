module
public import P.M88703
public import P.M92688
public import P.M28359
public import P.M07097
public import P.M19127
public import P.M53369
public import P.M99878
public import P.M10674
public import P.M89781
public import P.M28661
public import P.M11882
import P.M26028

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {k : ℕ}

private theorem w560189 (R : ℕ) (a b : w.A.M.F) :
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

private theorem w112675 {J : Finset v642603} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, v747052.v968609 (w127576 w142571.v818032 w.A.F J) Unit (u.step t)) (t : ℝ) :
    v747052.v968609 (w127576 w142571.v818032 w.A.F J) Unit ((w904492.w381057 R u).step t) := by
  rw [(w904492.w179018 R u).1 t, w072085.w408450]
  split_ifs
  · exact v747052.v968609.top Unit
  · exact hu _
  · exact v747052.v968609.bot Unit

private theorem w422664 {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0)
    {p : ℚ × ℚ} (hp : p ≠ 0) {A : w131897 → Γ} {X : w131897 → Δ}
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, w904492.w327685 (y v) R) (hy' : ∀ v, w904492.w327685 (y' v) R')
    (hs : ∀ v, w904492.w327685 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, v050344 A (y v)) (hX : ∀ v, v050344 X (y' v))
    {I I' : Finset v642603} (hAI : DependsOn A (I : Set v642603)) (hXI : DependsOn X (I' : Set v642603))
    (hd : Disjoint I I') :
    dist ((w348812 w858857 w557112 hap (fun v => y v ⊞₂ y' v) (R + R') hs).v565840.v892529 p)
        ((w348812 w858857 w557112 hap y R hy).v565840.v892529 p ⊞₂ (w348812 w858857 w557112 hap y' R' hy').v565840.v892529 p) ≤ 10 * k := by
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
    have h := w560189 R (y v) (u v)
    rw [(hy v).w381057] at h
    linarith [hu v]
  have w540080 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := w560189 R' (y' v) (u' v)
    rw [(hy' v).w381057] at h
    linarith [hu' v]
  set E := w348812 w858857 w557112 hap z R hz with hE
  set E' := w348812 w858857 w557112 hap z' R' hz' with w745764
  set E'' := w348812 w858857 w557112 hap (fun v => z v ⊞₂ z' v) (R + R') hzs with w005286
  have w081924 : E''.v565840.v892529 p = E.v565840.v892529 p ⊞₂ E'.v565840.v892529 p :=
    v746865.w379865 w.A E E' E'' J₁ J₂ w779771 (fun v a => w112675 R (hw₁ v) a)
      (fun v a => w112675 R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := w348812 w858857 w557112 hap (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set w157196 := w348812 w858857 w557112 hap y R hy with w215061
  set w452373 := w348812 w858857 w557112 hap y' R' hy' with w641330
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

theorem w763769 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (w557112 : ∀ v, (w858857 v).det = 1) (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0)
    {pt : ℤ × ℤ} (w167635 : Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, w858857 v 0 0 * pt.1 + w858857 v 0 1 * pt.2 ≠ 0)
    {A : w131897 → Γ} {X : w131897 → Δ} (w611673 : w369767 (v908891 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, w904492.w327685 (y v) R) (hy' : ∀ v, w904492.w327685 (y' v) R')
    (hs : ∀ v, w904492.w327685 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, v050344 A (y v)) (hX : ∀ v, v050344 X (y' v)) :
    dist ((w348812 w858857 w557112 hap (fun v => y v ⊞₂ y' v) (R + R') hs).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((w348812 w858857 w557112 hap y R hy).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (w348812 w858857 w557112 hap y' R' hy').v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have h3 := w167635.1
    rw [e1, e2] at h3
    simp at h3
  obtain ⟨J, w513829⟩ := w611673.1
  have w422429 : DependsOn X (J : Set v642603) := by
    intro ω ω' h
    exact congrArg Prod.snd (w513829 h)
  obtain ⟨g₀, I', w752982, hex⟩ := w070184 J J
  have w484783 : DependsOn (w205776 g₀ X) (I' : Set v642603) := by
    have h := hex.v006956 (J := ∅) (by simp) (Z := X) (by simpa using w422429)
    simpa using h
  have w662867 : DependsOn A (J : Set v642603) := by
    intro ω ω' h
    exact congrArg Prod.fst (w513829 h)
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 w752982).1.symm
  have w767853 : w369767 A := w063112.w812984 w611673
  have hUY : w369767 (w205776 g₀ X) := (w063112.w949131 w611673).w205776 g₀
  have w797287 : w369767 (v908891 A (w205776 g₀ X)) := w250976.2 ⟨w767853, hUY, w188743 w662867 w484783 hdisj⟩
  obtain ⟨g, hgA, w711106⟩ := w063112.w058781 w611673.1 w797287.1 (w063112.w664926 w611673 w797287)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, v050344 (w205776 g₀ X) (g • y' v) := fun v => by
    rw [← w711106]
    exact (hX v).smul g
  have hint : ∀ v, w904492.w327685 (g • y v) R := fun v => w075803.w352097.w028290 (hy v) g
  have hint' : ∀ v, w904492.w327685 (g • y' v) R' := fun v => w075803.w352097.w028290 (hy' v) g
  have hints : ∀ v, w904492.w327685 (g • (y v ⊞₂ y' v)) (R + R') := fun v =>
    w075803.w352097.w028290 (hs v) g
  have w046396 : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.tow058570.w648701 g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, w904492.w327685 (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← w046396 v]
    exact hints v
  have key := w422664 w858857 w557112 hap hp (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix w662867 w484783 hdisj
  have w501155 : ∀ (u₁ w188269 : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, w904492.w327685 (u₁ v) S)
      (h₂ : ∀ v, w904492.w327685 (w188269 v) S), u₁ = w188269 →
      (w348812 w858857 w557112 hap u₁ S h₁).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (w348812 w858857 w557112 hap w188269 S h₂).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ w188269 S h₁ h₂ e
    subst e
    rfl
  have w942729 : ∀ (u : Fin k → w.A.M.F) (S : ℕ) (hu : ∀ v, w904492.w327685 (u v) S)
      (hgu : ∀ v, w904492.w327685 (g • u v) S),
      (w348812 w858857 w557112 hap (fun v => g • u v) S hgu).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        g • (w348812 w858857 w557112 hap u S hu).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) := fun u S hu hgu =>
    w904492.w052004 (w.A.act.hom g) (w.A.w610832 g Unit) (w348812 w858857 w557112 hap u S hu)
      (w348812 w858857 w557112 hap (fun v => g • u v) S hgu) rfl (fun v => rfl) _
  have w926895 := w942729 (fun v => y v ⊞₂ y' v) (R + R') hs hints
  have E2 := w942729 y' R' hy' hint'
  have w209888 := w942729 y R hy hint
  have L1 := w501155 (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (w046396 v).symm)
  have w556393 := w501155 (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans w926895, E2, w556393.symm.trans w209888] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.tow058570.w648701 g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end w920300.v477383
