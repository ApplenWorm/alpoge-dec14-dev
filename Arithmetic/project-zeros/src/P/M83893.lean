module

public import P.M44821
public import P.M95018
public import P.M21962
public import P.M53282
public import P.M27479
public import P.M88122

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

namespace w383301

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w407938 (h : Ext L) (g : w354531 v642603) (a b : h.W.M.F) : dist (g • a) (g • b) = dist a b :=
  (h.W.w342734 g).dist_eq a b

theorem w358143 (h : Ext L) (g : w354531 v642603) (a : h.W.M.F) : w225675 (g • a) = w225675 a := by
  show dist (g • a) 0 = dist a 0
  rw [← w407938 h g a 0]
  congr 1
  exact (h.W.w396783 g).symm

theorem w149077 (h : Ext L) (g : w354531 v642603) (a : h.W.M.F) : (g • a).v463997 = a.v463997 := by
  rw [w058570.v050755, w058570.w882102]

theorem w685402 (h : Ext L) (g : w354531 v642603) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) := by
  rw [w058570.v050755, w058570.w527087, ← w058570.v050755]

theorem w487591 (h : Ext L) (g : w354531 v642603) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  simp only [w058570.v050755, w058570.w527087, w058570.w648701]

theorem w470128 (h : Ext L) {I : Finset v642603} {a : h.W.M.F} (ha : w964890 I a) (c : ℝ≥0) :
    w964890 I (c • a) := fun g I' hg hd => by
  rw [w685402 h g c a, ha g I' hg hd]

theorem w790042 (h : Ext L) {I : Finset v642603} {a b : h.W.M.F} (ha : w964890 I a) (hb : w964890 I b) :
    w964890 I (a ⊞₂ b) := fun g I' hg hd => by
  have e1 : g • a = a := ha g I' hg hd
  have e2 : g • b = b := hb g I' hg hd
  rw [w058570.v050755] at e1 e2 ⊢
  rw [w058570.w648701, e1, e2]

theorem w512998 (h : Ext L) : ∀ l : List h.W.M.F, (∀ x ∈ l, ∃ I : Finset v642603, w964890 I x) →
    ∃ J₀ : Finset v642603, ∀ x ∈ l, w964890 J₀ x
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨Ia, ha⟩ := hl a (by simp)
    obtain ⟨J₀, hJ₀⟩ := w512998 h l fun x hx => hl x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono (by intro n hn; simp [hn])
    · exact (hJ₀ x hx).mono (by intro n hn; simp [hn])

theorem w820700 (h : Ext L) : w106374 (0 : h.W.M.F) := by
  show (0 : h.W.M.F).v463997 = 0
  rw [← w903466.v720974 (0 : h.W.M.F), w560912.w064075]
  simp

theorem w716376 {h : v166225 L} {p : v921748 L} {n : (h.w683382 p).T.tow738040.X} (hn : n ∈ w779828 (h.w683382 p))
    {Y Y₀ U₂ U₀ W₂ w : h.W.M.F} {A : ℝ≥0} {θ ρ : ℝ}
    (hY : w106374 Y) (w896554 : w106374 Y₀) (hU₂ : w106374 U₂) (hU₀ : w106374 U₀) (hW₂ : w106374 W₂)
    (hw : w106374 w) (w879496 : dist Y Y₀ ≤ θ) (hdU : dist U₂ U₀ ≤ θ) (w163277 : dist (A • W₂) (A • w) ≤ θ)
    (w858299 : w225675 W₂ ≤ ρ) (w157649 : w225675 Y₀ ≤ ρ) (hθ : 0 ≤ θ) (hA : 1 ≤ (A : ℝ)) :
    |(h.w683382 p).v485645.b Y (w617739 (h.w683382 p) n (A • (U₂ ⊞₂ W₂))) -
        (h.w683382 p).v485645.b Y (w617739 (h.w683382 p) n (A • U₂))| ≤
      |(h.w683382 p).v485645.b Y₀ (w617739 (h.w683382 p) n (A • (U₀ ⊞₂ w))) -
        (h.w683382 p).v485645.b Y₀ (w617739 (h.w683382 p) n (A • U₀))| + 4 * A * θ * ρ := by
  have hρ : 0 ≤ ρ := (w903466.w603083 _).trans w157649
  have cs : ∀ a : h.W.M.F, w106374 a → w106374 (A • a) := fun a ha => by
    have e : a.v463997 = 0 := ha
    show (A • a).v463997 = 0
    rw [w560912.w064075, e, mul_zero]
  have w246440 : ∀ a b : h.W.M.F, w106374 a → w106374 b → w106374 (a ⊞₂ b) := fun a b ha hb => by
    have e : a.v463997 = 0 := ha
    have e' : b.v463997 = 0 := hb
    show (a ⊞₂ b).v463997 = 0
    rw [w560912.w115079, e, e', add_zero]
  have hm : ∀ z : h.W.M.F, w106374 z → w617739 (h.w683382 p) n z ∈ w108910 (h.w683382 p) :=
    fun z hz => (v640539.w435195 (h.w683382 p)).w107474 n hn z hz
  have w456038 := cs _ (w246440 _ _ hU₂ hW₂)
  have w475049 := cs _ hU₂
  have k1' := cs _ (w246440 _ _ hU₀ hw)
  have w119288 := cs _ hU₀
  have w926895 := w772735 (hm _ w456038) (hm _ w475049) hY w896554
  have E2 := w772735 (hm _ w456038) (hm _ k1') w896554 (w820700 h.toExt)
  have w209888 := w772735 (hm _ w475049) (hm _ w119288) w896554 (w820700 h.toExt)
  have w970999 := w045717 (hm _ w456038)
  have w570517 := w045717 (hm _ k1')
  have w749787 := w045717 (hm _ w475049)
  have w327773 := w045717 (hm _ w119288)
  have w714907 : dist (w617739 (h.w683382 p) n (A • (U₂ ⊞₂ W₂))) (w617739 (h.w683382 p) n (A • U₂)) ≤ A * ρ := by
    refine (w434525 hn w456038 w475049).trans ?_
    rw [w903466.v039638, dist_comm, w903466.w809199]
    exact mul_le_mul_of_nonneg_left w858299 (NNReal.coe_nonneg A)
  have w932646 : dist (w617739 (h.w683382 p) n (A • (U₂ ⊞₂ W₂))) (w617739 (h.w683382 p) n (A • (U₀ ⊞₂ w))) ≤
      A * θ + θ := by
    refine (w434525 hn w456038 k1').trans ?_
    rw [w903466.w658576, w903466.w658576]
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [w903466.v039638]
    have := mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
    linarith
  have w783422 : dist (w617739 (h.w683382 p) n (A • U₂)) (w617739 (h.w683382 p) n (A • U₀)) ≤ A * θ := by
    refine (w434525 hn w475049 w119288).trans ?_
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
  have w085474 : dist Y₀ 0 ≤ ρ := w157649
  have w047994 := mul_le_mul w879496 w714907 dist_nonneg hθ
  have w260135 := mul_le_mul w085474 w932646 dist_nonneg hρ
  have w645496 := mul_le_mul w085474 w783422 dist_nonneg hρ
  have w413276 : θ * ρ ≤ A * (θ * ρ) := le_mul_of_one_le_left (mul_nonneg hθ hρ) hA
  have L1 := le_abs_self ((h.w683382 p).v485645.b Y₀ (w617739 (h.w683382 p) n (A • (U₀ ⊞₂ w))) -
    (h.w683382 p).v485645.b Y₀ (w617739 (h.w683382 p) n (A • U₀)))
  have L2 := neg_abs_le ((h.w683382 p).v485645.b Y₀ (w617739 (h.w683382 p) n (A • (U₀ ⊞₂ w))) -
    (h.w683382 p).v485645.b Y₀ (w617739 (h.w683382 p) n (A • U₀)))
  rw [abs_le] at w926895 E2 w209888 ⊢
  constructor <;>
    linarith [w926895.1, w926895.2, E2.1, E2.2, w209888.1, w209888.2, w047994, w260135, w645496, w413276, w970999, w570517, w749787, w327773, L1, L2]

end w383301

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace v232698

theorem w341588 (U : v232698 h p ℓ A ρ o) {γ : ℝ}
    (hγ : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ w038703 h.toExt ℓ o → ∀ z w : h.W.M.F, v721114 h.toExt ρ z →
      v721114 h.toExt ρ w → w355524 h.toExt {y, u} {z, w} →
        |U.s.v963957.b y (U.s.v963957.v885041 (A • (u ⊞₂ w))) - U.s.v963957.b y (U.s.v963957.v885041 (A • u))| ≤ A * γ := by
  intro y u w003997 z w _ hw hap
  simp only [w038703, Set.mem_setOf_eq] at w003997
  obtain ⟨hy0, hu0, i, g, hdy, hdu⟩ := w003997
  obtain ⟨hw0, w409265⟩ := hw
  obtain ⟨k, I, J, w113754, -, hA, hB⟩ := w945056 h.toExt hap g⁻¹ U.I₀
  obtain ⟨w026327, hyI⟩ := hA y (Set.mem_insert _ _)
  obtain ⟨hku, w560246⟩ := hA u (Set.mem_insert_of_mem _ (Set.mem_singleton u))
  have w976717 : w964890 J (k • w) := hB w (Set.mem_insert_of_mem _ (Set.mem_singleton w))
  obtain ⟨J₀, hJ₀⟩ := w383301.w512998 h.toExt U.s.w846178 fun x hx =>
    let ⟨I', _, hI'⟩ := U.s.w278090 x hx; ⟨I', hI'⟩
  obtain ⟨σ, w796220, w673898, w196975, w965006, -, w382417⟩ := w469682 U.s J₀ hJ₀ w113754.symm
  obtain ⟨g₀, hg₀⟩ := (w590413 h.toExt).spec (I ∪ J ∪ U.I₀)
  have hK1 : I ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hK2 : J ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have w053404 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have w093081 : (w590413 h.toExt).φ (k • y) = g₀ • k • y := hg₀ _ (hyI.mono hK1)
  have w144888 : (w590413 h.toExt).φ (k • u) = g₀ • k • u := hg₀ _ (w560246.mono hK1)
  have w364621 : (w590413 h.toExt).φ (k • w) = g₀ • k • w := hg₀ _ (w976717.mono hK2)
  have c1 : (w590413 h.toExt).φ (U.w336998 i).1 = g₀ • (U.w336998 i).1 := hg₀ _ ((U.w119464 i).1.mono w053404)
  have c2 : (w590413 h.toExt).φ (U.w336998 i).2 = g₀ • (U.w336998 i).2 := hg₀ _ ((U.w119464 i).2.mono w053404)
  have w024544 : (w590413 h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((w590413 h.toExt).φ (k • u) ⊞₂ (w590413 h.toExt).φ (k • w)) := by
    rw [hg₀ _ (w383301.w470128 h.toExt
      (w383301.w790042 h.toExt (w560246.mono hK1) (w976717.mono hK2)) A), w144888, w364621,
      w383301.w487591 h.toExt]
  have w159979 : (w590413 h.toExt).φ (A • (k • u)) = A • (w590413 h.toExt).φ (k • u) := by
    rw [hg₀ _ (w383301.w470128 h.toExt (w560246.mono hK1) A), w144888, w383301.w685402 h.toExt]
  have w387513 : σ • (w590413 h.toExt).φ (U.w336998 i).1 = (w590413 h.toExt).φ (U.w336998 i).1 := w673898 _ (U.w119464 i).1
  have fU : σ • (w590413 h.toExt).φ (U.w336998 i).2 = (w590413 h.toExt).φ (U.w336998 i).2 := w673898 _ (U.w119464 i).2
  have eg : ∀ a b : h.W.M.F, dist (g⁻¹ • a) b = dist a (g • b) := fun a b => by
    rw [← w383301.w407938 h.toExt g (g⁻¹ • a) b, smul_inv_smul]
  have w492105 : dist (σ • (w590413 h.toExt).φ (k • y)) ((w590413 h.toExt).φ (U.w336998 i).1) ≤ U.θ := by
    rw [← w387513, w383301.w407938 h.toExt, w093081, c1, w383301.w407938 h.toExt, w026327]
    have t1 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.w336998 i).1
    have w823203 : dist (g⁻¹ • y) (ℓ i).1 ≤ o := by rw [eg]; exact hdy
    linarith [(U.w305471 i).1, dist_comm (U.w336998 i).1 (ℓ i).1]
  have w116464 : dist (σ • (w590413 h.toExt).φ (k • u)) ((w590413 h.toExt).φ (U.w336998 i).2) ≤ U.θ := by
    rw [← fU, w383301.w407938 h.toExt, w144888, c2, w383301.w407938 h.toExt, hku]
    have t1 := dist_triangle (g⁻¹ • u) (ℓ i).2 (U.w336998 i).2
    have w823203 : dist (g⁻¹ • u) (ℓ i).2 ≤ o := by rw [eg]; exact hdu
    linarith [(U.w305471 i).2, dist_comm (U.w336998 i).2 (ℓ i).2]
  have w117776 : w106374 (σ • (w590413 h.toExt).φ (k • y)) := by
    show (σ • (w590413 h.toExt).φ (k • y)).v463997 = 0
    rw [w093081, w383301.w149077 h.toExt, w383301.w149077 h.toExt, w383301.w149077 h.toExt]
    exact hy0
  have mU : w106374 (σ • (w590413 h.toExt).φ (k • u)) := by
    show (σ • (w590413 h.toExt).φ (k • u)).v463997 = 0
    rw [w144888, w383301.w149077 h.toExt, w383301.w149077 h.toExt, w383301.w149077 h.toExt]
    exact hu0
  have w487940 : w106374 (σ • (w590413 h.toExt).φ (k • w)) := by
    show (σ • (w590413 h.toExt).φ (k • w)).v463997 = 0
    rw [w364621, w383301.w149077 h.toExt, w383301.w149077 h.toExt, w383301.w149077 h.toExt]
    exact hw0
  have w858299 : w225675 (σ • (w590413 h.toExt).φ (k • w)) = w225675 w := by
    rw [w364621, w383301.w358143 h.toExt, w383301.w358143 h.toExt, w383301.w358143 h.toExt]
  have w157649 : w225675 ((w590413 h.toExt).φ (U.w336998 i).1) ≤ ρ := by
    rw [c1, w383301.w358143 h.toExt]; exact (U.norm_le i).1
  have hρ : 0 ≤ ρ := (w903466.w603083 _).trans (U.norm_le i).1
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.w904357
  have w671926 : A ≠ 0 := fun h0 => by
    have := U.w904357
    rw [h0] at this
    exact absurd this (by norm_num)
  have w767234 : (A : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hA1).ne'
  obtain ⟨w396579, -⟩ := U.w439389
  have w896554 : w106374 ((w590413 h.toExt).φ (U.w336998 i).1) := (w396579 _ (U.mem i).1).1
  have hU₀ : w106374 ((w590413 h.toExt).φ (U.w336998 i).2) := by
    have e1 : (A • (w590413 h.toExt).φ (U.w336998 i).2).v463997 = 0 := (w396579 _ (U.mem i).2.1).1
    rw [w560912.w064075] at e1
    exact (mul_eq_zero.1 e1).resolve_left w767234
  have w783065 : (A • σ • (w590413 h.toExt).φ (k • w)).v463997 = 0 := by
    have e : (σ • (w590413 h.toExt).φ (k • w)).v463997 = 0 := w487940
    rw [w560912.w064075, e, mul_zero]
  obtain ⟨w855427, w100591, hzb, hzJ, w441784⟩ :=
    w866923 h.toExt w783065 (w383301.w470128 h.toExt (w382417 _ w976717) A) U.w890118
  have w279884 : A • (A⁻¹ • w855427) = w855427 := by rw [smul_smul, mul_inv_cancel₀ w671926, one_smul]
  have hwc : w106374 (A⁻¹ • w855427) := by
    have e : w855427.v463997 = 0 := w100591
    show (A⁻¹ • w855427).v463997 = 0
    rw [w560912.w064075, e, mul_zero]
  have w223311 : A • (A⁻¹ • w855427) ∈ w094200 h.toExt U.r' := by
    rw [w279884]
    simp only [w094200, Set.mem_setOf_eq]
    refine ⟨w100591, hzb, ?_, w196975, w965006, hzJ⟩
    have t1 : w225675 w855427 ≤ dist w855427 (A • σ • (w590413 h.toExt).φ (k • w)) +
        w225675 (A • σ • (w590413 h.toExt).φ (k • w)) := dist_triangle w855427 (A • σ • (w590413 h.toExt).φ (k • w)) 0
    rw [w903466.w889675, w858299, dist_comm] at t1
    have t2 := mul_le_mul_of_nonneg_left w409265 (NNReal.coe_nonneg A)
    have w823203 := U.w349825
    have w748634 : U.θ ≤ A * U.θ := le_mul_of_one_le_left U.w890118.le hA1
    linarith
  have hst := w907395.v240138.w341588 (v640539.w435195 (h.w683382 p)) U.s.w296547 U.w050415 U.w439389 U.adm
    (U.mem i).2.2.1 hU₀ hwc w223311 U.w963999
  have hg : ∀ (Y : h.W.M.F) (m m' : (h.w683382 p).T.tow738040.X),
      (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 Y m - (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 Y m' =
        (h.w683382 p).v485645.b Y m - (h.w683382 p).v485645.b Y m' := fun Y m m' => by
    show (h.w683382 p).v485645.b Y m - (h.w683382 p).v485645.b Y U.s.v749107 -
      ((h.w683382 p).v485645.b Y m' - (h.w683382 p).v485645.b Y U.s.v749107) = _
    ring
  have hst' : |(h.w683382 p).v485645.b ((w590413 h.toExt).φ (U.w336998 i).1)
        (w617739 (h.w683382 p) U.s.v749107 (A • ((w590413 h.toExt).φ (U.w336998 i).2 ⊞₂ A⁻¹ • w855427))) -
      (h.w683382 p).v485645.b ((w590413 h.toExt).φ (U.w336998 i).1)
        (w617739 (h.w683382 p) U.s.v749107 (A • (w590413 h.toExt).φ (U.w336998 i).2))| ≤ U.r * √(2 * (U.e + U.κ)) + U.ε := by
    rw [← hg]; exact hst
  have w163277 : dist (A • σ • (w590413 h.toExt).φ (k • w)) (A • (A⁻¹ • w855427)) ≤ U.θ := by rw [w279884]; exact w441784
  have w688955 : w225675 (σ • (w590413 h.toExt).φ (k • w)) ≤ ρ := by rw [w858299]; exact w409265
  have w752278 := w383301.w716376 U.s.w296547 w117776 w896554 mU hU₀ w487940 hwc w492105 w116464 w163277 w688955 w157649 U.w890118.le hA1
  have w815496 : ∀ Z : h.W.M.F, (h.w167406 p).w640331 σ (w617739 (h.w683382 p) U.s.v749107 Z) = w617739 (h.w683382 p) U.s.v749107 (σ • Z) := by
    intro Z
    rw [w750911 (h.w683382 p) (h.w167406 p) (⟨h.W.act, h.W.w610832⟩ : w322504.w696799 (w354531 v642603) h.W.M)
      (by intro g' κ _ S; exact h.w774904 p g' S) σ U.s.v749107 Z, w796220]
    rfl
  have hb : ∀ (Y : h.W.M.F) (m : (h.w683382 p).T.tow738040.X),
      (h.w683382 p).v485645.b Y m = (h.w683382 p).v485645.b (σ • Y) ((h.w167406 p).w640331 σ m) :=
    fun Y m => (w982185.w115964 h p σ Y m).symm
  have e1 : (h.w683382 p).v485645.b ((w590413 h.toExt).φ (k • y))
      (w617739 (h.w683382 p) U.s.v749107 (A • ((w590413 h.toExt).φ (k • u) ⊞₂ (w590413 h.toExt).φ (k • w)))) =
      (h.w683382 p).v485645.b (σ • (w590413 h.toExt).φ (k • y)) (w617739 (h.w683382 p) U.s.v749107
        (A • (σ • (w590413 h.toExt).φ (k • u) ⊞₂ σ • (w590413 h.toExt).φ (k • w)))) := by
    rw [hb, w815496, w383301.w487591 h.toExt]
  have e2 : (h.w683382 p).v485645.b ((w590413 h.toExt).φ (k • y))
      (w617739 (h.w683382 p) U.s.v749107 (A • (w590413 h.toExt).φ (k • u))) =
      (h.w683382 p).v485645.b (σ • (w590413 h.toExt).φ (k • y)) (w617739 (h.w683382 p) U.s.v749107
        (A • σ • (w590413 h.toExt).φ (k • u))) := by
    rw [hb, w815496, w383301.w685402 h.toExt]
  have w644256 : ∀ x : h.W.M.F, U.s.v963957.b y (U.s.v963957.v885041 x) = U.s.v963957.b (k • y) (U.s.v963957.v885041 (k • x)) :=
    fun x => by rw [w920300.w379801.w275783 U.s.v963957 k x, w920300.w379801.w115964 U.s.v963957 k y]
  have hvol : ∀ x : h.W.M.F, U.s.v963957.w907786 (U.s.v963957.v885041 x) = 0 := fun x => by
    show U.s.v963957.v485645.w907786 (U.s.v963957.v485645.w893878 x.w219048) = 0
    rw [w357961.w877358.w023221]
    exact w560912.w432460 (w553956.w136977 h.toExt) x
  rw [w644256, w644256, w383301.w487591 h.toExt, w383301.w685402 h.toExt,
    U.s.w782472 (k • y) (hvol _), U.s.w782472 (k • y) (hvol _), U.s.w262975, U.s.w262975, w024544, w159979,
    hg, e1, e2]
  have key : 0 ≤ (A : ℝ) * U.θ * (6 * ρ + 5 * U.θ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg A) U.w890118.le) (by linarith [U.w890118])
  linarith [w752278, hst', hγ, key]

end v232698

end w920300.w196431
