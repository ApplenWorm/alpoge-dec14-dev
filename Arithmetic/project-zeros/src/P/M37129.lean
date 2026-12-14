module
public import P.M46995
public import P.M00577

public import P.M46995
public import P.M00577
public import P.M57069
public import P.M44379
public import P.M81233
public import P.M05742
public import P.M31794
public import P.M33499
public import P.M18887
public import P.M90316
public import P.M08575
public import P.M62551
public import P.M36193
public import P.M70192
public import P.M90292
public import P.M50030
public import P.M19375
public import P.M13093

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w082010
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}

private theorem w623155 (a b : w228079 r) : 0 ≤ w183652 p 1 a b := by
  unfold w183652 w883580.Cone.v376252 w025060
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun μ => ?_
  positivity

private theorem w419870 {a : w228079 r} (ha : w192414 1 a) (ι : ℕ ↪ ℕ) (w : v617641) :
    w225675 (w497057 S 1 a (w931268 ι r) w) ^ 2 = w183652 p 1 a a := by
  have hU : w369767 (w931268 (p := p) ι r) := w204877.w885789 (ι := ι)
  rw [← w206583]
  exact w157749 S ha ha hU w

private theorem w421638 (hW : w883580.w356041) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ v383305 p)
    (w112801 : v364617 p (w868153 U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → v617641} (hℓ : ∀ v, (ℓ v).v500975 p = v)
    {a : w228079 r} (ha : w192414 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : v617641) {y : W.M.F}
    (hy : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w932892 W y) :
    w105516 (w710052 S U lam ι r ℓ) (w497057 S 1 a (w931268 ι r) w ⊞₂ y) ∧
      w560912.w746031 (S.w379132 (w868153 U) lam ι 0 (r + 1)) (S.w975828 (w868153 U) ι (low p 0 (r + 1)))
        (w497057 S 1 a (w931268 ι r) w ⊞₂ y) := by
  refine ⟨?_, w699014.w867545 (S.w358224 (ι := ι) w112801 0 (r + 1)).1.symm
    (w561350 S hW hUo hUI w112801 ha haU w) (w035148 S hW hUo hUI w112801 hy)⟩
  have h1 := w367087 S (ι := ι) hW hUo hUI w112801 hℓ ha haU w
  have h2 := w017915 S (ι := ι) (r := r) hW hUo hUI w112801 hℓ hy
  have hT := w986198 S (ι := ι) (r := r) hW hUo hUI w112801 hℓ
  rw [w711531.w548114 (p := p)] at h1 h2 ⊢
  have w254759 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    intro h
    exact zero_ne_one (OnePoint.coe_injective h)
  have w806280 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have w645714 : ((1 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 1
  exact ⟨w699014.w867545 (hT.w224517 _ _ w254759) h1.1 h2.1, w699014.w867545 (hT.w224517 _ _ w806280) h1.2.1 h2.2.1,
    w699014.w867545 (hT.w224517 _ _ w645714) h1.2.2 h2.2.2⟩

private theorem w781674 (hW : w883580.w356041) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p)
    (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → v617641} (hℓ : ∀ v, (ℓ v).v500975 p = v) {a : w228079 r} (ha : w192414 1 a)
    (w741467 : w518834 p a) (w v : OnePoint (ZMod p)) :
    0 ≤ w530770 (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ w)) (w497057 S 1 a (w931268 ι r) (ℓ v)) := by
  have hU : w369767 (w931268 (p := p) ι r) := w204877.w885789 (ι := ι)
  have hUT := w204877.w100935 (r := r) hW hUo hUI
  by_cases hwv : w = v
  · subst hwv
    rw [w157749 S hUT ha hU]
    exact w623155 _ _
  · have hc : v617641.v500975 p (ℓ v) ≠ v617641.v500975 p (ℓ w) := by rw [hℓ, hℓ]; exact Ne.symm hwv
    rw [w995349 S hUT ha w204877.w773092.1                             w741467 hU hc]
    exact w623155 _ _

private theorem v629579 (hW : w883580.w356041) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ v383305 p)
    (w112801 : v364617 p (w868153 U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → v617641} (hℓ : ∀ v, (ℓ v).v500975 p = v)
    (N : Finset (OnePoint (ZMod p))) {w433116 : OnePoint (ZMod p) → w228079 r} (hr : ∀ v, w192414 1 (w433116 v))
    (w204459 : ∀ v, ∀ i j, ∀ μ ∈ U, w433116 v i j μ = 0) (hrf : ∀ v, w518834 p (w433116 v))
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w932892 W (y v))
    (δ σ : ℝ≥0) (w s : OnePoint (ZMod p)) :
    w530770 (w497057 S 1 (w073573 r U δ σ) (w931268 ι r) (ℓ w))
      (v812354 p N (fun v => w497057 S 1 (w433116 v) (w931268 ι r) (ℓ v) ⊞₂ y v) s) = 0 := by
  set x : OnePoint (ZMod p) → W.M.F := fun v => w497057 S 1 (w433116 v) (w931268 ι r) (ℓ v) ⊞₂ y v with w099048
  set Y := v812354 p N x s with w850221
  set w975828 := S.w975828 (w868153 U) ι (low p 0 (r + 1)) with w925197
  set w899990 := S.w379132 (w868153 U) lam ι 0 (r + 1) with w405996
  have hU : w369767 (w931268 (p := p) ι r) := w204877.w885789 (ι := ι)
  obtain ⟨w339905, w815254, w452441⟩ := S.w358224 (ι := ι) w112801 0 (r + 1)
  have w811480 : w964890 (w490805 (p ^ (0 + 1)) ι (r + 1)) w975828 := w816222.w280326 S w112801.pf le_rfl
  have w830813 : w521195 w975828 := by
    rw [w925197, w816222.w267166 S w112801.pf]
    exact (w816222.w122478 (fun l => w816222.w182975 S w112801.pf (w816222.w575947 l)) (r + 1)).1
  have w825371 : w975828 ⊞₂ w899990 = 0 := w339905
  have w704327 : w899990 ⊞₂ w975828 = 0 := by rw [w661912]; exact w825371
  have w378092 : ∀ v ∈ N, w530770 (x v) w975828 = 0 ∧ w530770 (x v) w899990 = 0 := by
    intro v w573381
    obtain ⟨-, w286368, hyz⟩ := w838467 (w352282.w309608 w339905) ⟨w815254, w352282.w078698.2 w452441⟩
      ⟨w830813, w352282.w078698.2 w811480⟩ (hy v w573381)
    have t1 := w920300.w150398.w617264 S (ι := ι) w112801 (hr v) (w204459 v) (ℓ v)
    have t2 := w920300.w150398.w165925 S (ι := ι) w112801 (hr v) (w204459 v) (ℓ v)
    change 0 ≤ w530770 (w497057 S 1 (w433116 v) (w931268 ι r) (ℓ v)) w975828 at t1
    change 0 ≤ w530770 (w497057 S 1 (w433116 v) (w931268 ι r) (ℓ v)) w899990 at t2
    have w747348 := w828581 w975828 (w497057 S 1 (w433116 v) (w931268 ι r) (ℓ v)) (y v)
    have w583709 := w828581 w899990 (w497057 S 1 (w433116 v) (w931268 ι r) (ℓ v)) (y v)
    have o := w677269 w825371 (x v)
    rw [w044525 w975828, w044525 w975828, w044525 w975828] at w747348
    rw [w044525 w899990, w044525 w899990, w044525 w899990] at w583709
    rw [w044525] at w286368 hyz
    constructor <;> linarith
  have w482913 : w530770 Y w975828 = 0 := w159237.w814126 w825371 w378092 s
  have w515559 : w530770 Y w899990 = 0 := w159237.w814126 w704327 (fun v w573381 => (w378092 v w573381).symm) s
  obtain ⟨w', hw'⟩ : ∃ w' : OnePoint (ZMod p), w' ≠ w := by
    by_cases hs : w = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, Ne.symm hs⟩
  have w167635 : ∀ u : OnePoint (ZMod p), ∀ v ∈ N, 0 ≤ w530770 (x v) (w204877.v749107 S U lam ι r (ℓ u)) := by
    intro u v w573381
    have e1 := w781674 S hW hUo hUI ι hℓ (hr v) (hrf v) u v
    have e2 : w530770 (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ u)) (y v) = 0 :=
      w887121 (w328026 S (w204877.w100935 hW hUo hUI) hU _) (w458888.w086398 S (w204877.w100935 hW hUo hUI) ι _)
        (hy v w573381)
    have w747348 := w828581 (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ u)) (w497057 S 1 (w433116 v) (w931268 ι r) (ℓ v)) (y v)
    have w583709 := w828581 (x v) (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ u)) (((r : ℝ≥0) / 2) • w899990)
    rw [w659468, (w378092 v w573381).2, mul_zero] at w583709
    rw [w044525 (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ u)) (x v)] at w747348
    change _ ≤ w530770 (x v) (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • w899990) at w583709
    have : w530770 (x v) (w204877.v749107 S U lam ι r (ℓ u)) =
        w530770 (x v) (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • w899990) := rfl
    linarith
  have w394419 : v617641.v500975 p (ℓ w) ≠ v617641.v500975 p (ℓ w') := by rw [hℓ, hℓ]; exact Ne.symm hw'
  have w854946 : w204877.v749107 S U lam ι r (ℓ w) ⊞₂ w204877.v749107 S U lam ι r (ℓ w') = 0 :=
    w204877.w852526 S hW hUo hUI w112801 w394419
  have w531688 : w530770 Y (w204877.v749107 S U lam ι r (ℓ w)) = 0 := by
    refine w159237.w814126 w854946 (fun v w573381 => ?_) s
    have a1 := w167635 w v w573381
    have a2 := w167635 w' v w573381
    have o := w677269 w854946 (x v)
    constructor <;> linarith
  have w210009 : w478944 w899990 w975828 Y := by
    have hk := w028698 (C := N) (z := x) (w560912.w880964.symm w339905)
      (fun v w573381 => (w421638 S hW hUo hUI w112801 ι hℓ (hr v) (w204459 v) (ℓ v) (hy v w573381)).2) s
    exact (w560912.w880964.w584887 (w560912.w880964.symm w339905) Y).1 hk
  have w714537 : w478944 w899990 w975828 (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ w)) :=
    (w560912.w880964.w584887 (w560912.w880964.symm w339905) _).1 (w204877.w415094 S hW hUo hUI w112801 (ℓ w))
  have w122392 : w530770 Y (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ w)) = 0 := by
    have h := w478944.w828581 (w586972 w704327 ((r : ℝ≥0) / 2)) (w714537.v391426 _) (w210009.v391426 _)
    have e : w530770 Y (w204877.v749107 S U lam ι r (ℓ w)) =
        w530770 Y (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ w) ⊞₂ ((r : ℝ≥0) / 2) • w899990) := rfl
    rw [← e, w531688, w659468, w515559, mul_zero, add_zero] at h
    exact h.symm
  rw [w458888.w061184 S hW hUo hUI w112801 ι δ σ (ℓ w), w044525]
  have h := w478944.w828581 (w586972 w825371 (σ - δ * (r : ℝ≥0) / 2)) ((w714537.symm.smul δ).v391426 _)
    (w210009.symm.v391426 _)
  rw [h, w659468, w659468, w122392, w482913, mul_zero, mul_zero, add_zero]

theorem w723529 (hW : w883580.w356041) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ v383305 p ∧ ∃ lam : ℝ≥0, v364617 p (w868153 (U k)) lam)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p)))
    (a b : OnePoint (ZMod p) → κ → ℝ≥0) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v)
    {Δ : Type} {Z' : w131897 → Δ} (hZ' : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w490609 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z' (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (∑ k, a v k • w868153 (U k)))
            (w883580.Cone.w398937 1 (∑ k, b v k • w868153 (U k)))) (w931268 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => w883580.Cone.w398937 1 (∑ k, a v k • w868153 (U k)))
        (fun v => w883580.Cone.w398937 1 (∑ k, b v k • w868153 (U k))) 0 + w225675 (v812354 p N y s) ^ 2 := by
  classical
  have hUo : ∀ k, IsOpen (U k) ∧ U k ⊆ v383305 p := fun k => ⟨(hU k).1, (hU k).2.1⟩
  have hoff : ∀ v ∈ N, (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w932892 W (y v) := fun v w573381 => v050344.v187697 (hy v w573381) hZ'
  have w789912 : ∀ (c : κ → ℝ≥0) (T : Finset κ), Measurable (∑ k ∈ T, c k • w868153 (U k)) ∧
      ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, c k • w868153 (U k)) μ ≤ B := fun c T => w458888.w386553 U hUo c T
  have w857782 : ∀ (v : OnePoint (ZMod p)) (T : Finset κ),
      w192414 1 (w029659 r (w883580.Cone.w398937 1 (∑ k ∈ T, a v k • w868153 (U k))) (w883580.Cone.w398937 1 (∑ k ∈ T, b v k • w868153 (U k)))) :=
    fun v T => w458888.w393157 (w789912 (a v) T).1 (w789912 (b v) T).1 (w789912 (a v) T).2 (w789912 (b v) T).2
  have key : ∀ T : Finset κ,
      w225675 (v812354 p N (fun v => w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (∑ k ∈ T, a v k • w868153 (U k)))
        (w883580.Cone.w398937 1 (∑ k ∈ T, b v k • w868153 (U k)))) (w931268 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 =
      ∑ k ∈ T, w183652 p 1 (w073573 r (U k) (w322081 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (w073573 r (U k) (w322081 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) +
        w225675 (v812354 p N y s) ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hU' : w369767 (w931268 (p := p) ι r) := w204877.w885789 (ι := ι)
      have e0 : ∀ v ∈ N, w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (∑ k ∈ (∅ : Finset κ), a v k • w868153 (U k)))
          (w883580.Cone.w398937 1 (∑ k ∈ (∅ : Finset κ), b v k • w868153 (U k)))) (w931268 ι r) (ℓ v) ⊞₂ y v = y v := by
        intro v _
        have ht : w029659 r (w883580.Cone.w398937 1 (∑ k ∈ (∅ : Finset κ), a v k • w868153 (U k)))
            (w883580.Cone.w398937 1 (∑ k ∈ (∅ : Finset κ), b v k • w868153 (U k))) =
            (0 : ℝ≥0) • w029659 r (w883580.Cone.w398937 1 (∑ k ∈ (∅ : Finset κ), a v k • w868153 (U k)))
              (w883580.Cone.w398937 1 (∑ k ∈ (∅ : Finset κ), b v k • w868153 (U k))) := by
          funext i j μ
          simp [w029659, w883580.Cone.w398937]
        rw [ht, w802653 S (w857782 v ∅) 0 hU', w903466.v720974, w661912, w360789]
      rw [w996528 e0 s]
      simp
    | insert k T hk ih =>
      obtain ⟨lam, w112801⟩ := (hU k).2.2
      set w433116 : OnePoint (ZMod p) → w228079 r := fun v => w029659 r (w883580.Cone.w398937 1 (∑ j ∈ T, a v j • w868153 (U j)))
        (w883580.Cone.w398937 1 (∑ j ∈ T, b v j • w868153 (U j))) with w220781
      have hr : ∀ v, w192414 1 (w433116 v) := fun v => w857782 v T
      have w204459 : ∀ v, ∀ i j, ∀ μ ∈ U k, w433116 v i j μ = 0 := by
        intro v i j μ hμ
        simp only [w220781, w029659, w883580.Cone.w398937]
        split_ifs
        · simp only [Pi.add_apply, Pi.smul_apply, w458888.w423901 U hdisj (a v) hk μ hμ,
            w458888.w423901 U hdisj (b v) hk μ hμ, add_zero]
          exact smul_zero _
        · simp
      have hrf : ∀ v, w518834 p (w433116 v) := fun v => w458888.w557334 _ _
      set x : OnePoint (ZMod p) → W.M.F := fun v => w497057 S 1 (w433116 v) (w931268 ι r) (ℓ v) ⊞₂ y v with hx
      have w240005 : ∀ v, w192414 1 (w029659 r (w883580.Cone.w398937 1 (a v k • w868153 (U k))) (w883580.Cone.w398937 1 (b v k • w868153 (U k)))) := by
        intro v
        have h := w857782 v {k}
        simpa using h
      have e1 : ∀ v ∈ N, w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (∑ j ∈ insert k T, a v j • w868153 (U j)))
          (w883580.Cone.w398937 1 (∑ j ∈ insert k T, b v j • w868153 (U j)))) (w931268 ι r) (ℓ v) ⊞₂ y v =
          w497057 S 1 (w029659 r (w883580.Cone.w398937 1 ((fun v => a v k) v • w868153 (U k)))
            (w883580.Cone.w398937 1 ((fun v => b v k) v • w868153 (U k)))) (w931268 ι r) (ℓ v) ⊞₂ x v := by
        intro v w573381
        rw [Finset.sum_insert hk, Finset.sum_insert hk, w458888.w633993]
        exact w458888.w154686 S (w240005 v) (hr v) ι (ℓ v) (hoff v w573381)
      have hkx : ∀ v ∈ N, w105516 (w710052 S (U k) lam ι r ℓ) (x v) := fun v w573381 =>
        (w421638 S hW (hU k).1 (hU k).2.1 w112801 ι hℓ (hr v) (w204459 v) (ℓ v) (hoff v w573381)).1
      have w794563 : ∀ v ∈ N, w560912.w746031 (S.w379132 (w868153 (U k)) lam ι 0 (r + 1)) (S.w975828 (w868153 (U k)) ι (low p 0 (r + 1))) (x v) :=
        fun v w573381 => (w421638 S hW (hU k).1 (hU k).2.1 w112801 ι hℓ (hr v) (w204459 v) (ℓ v) (hoff v w573381)).2
      rw [w996528 e1 s, w704271 S hW (hU k).1 (hU k).2.1 w112801 hℓ N (fun v => a v k) (fun v => b v k) hkx w794563 s,
        w909958, v629579 S hW (hU k).1 (hU k).2.1 w112801 ι hℓ N hr w204459 hrf hoff _ _ _ s, ih,
        w419870 S (w458888.w674230 hW (hU k).1 (hU k).2.1 _ _) ι, Finset.sum_insert hk]
      ring
  have h := key Finset.univ
  have h2 := w458888.w079795 (r := r) U hUo hdisj N a b
  linarith

end w920300.w047857.w082010
