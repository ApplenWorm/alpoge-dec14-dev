module

public import P.M44821
public import P.M45585
public import P.M21962
public import P.M25131
public import P.M10674
public import P.M52114
public import P.M90368
public import P.M88122

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

namespace w283651

section Cone

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w790865 (x : X) : w225675 x = dist 0 x := by
  have e := w809199 (0 : X) x
  rw [w305512] at e
  exact e.symm

theorem w572884 (x y : X) : w225675 x ≤ w225675 y + dist x y := by
  rw [w790865, w790865]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem w342624 (x y : X) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have e := w933315 x y 0 0
  rw [w305512, dist_comm (x ⊞₂ y), ← w790865, dist_comm x, dist_comm y, ← w790865,
    ← w790865] at e
  exact e

end Cone

section w844011

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X] (S : w907395 𝔏 X)

theorem w717739 {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : w560912 𝔏} (hy : w106374 y)
    (hy' : w106374 y') : |S.w464261 n y m - S.w464261 n y' m| ≤ dist y y' * dist m n := by
  have e := S.w200129 m hm n hn y y' hy hy'
  have h1 : S.w464261 n y m - S.w464261 n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold w907395.w464261; ring
  rw [h1]
  exact e

theorem w520865 {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : w560912 𝔏} (hy : w106374 y) :
    |S.w464261 n y m - S.w464261 n y m'| ≤ w225675 y * dist m m' := by
  have e := S.w200129 m hm m' hm' y 0 hy w560912.w745794
  rw [S.w384365 m hm, S.w384365 m' hm'] at e
  have h1 : S.w464261 n y m - S.w464261 n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold w907395.w464261; ring
  rw [h1, w790865, dist_comm 0 y]
  exact e

end w844011

section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem w177002 (g : w354531 v642603) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [w058570.v050755]
  exact h.W.w648701 g x y

theorem w562445 (g : w354531 v642603) (x : h.W.M.F) : (g • x).v463997 = x.v463997 := by
  simp only [w058570.v050755]
  exact h.W.w882102 g x

theorem w868239 (g : w354531 v642603) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.w342734 g).dist_eq x y

theorem w872383 (g : w354531 v642603) : g • (0 : h.W.M.F) = 0 := by
  rw [w058570.v050755]
  exact h.W.w396783 g

theorem w960837 (g : w354531 v642603) (x : h.W.M.F) : w225675 (g • x) = w225675 x := by
  rw [w790865, w790865]
  conv_lhs => rw [← w872383 g]
  exact w868239 g 0 x

theorem w393404 (g : w354531 v642603) {y : h.W.M.F} {R : ℝ} (hy : w032032 y R) : w032032 (g • y) R :=
  ⟨by rw [w058570.v050755, h.W.w372066, hy.1]; simp,
    fun a ha => by rw [w058570.v050755, h.W.w372066, hy.2 a ha]; simp⟩

theorem w932660 {K : Finset v642603} {x : h.W.M.F} (hx : w964890 K x) (c : ℝ≥0) :
    w964890 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [w058570.v050755] at e ⊢
  rw [w058570.w527087, e]

theorem w529532 (g : w354531 v642603) (x : h.W.M.F) : g • x.w219048 = (g • x).w219048 := by
  simp only [w058570.v050755]
  unfold w560912.w219048
  rw [h.W.w136304, h.W.w882102]

theorem w390873 (g : w354531 v642603) (S : h.W.M.Sub Unit) :
    g • w560912.v777704 S = w560912.v777704 ((h.W.act.hom g).app Unit S) := by
  rw [w058570.v050755]
  exact w778365 (h.W.act.hom g) (h.W.w610832 g Unit) S

theorem w789191 (g : w354531 v642603) (x : h.W.M.F) (a : ℝ) :
    g • (w560912.v777704 (x.step a)).w219048 = (w560912.v777704 ((g • x).step a)).w219048 := by
  rw [w529532, w390873, w058570.v050755 _ g x, h.W.w372066]

theorem w019452 {J : Finset v642603} {x : h.W.M.F} (hx : w964890 J x) (a : ℝ) :
    w964890 J (w560912.v777704 (x.step a)).w219048 := by
  intro g I' hg hd
  rw [w789191, hx g I' hg hd]

theorem w792627 (S : h.W.M.Sub Unit) : w225675 (w560912.v777704 S).w219048 ≤ 1 / 2 := by
  have hm : v296260 (h.W.M.Sub Unit) = 1 := h.W.mass
  have e1 := w560912.w643623 hm (w560912.v777704 S)
  have e2 : w225675 (w560912.v777704 S) ^ 2 = (w560912.v777704 S).v463997 := by rw [w560912.w626534, w560912.w489059]
  have h0 := w603083 (w560912.v777704 S).w219048
  nlinarith [sq_nonneg ((w560912.v777704 S).v463997 - 1 / 2)]

theorem w575774 : ∀ l : List h.W.M.F, (∀ z ∈ l, ∃ I : Finset v642603, w964890 I z) →
    ∃ J : Finset v642603, ∀ z ∈ l, w964890 J z
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, w513829⟩ := w575774 l (fun z hz => hl z (by simp [hz]))
    refine ⟨I ∪ J, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hI.mono Finset.subset_union_left
    · exact (w513829 z hz).mono Finset.subset_union_right

theorem w048036 (x y : h.W.M.F) : (w590413 h).φ (x ⊞₂ y) = (w590413 h).φ x ⊞₂ (w590413 h).φ y :=
  w322504.w127528 (v879687 (w203095 h)) (fun A => w971034 (w203095 h) Unit A) x y

theorem w110279 (x y : h.W.M.F) : dist ((w590413 h).φ x) ((w590413 h).φ y) = dist x y :=
  (w322504.w483992 (v879687 (w203095 h)) (fun A => w971034 (w203095 h) Unit A)).dist_eq x y

theorem w271684 : (w590413 h).φ 0 = 0 :=
  w322504.w608777 (v879687 (w203095 h)) (fun A => w971034 (w203095 h) Unit A)

theorem w911564 (x : h.W.M.F) : ((w590413 h).φ x).v463997 = x.v463997 := by
  have e := w322504.w186187 (v879687 (w203095 h)) (fun A => w971034 (w203095 h) Unit A) x
  unfold w560912.v463997
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem w302094 (x : h.W.M.F) : w225675 ((w590413 h).φ x) = w225675 x := by
  rw [w790865, w790865]
  conv_lhs => rw [← w271684 (h := h)]
  exact w110279 0 x

end Ext

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L}

def w468274 (h : v166225 L) : w322504.w696799 (w354531 v642603) h.W.M := ⟨h.W.act, h.W.w610832⟩

theorem w313787 {Λ : (h.w683382 p).T.tow738040.X} (σ : w354531 v642603) (hσ : (h.w167406 p).w640331 σ Λ = Λ)
    (Y X : h.W.M.F) :
    (v640539.w435195 (h.w683382 p)).w464261 Λ (σ • Y) ((v640539.w435195 (h.w683382 p)).R Λ (σ • X)) =
      (v640539.w435195 (h.w683382 p)).w464261 Λ Y ((v640539.w435195 (h.w683382 p)).R Λ X) := by
  have hR : (v640539.w435195 (h.w683382 p)).R Λ (σ • X) =
      (h.w167406 p).w640331 σ ((v640539.w435195 (h.w683382 p)).R Λ X) := by
    show w617739 (h.w683382 p) Λ (σ • X) = (h.w167406 p).w640331 σ (w617739 (h.w683382 p) Λ X)
    rw [w750911 (h.w683382 p) (h.w167406 p) (w468274 h) (h.w774904 p) σ Λ X, hσ]
    rfl
  have hb : ∀ n, (v640539.w435195 (h.w683382 p)).b (σ • Y) ((h.w167406 p).w640331 σ n) =
      (v640539.w435195 (h.w683382 p)).b Y n := fun n => v166225.w115964 h p σ Y n
  have w644505 : (v640539.w435195 (h.w683382 p)).b (σ • Y) Λ = (v640539.w435195 (h.w683382 p)).b Y Λ := by
    have e := hb Λ
    rwa [hσ] at e
  unfold w907395.w464261
  rw [hR, hb, w644505]

theorem w638379 (s : v750023 h p) (Y X : h.W.M.F) :
    s.v963957.b Y (s.v963957.v885041 X) = (v640539.w435195 (h.w683382 p)).w464261 s.v749107 ((w590413 h.toExt).φ Y)
      ((v640539.w435195 (h.w683382 p)).R s.v749107 ((w590413 h.toExt).φ X)) := by
  have w573381 : s.v963957.w907786 (s.v963957.v885041 X) = 0 := by
    show s.v963957.v485645.w907786 (s.v963957.v485645.w893878 X.w219048) = 0
    have hm : v296260 (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [w877358.w023221, w560912.w432460 hm]
  rw [s.w782472 Y w573381, s.w262975 X]
  rfl

theorem w427660 (s : v750023 h p) (X : h.W.M.F) : s.v963957.v885041 X = s.v963957.v885041 X.w219048 := by
  have hm : v296260 (h.W.M.Sub Unit) = 1 := h.W.mass
  show s.v963957.v485645.w893878 X.w219048 = s.v963957.v485645.w893878 X.w219048.w219048
  rw [w560912.w549154 hm]

end Block

end w283651

namespace w706345

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem v791119 (U : v232698 h p ℓ A ρ o) (hρ : 1 ≤ ρ) {c : ℝ}
    (hc : (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 9 * U.θ * (ρ + U.θ + 1) ≤ c) :
    ∀ y u : h.W.M.F, (y, u) ∈ w038703 h.toExt ℓ o → ∀ z v : h.W.M.F, v721114 h.toExt ρ z →
      w355524 h.toExt {y} {z, v} → ∀ a : ℝ,
        U.s.v963957.b (y ⊞₂ z) (U.s.v963957.v885041 (w560912.v777704 (v.step a))) ≤
          U.s.v963957.b z (U.s.v963957.v885041 (w560912.v777704 (v.step a))) + c := by
  intro y u w003997 z v hz hap a
  obtain ⟨hy0, -, i, g, hyg, -⟩ := w003997
  obtain ⟨k, I, J, w513829, -, hA, hB⟩ := w945056 h.toExt hap g⁻¹ U.I₀
  obtain ⟨w026327, -⟩ := hA y (by simp)
  have w881811 : w964890 J (k • z) := hB z (by simp)
  have hkv : w964890 J (k • v) := hB v (by simp)
  have hm : v296260 (h.W.M.Sub Unit) = 1 := h.W.mass
  have w401770 : 0 ≤ ρ := by linarith
  have w965683 : 0 ≤ U.θ := U.w890118.le
  have w994600 : ∀ Y X : h.W.M.F,
      U.s.v963957.b (k • Y) (U.s.v963957.v885041 (k • X)) = U.s.v963957.b Y (U.s.v963957.v885041 X) := fun Y X => by
    rw [w920300.w379801.w275783, w920300.w379801.w115964]
  rw [w283651.w427660 U.s (w560912.v777704 (v.step a)), ← w994600 (y ⊞₂ z), ← w994600 z,
    w283651.w177002, w283651.w789191, w283651.w638379,
    w283651.w638379, w283651.w048036]
  have w922698 : (k • z).v463997 = 0 := by rw [w283651.w562445]; exact hz.1
  have w271016 : w964890 J (w560912.v777704 ((k • v).step a)).w219048 := w283651.w019452 hkv a
  have w333408 : (w560912.v777704 ((k • v).step a)).w219048.v463997 = 0 := w560912.w432460 hm _
  have w827369 : w225675 (w560912.v777704 ((k • v).step a)).w219048 ≤ 1 / 2 := w283651.w792627 _
  obtain ⟨z₂, w694880, w816663, w217217, w567272⟩ := w866923 h.toExt w922698 w881811 U.w890118
  obtain ⟨w₂, w415747, w350987, w451378, w099666⟩ := w866923 h.toExt w333408 w271016 U.w890118
  obtain ⟨J₀, hJ₀⟩ := w283651.w575774 U.s.w846178
    (fun z hz => (U.s.w278090 z hz).imp fun _ hI => hI.2)
  obtain ⟨σ, w796220, w673898, w196975, w965006, -, w382417⟩ := w469682 U.s J₀ hJ₀ w513829.symm
  obtain ⟨w494796, w564648⟩ := (w590413 h.toExt).spec J
  have w278090 : ∀ x : h.W.M.F, w964890 J x → w106374 x → w636320 x → w225675 x ≤ ρ + U.θ →
      w106374 (σ • (w590413 h.toExt).φ x) ∧ w636320 (σ • (w590413 h.toExt).φ x) ∧
        w225675 (σ • (w590413 h.toExt).φ x) ≤ ρ + U.θ ∧
        ∀ c : ℝ≥0, c * (ρ + U.θ) ≤ U.r' → c • (σ • (w590413 h.toExt).φ x) ∈ w094200 h.toExt U.r' := by
    intro x hxJ hxc hxb hxn
    obtain ⟨a, ha⟩ := hxb
    have w040329 : w106374 (σ • (w590413 h.toExt).φ x) := by
      show (σ • (w590413 h.toExt).φ x).v463997 = 0
      rw [w283651.w562445, w283651.w911564]
      exact hxc
    have w279451 : w032032 (σ • (w590413 h.toExt).φ x) a := by
      refine w283651.w393404 σ ?_
      rw [w564648 x hxJ]
      exact w283651.w393404 w494796 ha
    have w733626 : w225675 (σ • (w590413 h.toExt).φ x) ≤ ρ + U.θ := by
      rw [w283651.w960837, w283651.w302094]
      exact hxn
    refine ⟨w040329, ⟨a, w279451⟩, w733626, fun c hc => ⟨w907395.w721383 w040329 c, ⟨c * a, w279451.smul c⟩, ?_, w196975,
      w965006, w283651.w932660 (w382417 x hxJ) c⟩⟩
    rw [w903466.w889675]
    exact (mul_le_mul_of_nonneg_left w733626 c.2).trans hc
  have w086248 : w225675 z₂ ≤ ρ + U.θ := by
    linarith [w283651.w572884 z₂ (k • z), w283651.w960837 k z, hz.2,
      dist_comm z₂ (k • z)]
  have w138982 : w225675 w₂ ≤ ρ + U.θ := by
    linarith [w283651.w572884 w₂ (w560912.v777704 ((k • v).step a)).w219048,
      dist_comm w₂ (w560912.v777704 ((k • v).step a)).w219048]
  obtain ⟨w418199, w563488, w305056, w050404⟩ := w278090 z₂ w217217 w694880 w816663 w086248
  obtain ⟨w478354, -, w753775, w201644⟩ := w278090 w₂ w451378 w415747 w350987 w138982
  have w313712 : ((1 : ℝ≥0) : ℝ) * (ρ + U.θ) ≤ U.r' := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast U.w904357
    rw [NNReal.coe_one, one_mul]
    nlinarith [U.w349825]
  have hp : ((w590413 h.toExt).φ (U.w336998 i).1, (1 : ℝ≥0) • (0 : h.W.M.F)) ∈ U.w682678 := by
    rw [one_smul]; exact (U.mem i).2.2.2
  have hst := w907395.v240138.v121055 (v640539.w435195 (h.w683382 p)) U.s.w296547 U.w050415 U.w439389 U.adm
    (ρ := ρ + U.θ) hp w560912.w745794 w418199 w563488 w305056 w478354 w753775 (w201644 1 w313712) U.w162176
    (w050404 U.t U.w318159) U.w174030 U.w963999
  have w221876 : (v640539.w435195 (h.w683382 p)).R U.s.v749107 ((1 : ℝ≥0) • (0 : h.W.M.F)) = U.s.v749107 := by
    rw [one_smul]; exact (v640539.w435195 (h.w683382 p)).w779143 _ U.s.w296547
  have hg0 : (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 ((w590413 h.toExt).φ (U.w336998 i).1) U.s.v749107 = 0 := by
    unfold w907395.w464261; ring
  rw [w221876, hg0, one_smul, w305512, NNReal.coe_one, one_mul] at hst
  have w640473 : σ • (w590413 h.toExt).φ (U.w336998 i).1 = (w590413 h.toExt).φ (U.w336998 i).1 :=
    w673898 _ (U.w119464 i).1
  have e1 : (w590413 h.toExt).φ (U.w336998 i).1 ⊞₂ σ • (w590413 h.toExt).φ z₂ =
      σ • ((w590413 h.toExt).φ (U.w336998 i).1 ⊞₂ (w590413 h.toExt).φ z₂) := by
    rw [w283651.w177002, w640473]
  rw [e1, w283651.w313787 σ w796220, w283651.w313787 σ w796220] at hst

  have w866065 : U.s.v749107 ∈ (v640539.w435195 (h.w683382 p)).Z := (v640539.w435195 (h.w683382 p)).w270493 U.s.w296547
  have w746955 : ∀ {x x' : h.W.M.F}, w106374 x → w106374 x' → w106374 (x ⊞₂ x') := fun hx hx' => by
    unfold w106374 at *
    rw [w560912.w115079, hx, hx', add_zero]
  have w162877 : ∀ {x : h.W.M.F}, x.v463997 = 0 → w106374 ((w590413 h.toExt).φ x) := fun hx => by
    show ((w590413 h.toExt).φ _).v463997 = 0
    rw [w283651.w911564]; exact hx
  have w802827 : w106374 ((w590413 h.toExt).φ (U.w336998 i).1) := (U.w439389.1 _ (U.mem i).1).1
  have w864565 : w106374 ((w590413 h.toExt).φ (k • y)) := w162877 (by rw [w283651.w562445]; exact hy0)
  have w598711 : w106374 ((w590413 h.toExt).φ (k • z)) := w162877 w922698
  have w867852 : w106374 ((w590413 h.toExt).φ z₂) := w162877 w694880
  have w913336 : w106374 ((w590413 h.toExt).φ (w560912.v777704 ((k • v).step a)).w219048) := w162877 w333408
  have w685890 : w106374 ((w590413 h.toExt).φ w₂) := w162877 w415747
  have hM := (v640539.w435195 (h.w683382 p)).w107474 _ U.s.w296547 _ w913336
  have hM₂ := (v640539.w435195 (h.w683382 p)).w107474 _ U.s.w296547 _ w685890
  have w069117 : dist ((v640539.w435195 (h.w683382 p)).R U.s.v749107
      ((w590413 h.toExt).φ (w560912.v777704 ((k • v).step a)).w219048)) U.s.v749107 ≤ 1 / 2 := by
    rw [(v640539.w435195 (h.w683382 p)).w399060 _ U.s.w296547 _ w913336, w283651.w302094]
    exact w827369
  have w264382 : dist ((v640539.w435195 (h.w683382 p)).R U.s.v749107 ((w590413 h.toExt).φ w₂)) U.s.v749107 ≤
      1 / 2 + U.θ := by
    rw [(v640539.w435195 (h.w683382 p)).w399060 _ U.s.w296547 _ w685890, w283651.w302094]
    linarith [w283651.w572884 w₂ (w560912.v777704 ((k • v).step a)).w219048,
      dist_comm w₂ (w560912.v777704 ((k • v).step a)).w219048]
  have w035225 : dist ((v640539.w435195 (h.w683382 p)).R U.s.v749107
      ((w590413 h.toExt).φ (w560912.v777704 ((k • v).step a)).w219048))
      ((v640539.w435195 (h.w683382 p)).R U.s.v749107 ((w590413 h.toExt).φ w₂)) ≤ U.θ :=
    ((v640539.w435195 (h.w683382 p)).w450948 _ U.s.w296547 _ _ w913336 w685890).trans
      (by rw [w283651.w110279]; exact w099666)
  have w492105 : dist ((w590413 h.toExt).φ (k • y)) ((w590413 h.toExt).φ (U.w336998 i).1) ≤ U.θ := by
    rw [w283651.w110279, w026327, ← w283651.w868239 g, smul_inv_smul]
    have h1 : dist y (g • (ℓ i).1) ≤ o := hyg
    have h3 : dist (g • (ℓ i).1) (g • (U.w336998 i).1) = dist (U.w336998 i).1 (ℓ i).1 := by
      rw [w283651.w868239, dist_comm]
    linarith [dist_triangle y (g • (ℓ i).1) (g • (U.w336998 i).1), (U.w305471 i).1]
  have w517678 : dist ((w590413 h.toExt).φ (k • z)) ((w590413 h.toExt).φ z₂) ≤ U.θ :=
    (w283651.w110279 _ _).trans_le w567272
  have w758750 : w225675 ((w590413 h.toExt).φ (U.w336998 i).1) ≤ ρ := by
    rw [w283651.w302094]; exact (U.norm_le i).1
  have w907402 : w225675 ((w590413 h.toExt).φ (k • z)) ≤ ρ := by
    rw [w283651.w302094, w283651.w960837]; exact hz.2
  have w902925 : w225675 ((w590413 h.toExt).φ z₂) ≤ ρ + U.θ := (w283651.w302094 _).trans_le w086248
  have w537118 := (w283651.w717739 (v640539.w435195 (h.w683382 p)) w866065 hM (w746955 w864565 w598711)
    (w746955 w802827 w867852)).trans (mul_le_mul ((w933315 _ _ _ _).trans (add_le_add w492105 w517678)) w069117
      dist_nonneg (by linarith))
  have w582664 := (w283651.w520865 (v640539.w435195 (h.w683382 p)) (n := U.s.v749107) hM hM₂
    (w746955 w802827 w867852)).trans (mul_le_mul ((w283651.w342624 _ _).trans (add_le_add w758750 w902925))
      w035225 dist_nonneg (by linarith))
  have sc := (w283651.w717739 (v640539.w435195 (h.w683382 p)) w866065 hM₂ w867852 w598711).trans
    (mul_le_mul ((dist_comm _ _).le.trans w517678) w264382 dist_nonneg w965683)
  have sd := (w283651.w520865 (v640539.w435195 (h.w683382 p)) (n := U.s.v749107) hM₂ hM
    w598711).trans (mul_le_mul w907402 ((dist_comm _ _).le.trans w035225) dist_nonneg w401770)
  have key : (U.θ + U.θ) * (1 / 2) + (ρ + (ρ + U.θ)) * U.θ + U.θ * (1 / 2 + U.θ) + ρ * U.θ ≤
      9 * U.θ * (ρ + U.θ + 1) := by
    nlinarith [mul_nonneg w965683 w401770, mul_nonneg w965683 w965683]
  linarith [(abs_le.1 w537118).1, (abs_le.1 w537118).2, (abs_le.1 w582664).1, (abs_le.1 w582664).2, (abs_le.1 sc).1,
    (abs_le.1 sc).2, (abs_le.1 sd).1, (abs_le.1 sd).2]

end w706345
end w920300.w196431
