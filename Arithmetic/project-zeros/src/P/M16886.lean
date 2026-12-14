module

public import P.M44821
public import P.M45585
public import P.M21962
public import P.M25131
public import P.M10674
public import P.M52114
public import P.M88122

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

namespace w991202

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

theorem w154732 {Λ : X} (hΛ : Λ ∈ S.w053045) {A : ℝ≥0} {ρ θ E : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {y z u w y' z' u' w' : w560912 𝔏} (w093081 : w106374 y) (w684624 : w106374 z) (w144888 : w106374 u)
    (w364621 : w106374 w) (w426575 : w106374 y') (w062855 : w106374 z') (w307732 : w106374 u') (w817562 : w106374 w')
    (w738747 : dist y y' ≤ θ) (w833574 : dist z z' ≤ θ) (du : dist u u' ≤ θ) (w080424 : dist w w' ≤ θ)
    (ny : w225675 y' ≤ ρ) (w249270 : w225675 u' ≤ ρ) (nz : w225675 z ≤ ρ) (w851052 : w225675 w ≤ ρ)
    (h' : S.w464261 Λ (y' ⊞₂ z') (S.R Λ (A • (u' ⊞₂ w'))) ≤
      S.w464261 Λ y' (S.R Λ (A • u')) + S.w464261 Λ z' (S.R Λ (A • (u' ⊞₂ w'))) + E) :
    S.w464261 Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.w464261 Λ y (S.R Λ (A • u)) + S.w464261 Λ z (S.R Λ (A • (u ⊞₂ w))) +
        (E + A * θ * (20 * ρ + 10 * θ)) := by
  have w512847 : Λ ∈ S.Z := S.w270493 hΛ
  have w246440 : ∀ {a b : w560912 𝔏}, w106374 a → w106374 b → w106374 (a ⊞₂ b) := fun ha hb => by
    unfold w106374 at *
    rw [w560912.w115079, ha, hb, add_zero]
  have cs : ∀ {a : w560912 𝔏}, w106374 a → w106374 (A • a) := fun ha => w907395.w721383 ha A
  have mem : ∀ {a : w560912 𝔏}, w106374 a → S.R Λ a ∈ S.Z := fun ha => S.w107474 Λ hΛ _ ha
  have w821715 : ∀ {a : w560912 𝔏}, w106374 a → dist (S.R Λ (A • a)) Λ = A * w225675 a := fun ha => by
    rw [S.w399060 Λ hΛ _ (cs ha), w903466.w889675]
  have w820570 : ∀ {a b : w560912 𝔏}, w106374 a → w106374 b →
      dist (S.R Λ (A • a)) (S.R Λ (A • b)) ≤ A * dist a b := fun ha hb => by
    rw [← w903466.v039638]
    exact S.w450948 Λ hΛ _ _ (cs ha) (cs hb)
  have n746359 : (0 : ℝ) ≤ A := A.2
  have w663902 : w225675 y ≤ ρ + θ := by linarith [w572884 y y']
  have w846338 : w225675 z' ≤ ρ + θ := by linarith [w572884 z' z, dist_comm z z']
  have w581044 : w225675 (u ⊞₂ w) ≤ 2 * ρ + θ := by
    linarith [w342624 u w, w572884 u u']
  have w101857 : w225675 (u' ⊞₂ w') ≤ 2 * ρ + θ := by
    linarith [w342624 u' w', w572884 w' w, dist_comm w w']
  have w234364 : w225675 (y' ⊞₂ z') ≤ 2 * ρ + θ := by linarith [w342624 y' z']
  have w939372 : dist (y ⊞₂ z) (y' ⊞₂ z') ≤ 2 * θ := by linarith [w933315 y z y' z']
  have w998552 : dist (u ⊞₂ w) (u' ⊞₂ w') ≤ 2 * θ := by linarith [w933315 u w u' w']
  have w986238 := w717739 S w512847 (mem (cs (w246440 w144888 w364621))) (w246440 w093081 w684624) (w246440 w426575 w062855)
  rw [w821715 (w246440 w144888 w364621)] at w986238
  have w310862 := w986238.trans (mul_le_mul w939372 (mul_le_mul_of_nonneg_left w581044 n746359)
    (mul_nonneg n746359 (w603083 _)) (by linarith))
  have w779527 := w520865 S (n := Λ) (mem (cs (w246440 w144888 w364621))) (mem (cs (w246440 w307732 w817562))) (w246440 w426575 w062855)
  have w815833 := w779527.trans (mul_le_mul w234364 ((w820570 (w246440 w144888 w364621) (w246440 w307732 w817562)).trans
    (mul_le_mul_of_nonneg_left w998552 n746359)) dist_nonneg (by linarith))
  have w382967 := w717739 S w512847 (mem (cs w307732)) w426575 w093081
  rw [w821715 w307732] at w382967
  have w617806 := w382967.trans (mul_le_mul ((dist_comm y' y).trans_le w738747) (mul_le_mul_of_nonneg_left w249270 n746359)
    (mul_nonneg n746359 (w603083 _)) hθ)
  have w644468 := w520865 S (n := Λ) (mem (cs w307732)) (mem (cs w144888)) w093081
  have w875862 := w644468.trans (mul_le_mul w663902 ((w820570 w307732 w144888).trans
    (mul_le_mul_of_nonneg_left ((dist_comm u' u).trans_le du) n746359)) dist_nonneg (by linarith))
  have w160708 := w717739 S w512847 (mem (cs (w246440 w307732 w817562))) w062855 w684624
  rw [w821715 (w246440 w307732 w817562)] at w160708
  have w531347 := w160708.trans (mul_le_mul ((dist_comm z' z).trans_le w833574) (mul_le_mul_of_nonneg_left w101857 n746359)
    (mul_nonneg n746359 (w603083 _)) hθ)
  have eg := w520865 S (n := Λ) (mem (cs (w246440 w307732 w817562))) (mem (cs (w246440 w144888 w364621))) w684624
  have w998797 := eg.trans (mul_le_mul nz ((w820570 (w246440 w307732 w817562) (w246440 w144888 w364621)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le w998552) n746359)) dist_nonneg hρ)
  have hfin : 2 * θ * (A * (2 * ρ + θ)) + (2 * ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) +
      (ρ + θ) * (A * θ) + θ * (A * (2 * ρ + θ)) + ρ * (A * (2 * θ)) ≤
      A * θ * (20 * ρ + 10 * θ) := by
    nlinarith [mul_nonneg (mul_nonneg n746359 hθ) hρ, mul_nonneg (mul_nonneg n746359 hθ) hθ]
  linarith [(abs_sub_le_iff.1 w310862).1, (abs_sub_le_iff.1 w815833).1, (abs_sub_le_iff.1 w617806).1,
    (abs_sub_le_iff.1 w875862).1, (abs_sub_le_iff.1 w531347).1, (abs_sub_le_iff.1 w998797).1]

end w844011
section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem w177002 (g : w354531 v642603) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [w058570.v050755]
  exact h.W.w648701 g x y

theorem w538634 (g : w354531 v642603) (t : ℝ≥0) (x : h.W.M.F) : g • (t • x) = t • (g • x) := by
  simp only [w058570.v050755]
  exact h.W.w527087 g t x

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

theorem w305841 (t : ℝ≥0) (x : h.W.M.F) : (w590413 h).φ (t • x) = t • (w590413 h).φ x :=
  w322504.w919229 (v879687 (w203095 h)) (fun A => w971034 (w203095 h) Unit A) t x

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

end Block
end w991202

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace v232698

theorem v121055 (U : v232698 h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ w038703 h.toExt ℓ o → ∀ z w : h.W.M.F, v721114 h.toExt ρ z →
      v721114 h.toExt ρ w → w355524 h.toExt {y, u} {z, w} →
        U.s.v963957.b (y ⊞₂ z) (U.s.v963957.v885041 (A • (u ⊞₂ w))) ≤
          U.s.v963957.b y (U.s.v963957.v885041 (A • u)) + U.s.v963957.b z (U.s.v963957.v885041 (A • (u ⊞₂ w))) + A * γ := by
  intro y u w003997 z w hz hw hap
  obtain ⟨hy0, hu0, i, g, hyg, w046248⟩ := w003997
  obtain ⟨k, I, J, w513829, -, hA, hB⟩ := w945056 h.toExt hap g⁻¹ U.I₀
  obtain ⟨w026327, -⟩ := hA y (by simp)
  obtain ⟨hku, -⟩ := hA u (by simp)
  have w881811 : w964890 J (k • z) := hB z (by simp)
  have w368782 : w964890 J (k • w) := hB w (by simp)
  have w401770 : 0 ≤ ρ := (w603083 z).trans hz.2
  have w965683 : 0 ≤ U.θ := U.w890118.le
  have w994600 : ∀ Y X : h.W.M.F,
      U.s.v963957.b (k • Y) (U.s.v963957.v885041 (k • X)) = U.s.v963957.b Y (U.s.v963957.v885041 X) := fun Y X => by
    rw [w920300.w379801.w275783, w920300.w379801.w115964]
  rw [← w994600 (y ⊞₂ z), ← w994600 y, ← w994600 z]
  simp only [w991202.w177002, w991202.w538634]
  rw [w991202.w638379, w991202.w638379, w991202.w638379]
  simp only [w991202.w048036, w991202.w305841]
  have w922698 : (k • z).v463997 = 0 := by rw [w991202.w562445]; exact hz.1
  have hw1 : (k • w).v463997 = 0 := by rw [w991202.w562445]; exact hw.1
  obtain ⟨z₂, w694880, w816663, w217217, w567272⟩ := w866923 h.toExt w922698 w881811 U.w890118
  obtain ⟨w₂, w415747, w350987, w451378, w099666⟩ := w866923 h.toExt hw1 w368782 U.w890118
  obtain ⟨J₀, hJ₀⟩ := w991202.w575774 U.s.w846178 (fun z hz => (U.s.w278090 z hz).imp fun _ hI => hI.2)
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
      rw [w991202.w562445, w991202.w911564]
      exact hxc
    have w279451 : w032032 (σ • (w590413 h.toExt).φ x) a := by
      refine w991202.w393404 σ ?_
      rw [w564648 x hxJ]
      exact w991202.w393404 w494796 ha
    have w733626 : w225675 (σ • (w590413 h.toExt).φ x) ≤ ρ + U.θ := by
      rw [w991202.w960837, w991202.w302094]
      exact hxn
    refine ⟨w040329, ⟨a, w279451⟩, w733626, fun c hc => ⟨w907395.w721383 w040329 c, ⟨c * a, w279451.smul c⟩, ?_, w196975,
      w965006, w991202.w932660 (w382417 x hxJ) c⟩⟩
    rw [w903466.w889675]
    exact (mul_le_mul_of_nonneg_left w733626 c.2).trans hc
  have w086248 : w225675 z₂ ≤ ρ + U.θ := by
    linarith [w991202.w572884 z₂ (k • z), w991202.w960837 k z, hz.2, dist_comm z₂ (k • z)]
  have w138982 : w225675 w₂ ≤ ρ + U.θ := by
    linarith [w991202.w572884 w₂ (k • w), w991202.w960837 k w, hw.2, dist_comm w₂ (k • w)]
  obtain ⟨w418199, w563488, w305056, w050404⟩ := w278090 z₂ w217217 w694880 w816663 w086248
  obtain ⟨w478354, -, w753775, w201644⟩ := w278090 w₂ w451378 w415747 w350987 w138982
  have w733044 : w106374 ((w590413 h.toExt).φ (U.w336998 i).1) := (U.w439389.1 _ (U.mem i).1).1
  have w480079 : w106374 ((w590413 h.toExt).φ (U.w336998 i).2) := by
    have e := (U.w439389.1 _ (U.mem i).2.1).1
    unfold w106374 at e ⊢
    rw [w560912.w064075] at e
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.w904357
    have w671926 : (A : ℝ) ≠ 0 := by linarith
    exact (mul_eq_zero.1 e).resolve_left w671926
  have hst := w907395.v240138.v121055 (v640539.w435195 (h.w683382 p)) U.s.w296547 U.w050415 U.w439389 U.adm
    (ρ := ρ + U.θ) (U.mem i).2.2.1 w480079 w418199 w563488 w305056 w478354 w753775 (w201644 A U.w349825) U.w162176
    (w050404 U.t U.w318159) U.w174030 U.w963999
  have w640473 : σ • (w590413 h.toExt).φ (U.w336998 i).1 = (w590413 h.toExt).φ (U.w336998 i).1 :=
    w673898 _ (U.w119464 i).1
  have w969139 : σ • (w590413 h.toExt).φ (U.w336998 i).2 = (w590413 h.toExt).φ (U.w336998 i).2 :=
    w673898 _ (U.w119464 i).2
  have e1 : (w590413 h.toExt).φ (U.w336998 i).1 ⊞₂ σ • (w590413 h.toExt).φ z₂ =
      σ • ((w590413 h.toExt).φ (U.w336998 i).1 ⊞₂ (w590413 h.toExt).φ z₂) := by
    rw [w991202.w177002, w640473]
  have e2 : A • ((w590413 h.toExt).φ (U.w336998 i).2 ⊞₂ σ • (w590413 h.toExt).φ w₂) =
      σ • (A • ((w590413 h.toExt).φ (U.w336998 i).2 ⊞₂ (w590413 h.toExt).φ w₂)) := by
    rw [w991202.w538634, w991202.w177002, w969139]
  rw [e1, e2, w991202.w313787 σ w796220, w991202.w313787 σ w796220] at hst
  have w067778 : ∀ x : h.W.M.F, x.v463997 = 0 → w106374 ((w590413 h.toExt).φ (k • x)) := fun x hx => by
    show ((w590413 h.toExt).φ (k • x)).v463997 = 0
    rw [w991202.w911564, w991202.w562445]
    exact hx
  have w591178 : ∀ x : h.W.M.F, w106374 x → w106374 ((w590413 h.toExt).φ x) := fun x hx => by
    show ((w590413 h.toExt).φ x).v463997 = 0
    rw [w991202.w911564]
    exact hx
  have w492105 : dist ((w590413 h.toExt).φ (k • y)) ((w590413 h.toExt).φ (U.w336998 i).1) ≤ U.θ := by
    rw [w991202.w110279, w026327]
    have e : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← w991202.w868239 g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • y) (ℓ i).1 (U.w336998 i).1, (U.w305471 i).1, dist_comm (ℓ i).1 (U.w336998 i).1]
  have w116464 : dist ((w590413 h.toExt).φ (k • u)) ((w590413 h.toExt).φ (U.w336998 i).2) ≤ U.θ := by
    rw [w991202.w110279, hku]
    have e : dist (g⁻¹ • u) (ℓ i).2 = dist u (g • (ℓ i).2) := by
      rw [← w991202.w868239 g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • u) (ℓ i).2 (U.w336998 i).2, (U.w305471 i).2, dist_comm (ℓ i).2 (U.w336998 i).2]
  have w517678 : dist ((w590413 h.toExt).φ (k • z)) ((w590413 h.toExt).φ z₂) ≤ U.θ := by
    rw [w991202.w110279]; exact w567272
  have w371869 : dist ((w590413 h.toExt).φ (k • w)) ((w590413 h.toExt).φ w₂) ≤ U.θ := by
    rw [w991202.w110279]; exact w099666
  have w370372 : w225675 ((w590413 h.toExt).φ (U.w336998 i).1) ≤ ρ := by
    rw [w991202.w302094]; exact (U.norm_le i).1
  have w535036 : w225675 ((w590413 h.toExt).φ (U.w336998 i).2) ≤ ρ := by
    rw [w991202.w302094]; exact (U.norm_le i).2
  have w971215 : w225675 ((w590413 h.toExt).φ (k • z)) ≤ ρ := by
    rw [w991202.w302094, w991202.w960837]; exact hz.2
  have w827369 : w225675 ((w590413 h.toExt).φ (k • w)) ≤ ρ := by
    rw [w991202.w302094, w991202.w960837]; exact hw.2
  have ht := w991202.w154732 (v640539.w435195 (h.w683382 p)) U.s.w296547 w401770 w965683 (w067778 y hy0) (w067778 z hz.1)
    (w067778 u hu0) (w067778 w hw.1) w733044 (w591178 z₂ w694880) w480079 (w591178 w₂ w415747) w492105 w517678 w116464 w371869 w370372 w535036 w971215 w827369 hst
  linarith [ht, hγ]

end v232698
end w920300.w196431
