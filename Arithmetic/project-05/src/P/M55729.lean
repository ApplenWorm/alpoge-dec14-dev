module
public import P.M71842
public import P.M68243
public import P.M87210
public import P.M81540
public import P.M19904
public import P.M29695
public import P.M66634
public import P.M43300
public import P.M98771
public import P.M16959
public import P.M61800
public import P.M29721
public import P.M03489
public import P.M20662
public import P.M71583
public import P.M92412
public import P.M70712
public import P.M64269
public import P.M64664
public import P.M17049
public import P.M78232
public import P.M46976
public import P.M64570
public import P.M19740
public import P.M77756
public import P.M00681
public import P.M09466
public import P.M78623
public import P.M47260
public import P.M01761
public import P.M95127
public import P.M59078
public import P.M31123
public import P.M70026
public import P.M30259
public import P.M36553
public import P.M11856
public import P.M55813
public import P.M18567
public import P.M93306
public import P.M77651
public import P.M12562
public import P.M05877
public import P.M74561
public import P.M04689
public import P.M17529
public import P.M78718
public import P.M43230
public import P.M19294
public import P.M40192
public import P.M36122
public import P.M13567
public import P.M13850
public import P.M88381
public import P.M41871
public import P.M64249
public import P.M35222

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField

theorem w172589 : w771062 :=
  w443604 (w872768 w229247 w217464) (w947700 w009767)
    (w655200 w348395) w348395 (w198845 w456428 w084713 w931739 w911239)
    w842407 (w246202 w582085) w582085

theorem w004594 : w845796 :=
  w748016 w992327 w203251 w887543 w420842 w721086

theorem w120729 : w956621 :=
  w421096 (w468061 w801916 (w198845 w456428 w084713 w931739
    w911239)) w653502 (w710722 (w198845 w456428 w084713 w931739
    w911239)) w960343 w350189

theorem w104631 {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n) (hF : w439130.w000119.w706379 1 (n + 1) δ A) :
    w573000 n δ A :=
  w029809 w020059 w647275 w344972 w673860 w359987 w167039 w641756 hn hF

theorem w883657 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hF : w439130.w000119.w706379 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(w341782 f k X : ℝ) - w651094 f k * X| ≤ C * (X : ℝ) ^ (1 - w042680 f.natDegree A / 2) :=
  w395221 w020059 w647275 w344972 w673860 w359987 w167039 w641756
    w890294 w004594 w741768 w172589 hsep hr hk hF

theorem w019178 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    (hl : w669161 f) {A : ℝ} (hF : w439130.w000119.w706379 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  w419111 w020059 w647275 w344972 w673860 w359987 w167039
    w641756 w890294 w004594 w741768 w120729 hsep hr hl hF

theorem w519051 (w830237 : w140432) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : w439130.w000119.w706379 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (w669161 f → 0 < c) ∧ Filter.Tendsto (w266493 f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (w953880 f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) :=
  w476180 w020059 w647275 w344972 w673860 w359987 w167039
    w641756 w890294 w004594 w741768
    (w070909 w577579 w088316 (w468061 w801916
      (w198845 w456428 w084713 w931739 w911239)))
    (w710722 (w198845 w456428 w084713 w931739 w911239)) w830237 hsep hr hF

theorem w180641 {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : w439130.w000119.w706379 d (n + 1) δ A) : w845150 d n δ A :=
  w368859 w674933 w250717 w574875 w618519 w799200 w260718
    hn hδ hA hF

theorem w958663 {n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : w439130.w000119.w706379 1 (n + 1) δ A) {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (g.map (Int.castRingHom ℚ)).Separable) {B : ℝ} (hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B)
    {a b : ℤ} (hab : IsCoprime a b) (w713276 : b * w387988.w808530 g a b ≠ 0) :
    Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
      (w351061.w856042 (b * w387988.w808530 g a b).natAbs : ℝ) :=
  w830871 n δ A hn hδ hA (w104631 (by omega) hF) g hg hsep B hB a b hab w713276

theorem w289372 (h : w399481) : w445975 :=
  w741161 w020059 w647275 w344972 w673860 w359987 w167039
    w641756 h

theorem w900989 (h : w399481) : w387988.w345138.w439476 := w546444 (w289372 h)

theorem w822795 (h : w399481) : w387988.w043987 :=
  w133019 w830871 (w289372 h)

theorem w792502 (h : w399481) : w387988.w345138.w371935 :=
  w493634 w020059 w647275 w344972 w673860 w359987 w167039
    w641756 w890294 w004594 w741768 w120729 w568082 w943448 h

theorem w778686 (h : w399481) : w387988.w345138.w659879 := by
  intro f hsep
  obtain ⟨η, hη, C, hC⟩ := w487319 w020059 w647275 w344972 w673860
    w359987 w167039 w641756 w890294 w004594 w741768 w172589
    (w432225 w456428 (w198845 w456428 w084713 w931739 w911239) w842407)
    w099783 (w187336 w229247) h f hsep
  refine ⟨η, hη, C, fun X hX => ?_⟩
  convert hC X hX using 4
  unfold w387988.w345138.w945268
  congr 1

end w439130.w859866
