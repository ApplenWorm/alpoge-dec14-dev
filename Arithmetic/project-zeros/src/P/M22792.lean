module

public import P.M08508
public import P.M31661
public import P.M71010
public import P.M80661
public import P.M95100
import P.M88747
import P.M50030
import P.M19375
import P.M17602
import P.M70893

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

variable {A : v746865}

theorem w514952 (hI : w595660 A) (ℓ : Nat.Primes) {Γ w619252 w006837 w099842 w051217 w651631 : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype w619252] [Fintype w006837] [Fintype w099842] [Fintype w051217] [Fintype w651631]
    (m : (w131897 → Γ) → A.M.F) (hm : w762319 m) {s : ℝ≥0} (hle : Le m fun E => s • w851296 A.tow058570 E)
    (hmp : ∀ E, w369767 E → w950391 A (m E)) (w672854 : (w131897 → Γ) → A.M.F) (w913280 : Eqv w672854)
    (w608411 : ∀ E, w369767 E → (w672854 E).v463997 = 0)
    (Z : w131897 → Γ) (G : w131897 → w619252) (Y₀ : w131897 → w006837) (U : w131897 → w099842) (w249891 : w131897 → w051217) (W : w131897 → w651631)
    (w753579 : w369767 (v908891 Z (v908891 G Y₀))) (hZU : w369767 (v908891 Z (v908891 U (v908891 w249891 W)))) (w983949 : w704569 U G)
    (w082042 : w704569 w249891 (v908891 G Y₀)) (hW : w704569 W (v908891 G Y₀))
    {w094317 e₀ w734382 w702171 w554117 : A.M.F} (heU : v050344 U w094317) (he₀ : v050344 (v908891 U w249891) e₀) (w377239 : v050344 w249891 w734382)
    (w939756 : v050344 (v908891 w249891 W) w702171) (w621978 : v050344 G w554117) (w866957 : w094317.v463997 = 0) (w848723 : e₀.v463997 = 0)
    (w821633 : w734382.v463997 = 0) (w102964 : w702171.v463997 = 0) (w203293 : w554117.v463997 = 0)
    (κ : w099842 × w051217 → Γ) (κ' : w619252 → Γ) (σ : w328301) (w504167 : w205776 σ Z = Z) (w372342 : w205776 σ U = U) (w485397 : w205776 σ W = W)
    (w789497 : σ • w734382 = w702171) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((A.pl ℓ).v885041 (w094317 ⊞₂ w734382)) ((A.pl ℓ).v885041 (e₀ ⊞₂ w734382)) ≤ η)
    (w437305 : γ₁ ≤ w530770 (w672854 fun ω => Z ω + κ (U ω, w249891 ω)) ((e₀ ⊞₂ w734382) ⊞₂ m Z))
    (ho : dist (w672854 (w205776 σ fun ω => Z ω + κ (U ω, w249891 ω)) ⊞₂ w851296 A.tow058570 W)
      (w672854 (fun ω => Z ω + κ (U ω, w249891 ω)) ⊞₂ w851296 A.tow058570 W) ≤ o)
    (ho' : dist w702171 w554117 ≤ o') (w880602 : ∀ B : w036615, B.Is W → -γ₂ ≤ w530770 w702171 (B.v480196 A.tow058570))
    (w041845 : w225675 ((w094317 ⊞₂ w702171) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - w225675 (w672854 fun ω => Z ω + κ (U ω, w249891 ω)) * (η + o') - o * ϱ ≤
      (A.pl ℓ).b (w672854 fun ω => Z ω + κ (U ω, w249891 ω))
        ((A.pl ℓ).v885041 (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((w094317 ⊞₂ w554117) ⊞₂ s • w851296 A.tow058570 G))) := by
  classical
  obtain ⟨w336062, w792136, w983045⟩ := w250976.1 hZU
  obtain ⟨-, w937673, w905249⟩ := w250976.1 w753579
  obtain ⟨w690464, -, -⟩ := w250976.1 w937673
  have w671886 : w704569 (v908891 U w249891) (v908891 U (v908891 w249891 W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have w355994 : Indep Z (v908891 U w249891) := w983045.mono (w063112.w656511 Z) w671886
  have w420214 : Indep Z G := w905249.mono (w063112.w656511 Z) (w063112.w918754 G Y₀)
  obtain ⟨-, hYW, w987676⟩ := w250976.1 w792136
  obtain ⟨-, -, w934455⟩ := w250976.1 hYW
  have w539445 : Indep (v908891 U w249891) W := (Indep.v084743 w987676 w934455).1
  have hfr : w704569 (v908891 (v908891 U w249891) W) (v908891 U (v908891 w249891 W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have w472632 : Indep Z (v908891 (v908891 U w249891) W) := w983045.mono (w063112.w656511 Z) hfr
  have w722396 : Indep (v908891 Z (v908891 U w249891)) W := (Indep.v084743 w472632 w539445).1
  obtain ⟨-, w527015, -⟩ := w250976.1 hYW
  have w626046 : Indep W (v908891 Z (v908891 U w249891)) := w722396.symm
  have w990265 : w704569 (v908891 U w249891) (v908891 G Y₀) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨w983949 ω ω' h.1, w082042 ω ω' (by simp [h.1, h.2])⟩
  let f : w619252 × w006837 → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, w249891 hc.choose) else 0
  have hf : ∀ ω, κ (U ω, w249891 ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (w990265 _ _ hc.choose_spec)).symm
  have w800729 := Indep.w381272 w336062 w905249 (fun c => Equiv.addRight (f c))
  have w522222 : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, w249891 ω)) := by
    funext ω; simp [hf ω]
  rw [w522222] at w800729
  obtain ⟨w815779, w136312⟩ := w800729
  have w611198 : Indep (fun ω => Z ω + κ (U ω, w249891 ω)) G := w136312.mono (w063112.w656511 (fun ω => Z ω + κ (U ω, w249891 ω))) (w063112.w918754 G Y₀)
  have w993291 := Indep.w381272 w336062 w420214 (fun c => Equiv.addRight (κ' c))
  obtain ⟨w775407, w732336⟩ := w993291
  have hy0 : (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))).v463997 = 0 := w608411 (fun ω => Z ω + κ (U ω, w249891 ω)) w815779
  have w793224 : v050344 (fun ω => Z ω + κ (U ω, w249891 ω)) (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) := w913280.v062926 w815779
  have w677183 : w950391 A (m Z) := hmp Z w336062
  have w874649 : (m Z).v463997 = 0 := w677183.w745794
  have w144799 : v050344 Z (m Z) := hm.eqv.v062926 w336062
  have w636690 : w704569 (fun ω => Z ω + κ (U ω, w249891 ω)) (v908891 Z (v908891 U w249891)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [h.1, h.2.1, h.2.2]
  have hvol : ∀ p : A.M.F, (A.pl ℓ).w907786 ((A.pl ℓ).v885041 p) = 0 := fun p => ((A.pl ℓ).w453492 p p).2.1
  have w162088 : ∀ a p : A.M.F, a.v463997 = 0 → p.v463997 = 0 → w530770 a p ≤ (A.pl ℓ).b a ((A.pl ℓ).v885041 p) := fun a p ha hp => by
    have := ((A.pl ℓ).w429547 a p).1; rwa [w738729 ha, w738729 hp] at this
  have w304552 : ∀ a b : A.M.F, (a ⊞₂ b).v463997 = a.v463997 + b.v463997 := fun a b => w560912.w115079 a b
  have w190203 : ((e₀ ⊞₂ w734382) ⊞₂ m Z).v463997 = 0 := by simp only [w304552, w304552, w848723, w821633, w874649, add_zero, zero_add]
  have c1 : γ₁ ≤ (A.pl ℓ).b (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ((A.pl ℓ).v885041 ((e₀ ⊞₂ w734382) ⊞₂ m Z)) := w437305.trans (w162088 _ _ hy0 w190203)
  have hp0 : (w094317 ⊞₂ w734382).v463997 = 0 := by simp only [w304552, w866957, w821633, add_zero, zero_add]
  have w543900 : (e₀ ⊞₂ w734382).v463997 = 0 := by simp only [w304552, w848723, w821633, add_zero, zero_add]
  have hpf : v050344 (v908891 U w249891) (w094317 ⊞₂ w734382) :=
    (w140289 _).1.box _ (heU.mono (w063112.w918754 U w249891)) _ (w377239.mono (w063112.w240671 U w249891))
  have w755753 : v050344 (v908891 U w249891) (e₀ ⊞₂ w734382) :=
    (w140289 _).1.box _ he₀ _ (w377239.mono (w063112.w240671 U w249891))
  obtain ⟨w044465, hpz, w065082⟩ := w677183
  have w110546 : w316019 (A.pl ℓ) (m Z) (w094317 ⊞₂ w734382) = 0 := by
    rw [← w065082]; exact w070629 hI ℓ w355994 hpz (w065082 ▸ w144799) hpf hp0
  have w469865 : w316019 (A.pl ℓ) (m Z) (e₀ ⊞₂ w734382) = 0 := by
    rw [← w065082]; exact w070629 hI ℓ w355994 hpz (w065082 ▸ w144799) w755753 w543900
  have c2 : dist ((A.pl ℓ).v885041 ((w094317 ⊞₂ w734382) ⊞₂ m Z)) ((A.pl ℓ).v885041 ((e₀ ⊞₂ w734382) ⊞₂ m Z)) ≤ η :=
    (w140217 (A.pl ℓ) hp0 w543900 w874649 w110546 w469865).trans hη
  have w915672 : γ₁ - w225675 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) * η ≤ (A.pl ℓ).b (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ((A.pl ℓ).v885041 ((w094317 ⊞₂ w734382) ⊞₂ m Z)) := by
    have h := w091262 (A.pl ℓ) hy0 (hvol ((w094317 ⊞₂ w734382) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ w734382) ⊞₂ m Z))
    have hn : 0 ≤ w225675 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) := w603083 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 h]
  obtain ⟨B, w739831, w777230⟩ := w527015.w503276 w626046
  have w329106 : B.top A.tow058570 = w851296 A.tow058570 W := w036615.Is.top (W := A.tow058570) w739831
  have w339905 : w560912.w880964 (B.top A.tow058570) (B.v480196 A.tow058570) := w036615.w224517 (W := A.tow058570) B
  have hsum : B.top A.tow058570 ⊞₂ B.v480196 A.tow058570 = 0 := w339905
  have hsum' : B.v480196 A.tow058570 ⊞₂ B.top A.tow058570 = 0 := by rw [w661912]; exact hsum
  have w151475 : w950391 A (B.top A.tow058570) := w329106 ▸ w690848 w739831.v807956
  have w090764 : w950391 A (B.v480196 A.tow058570) := w242078 B
  have w008460 : (B.top A.tow058570).v463997 = 0 := w151475.w745794
  have w315921 : (B.v480196 A.tow058570).v463997 = 0 := w090764.w745794
  have w239835 := w036615.w252960 (W := A.tow058570) B
  have hon := w036615.w208856 (W := A.tow058570) B
  have hoff : ∀ p : A.M.F, v050344 (v908891 Z (v908891 U w249891)) p → B.w932892 A.tow058570 p := fun p hp => v050344.v187697 (W := A.tow058570) hp w777230
  have w096621 : B.w932892 A.tow058570 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) := hoff (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) (w793224.mono w636690)
  have hyk := w838467 w339905 ⟨w239835.1, hon.1⟩ ⟨w239835.2, hon.2⟩ w096621
  set pt := (w094317 ⊞₂ w734382) ⊞₂ m Z with w408637
  have w619465 : v050344 (v908891 Z (v908891 U w249891)) pt :=
    (w140289 _).1.box _ (hpf.mono (w063112.w240671 Z (v908891 U w249891))) _
      (w144799.mono (w063112.w918754 Z (v908891 U w249891)))
  have w660000 : pt.v463997 = 0 := by simp only [w408637, w304552, w866957, w821633, w874649, add_zero, zero_add]
  have w595959 := w838467 w339905 ⟨w239835.1, hon.1⟩ ⟨w239835.2, hon.2⟩ (hoff pt w619465)
  have d1 : (A.pl ℓ).b (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ((A.pl ℓ).v885041 pt) + (A.pl ℓ).b (B.top A.tow058570) ((A.pl ℓ).v885041 pt) ≤ (A.pl ℓ).b ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) ((A.pl ℓ).v885041 pt) :=
    w506898 (A.pl ℓ) hy0 w008460 w315921 hsum (w151475.w362735 hI ℓ w090764)
      (by rw [w044525, hyk.2.1, w044525, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (A.pl ℓ).b (B.top A.tow058570) ((A.pl ℓ).v885041 pt) := by
    have := w162088 _ _ w008460 w660000; rwa [w595959.2.1] at this
  have w905775 : γ₁ - w225675 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) * η ≤ (A.pl ℓ).b ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) ((A.pl ℓ).v885041 pt) := by linarith
  set w189535 := (w094317 ⊞₂ w702171) ⊞₂ m Z with w389337
  have w312478 : σ • pt = w189535 := by
    rw [w408637, w389337, w497732, w497732, heU σ w372342, w789497, w144799 σ w504167]
  have w180603 : σ • ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) = w672854 (w205776 σ (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570 := by
    rw [w497732, w913280 σ (fun ω => Z ω + κ (U ω, w249891 ω)) w815779, w329106, w700113 (W := A.tow058570) σ w739831.v807956, w485397]
  have w383179 : γ₁ - w225675 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) * η ≤ (A.pl ℓ).b (w672854 (w205776 σ (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) ((A.pl ℓ).v885041 w189535) := by
    have h := A.w504797 ℓ σ pt ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) ((A.pl ℓ).v885041 pt)
    rw [← w058570.v050755, ← w058570.v050755, w312478, w180603] at h
    rw [h.1, h.2]; exact w905775
  have w504413 : w189535.v463997 = 0 := by simp only [w389337, w304552, w304552, w866957, w102964, w874649, add_zero, zero_add]
  have w322977 : (w672854 (w205776 σ (fun ω => Z ω + κ (U ω, w249891 ω)))).v463997 = 0 := w608411 _ (w815779.w205776 σ)
  have w550517 : γ₁ - w225675 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) * η - o * ϱ ≤ (A.pl ℓ).b ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) ((A.pl ℓ).v885041 w189535) := by
    have h := w157526 (A.pl ℓ) (y := w672854 (w205776 σ (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) (y' := (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) (by simp only [w304552, w322977, w008460, add_zero, zero_add]) (by simp only [w304552, hy0, w008460, add_zero, zero_add]) (hvol w189535)
    have hd : dist ((A.pl ℓ).v885041 w189535) v887503.o = w225675 w189535 := by rw [(A.pl ℓ).w128974, w738729 w504413]
    have w116903 : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (w672854 (w205776 σ (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) ≤ o := by rw [w329106]; exact ho
    have := mul_le_mul hdist (hd ▸ w041845) dist_nonneg w116903
    linarith [abs_le.1 h]
  have w484628 : w903466.w478944 (B.top A.tow058570) (B.v480196 A.tow058570) (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) := (w560912.w880964.w083920 w339905).1 (w036615.w043260 (W := A.tow058570) w096621)
  have w216849 : w903466.w478944 (B.top A.tow058570) (B.v480196 A.tow058570) ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) := w903466.w478944.box hsum w484628 (w903466.w216329 hsum)
  have hkx := (w560912.w880964.w584887 w339905 ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570)).1 ((w560912.w880964.w083920 w339905).2 w216849)
  have g1 : (A.pl ℓ).b ((w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) ((A.pl ℓ).v885041 w189535) + (A.pl ℓ).b (B.v480196 A.tow058570) ((A.pl ℓ).v885041 w189535) ≤ (A.pl ℓ).b (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ((A.pl ℓ).v885041 w189535) := by
    have h := w506898 (A.pl ℓ) (x := (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ⊞₂ B.top A.tow058570) (by simp only [w304552, hy0, w008460, add_zero, zero_add]) w315921 w008460 hsum' (w090764.w362735 hI ℓ w151475)
      (by linarith) (hvol w189535)
    rwa [w903466.w478944.v193183 hsum w484628] at h
  have w979193 : ∀ p : A.M.F, v050344 U p → v050344 (v908891 Z (v908891 U w249891)) p := fun p hp =>
    hp.mono (fun ω ω' h => w063112.w918754 U w249891 ω ω' (w063112.w240671 Z (v908891 U w249891) ω ω' h))
  have w545186 := w838467 w339905 ⟨w239835.1, hon.1⟩ ⟨w239835.2, hon.2⟩ (hoff w094317 (w979193 w094317 heU))
  have w815056 := w838467 w339905 ⟨w239835.1, hon.1⟩ ⟨w239835.2, hon.2⟩
    (hoff (m Z) (w144799.mono (w063112.w918754 Z (v908891 U w249891))))
  have g2 : -γ₂ ≤ (A.pl ℓ).b (B.v480196 A.tow058570) ((A.pl ℓ).v885041 w189535) := by
    have h1 := w162088 _ _ w315921 w504413
    have h2 := w828581 (B.v480196 A.tow058570) (w094317 ⊞₂ w702171) (m Z)
    have h3 := w828581 (B.v480196 A.tow058570) w094317 w702171
    have h4 := w880602 B w739831
    rw [w044525] at h4
    rw [w545186.2.2] at h3; rw [w815056.2.2] at h2
    linarith
  have w548892 : γ₁ - γ₂ - w225675 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) * η - o * ϱ ≤ (A.pl ℓ).b (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ((A.pl ℓ).v885041 w189535) := by linarith
  set w185510 := (w094317 ⊞₂ w554117) ⊞₂ m Z with w782030
  have w513781 : w185510.v463997 = 0 := by simp only [w782030, w304552, w304552, w866957, w203293, w874649, add_zero, zero_add]
  have w421463 : γ₁ - γ₂ - w225675 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) * (η + o') - o * ϱ ≤ (A.pl ℓ).b (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) ((A.pl ℓ).v885041 w185510) := by
    have h := w091262 (A.pl ℓ) hy0 (hvol w189535) (hvol w185510)
    have hν : dist ((A.pl ℓ).v885041 w189535) ((A.pl ℓ).v885041 w185510) ≤ dist w189535 w185510 := by
      have := ((A.pl ℓ).w453492 w189535 w185510).1; rwa [w738729 w504413, w738729 w513781] at this
    have hd : dist w189535 w185510 ≤ o' := by
      have h1 := w933315 (w094317 ⊞₂ w702171) (m Z) (w094317 ⊞₂ w554117) (m Z)
      have h2 := w933315 w094317 w702171 w094317 w554117
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (w603083 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))))
    linarith [abs_le.1 h]
  obtain ⟨B', w247230, w220387⟩ := w690464.w503276 w420214.symm
  have w351894 : B'.top A.tow058570 = w851296 A.tow058570 G := w036615.Is.top (W := A.tow058570) w247230
  have w013774 : w560912.w880964 (B'.top A.tow058570) (B'.v480196 A.tow058570) := w036615.w224517 (W := A.tow058570) B'
  have w182475 : s • B'.top A.tow058570 ⊞₂ s • B'.v480196 A.tow058570 = 0 := w903466.w586972 w013774 s
  have w648540 : w950391 A (B'.top A.tow058570) := w351894 ▸ w690848 w247230.v807956
  have w063730 : w950391 A (B'.v480196 A.tow058570) := w242078 B'
  have ha : v050344 G (w094317 ⊞₂ w554117) := (w140289 _).1.box _ (heU.mono w983949) _ w621978
  have hpa : w903466.w478944 (B'.top A.tow058570) (B'.v480196 A.tow058570) (w094317 ⊞₂ w554117) :=
    (w560912.w880964.w083920 w013774).1 (w036615.w626181 (W := A.tow058570) (v050344.on ha (le_of_eq (Eq.symm w247230))))
  have w527694 : w903466.w478944 (B'.top A.tow058570) (B'.v480196 A.tow058570) (m Z) :=
    (w560912.w880964.w083920 w013774).1 (w036615.w043260 (W := A.tow058570) (v050344.v187697 (W := A.tow058570) w144799 w220387))
  have w317050 := (w560912.w880964.w584887 w013774 w185510).1 ((w560912.w880964.w083920 w013774).2 (w903466.w478944.box w013774 hpa w527694))
  have w815496 := w345585 (A.pl ℓ) w513781 (by rw [w560912.w064075, w648540.w745794, mul_zero])
    (by rw [w560912.w064075, w063730.w745794, mul_zero]) hy0 w182475
    ((w648540.smul s).w362735 hI ℓ (w063730.smul s))
    (by rw [w659468, w659468, ← mul_add, w317050, mul_zero])
  have w784412 : w530770 (w672854 (fun ω => Z ω + κ (U ω, w249891 ω))) (s • B'.top A.tow058570) = 0 := by
    rw [w659468, w351894, w145035 w611198 (w518011 hy0) w793224 (w866599 (W := A.tow058570) w247230.v807956), mul_zero]
  have hc : v050344 G (s • w851296 A.tow058570 G) := (w140289 _).1.smul s _ (w866599 (W := A.tow058570) w247230.v807956)
  have w799873 : w369767 (fun ω => Z ω + κ' (G ω)) := w775407
  have w048051 : Indep (fun ω => Z ω + κ' (G ω)) G := w732336
  have w359807 : w521195 (m Z) := w518011 w874649
  have w157690 : (m fun ω => Z ω + κ' (G ω)).v463997 = 0 := (hmp _ w799873).w745794
  have e1 : w185510 ⊞₂ s • w851296 A.tow058570 G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((w094317 ⊞₂ w554117) ⊞₂ s • w851296 A.tow058570 G) := by
    have n1 := (w408906 w420214 w359807 w144799 ha hc).2
    have w570428 := (w408906 w420214 w359807 w144799 hc ha).2
    have w074350 := (w408906 w048051 (w518011 w157690) (hm.eqv.v062926 w799873) hc ha).2
    have w809400 := w548543 hm.eqv hle w336062 w420214 κ'
    rw [w782030, w661912 (w094317 ⊞₂ w554117) (m Z), ← n1, w661912 (w094317 ⊞₂ w554117), w570428, ← w809400, ← w074350]
  rw [w351894, e1] at w815496
  rw [w351894] at w784412
  linarith

end w883580
