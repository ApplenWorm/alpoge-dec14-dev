import P.M89658
import P.M40766
import P.M65696
import P.M11885
import P.M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

theorem w656143 : w846557 := by
  intro w869096 w501723 w389050 w766406 w506021 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.w837146
  have w275207 := hK.w209095
  have w627932 : 0 ≤ K.S.v159054 := Real.sqrt_nonneg _
  have w177318 := hK.w326564
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.w189020 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.v523752 59
    push_cast at h₁
    linarith
  have w080981 : (c : ℝ) * K.μ + c' * K.μ + K.S.w456622 < K.S.card := by
    refine hK.w259079 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.w456622 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have w750881 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.w118401]) (by norm_num))
  have w800715 := (w506021 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') w750881)
  have w130709 := (w506021 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) w750881)
  have hπ := hK.w987722.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.w765278 Z w d x f j m →
      K.S.w710721 Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (w869096 K.S).mono hx.2 le_rfl fun P hP hR => (w389050 K.S P Z w d x f _ hP hR).w305471 x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := w766406 K.S Z w a b y y' e e' _ _ _ hF w800715 w130709 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') w080981
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (w501723 K.S a b).2.2⟩

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (w544844 v987712)
open w439130.E (v936915 w932892 w060389)
open w357961 w357961.w075803

private theorem w365919 {σ : Type} [Fintype σ] (Z : σ → v936915) : w932892 Z Z 0 := by
  simp [w932892, w080701.v780494]

private theorem w076069 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → v936915)
    (w512847 : ∀ α, w080701.Loc (Z α)) (β : τ) : w080701.Loc (v987712 φ Z β) :=
  (w080701.Loc.v361912 w512847).comp fun v => φ v β

theorem w270752 : w059252 := by
  intro X _ _ _ σ _ Z pt w512847
  obtain ⟨-, -, -, -, w419093, -, -, -, -, w970287, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      w607907, w851231,
    -, -, -, -, -⟩ := E.w816080.w763812.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact w365919 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : w932892 (w060389 g (w060389 g' Z)) (w060389 g (v987712 φ' Z)) p' :=
        w970287 _ _ _ g (fun α => (w512847 α).w205776 g') (w076069 φ' Z w512847) hg'
      have h2 : w932892 (v987712 φ' (w060389 g Z)) (v987712 φ' (v987712 φ Z)) p :=
        w419093 (w060389 g Z) (v987712 φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact w851231 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ w189535 ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • w189535) w189535 ≤ dist (g • w189535) (g • pt) + (dist (g • pt) pt + dist pt w189535) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist w189535 pt + (dist (g • pt) pt + dist pt w189535) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt w189535 := by rw [dist_comm w189535 pt]; linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

namespace w045280

variable {A : v166225} {n : ℕ} {K : v479324 A n}

theorem w104751 (hK : K.w306008) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.w485201 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.w485201 60 / 3 := by
  obtain ⟨w699658, -⟩ := hK.nodes
  obtain ⟨w413192, w784983, -, w194284⟩ := hK.w456294
  have hQ := hK.w311877
  have w477903 := hK.w654653 60
  have w630859 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast w699658
  have w578897 : (1 : ℝ) ≤ K.k := (hK.v523752 122).trans w630859
  have he := hK.w317451 60
  have w401770 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.w485201 60 ^ 2 := by
    have w911673 := Real.sq_sqrt w401770
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.w890138
  have w387727 := hK.w224968
  have w029414 : 0 ≤ K.k * K.w485201 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨w029414, ?_⟩, Real.sqrt_le_iff.2 ⟨w029414, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.w485201 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have w605702 : K.lam = (K.Q : ℝ) ^ 60 * K.w485201 60 := by
      rw [hK.w576254 (a := 60) (i := 0) (j := 60) rfl, v479324.w306008.w962076]
    have hnk := hK.w086607
    rw [w605702] at hnk
    have w567208 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have w376242 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have w238992 : 0 ≤ ((K.Q : ℝ) ^ 60 * K.w485201 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.w485201 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.w485201 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.w485201 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.w485201 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.w485201 60 ^ 2 := by rw [w567208]
        _ ≤ K.k * K.w485201 60 ^ 2 := by gcongr
    have w532320 : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.w485201 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.w485201 60 / 3) ^ 2 := by ring

theorem w865472 (hK : K.w306008) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, w615223, -, -, -, -, -, w298106⟩ := hK.nodes
  have w432886 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast w615223
  push_cast at w432886
  have hη := K.S.w890138
  have w387727 := hK.w224968
  have hD := hK.w578368
  have w227209 := hK.low.2.2.1
  have w275207 := hK.w456622.2.2
  have w815241 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.w189020 (i := 0) (j := 20) (by norm_num)
  have w401770 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.w837146
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨w413192, w784983, -⟩ := hK.w456294
      exact_mod_cast le_trans w784983 (le_trans (Nat.le_mul_of_pos_left _ (hK.w078410 45)) w413192)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have w760471 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right w815241 (mul_nonneg w401770 hD.le)).trans w275207
  have w679658 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ w387727
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have w513829 := hK.w705503
      nlinarith
    nlinarith
  linarith

end w045280

open w045280 in
theorem w095422 : w756607 := by
  intro w072617 _ w727026 fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc w713276 w425870 hinj w729679 w181829
    hrep hframe w495259
  obtain ⟨hfin, w833458, w215061⟩ := w181829
  obtain ⟨w699658, w615223, w352744, w269587, -, w072677, w220658, w298106⟩ := hK.nodes
  have w578897 : 1 ≤ K.k := le_trans (hK.w078410 122) w699658
  have w201816 : ∀ v, A.D (g v • y) = A.D y := fun v => A.w316874 (g v) hfin
  obtain ⟨C⟩ := K.S.w727006.w482450.w701285 K.k K.ρ₀ K.k N (fun v => g v • y) hinj w729679 w578897
    fun v => ⟨hfin.v481252 (g v), w352097.w028290 w833458 (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [w201816]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have w513829 := hK.w388164
  have w341762 := hK.w578368
  have w227209 := hK.low.2.2.1
  have w653026 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.w886673
  have w432886 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast w615223
  have w108338 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have w026999 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left w215061 (Nat.cast_nonneg _)).trans w352744
  have w356229 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨w413192, w784983, -⟩ := hK.w456294
      exact_mod_cast le_trans w784983 (le_trans (Nat.le_mul_of_pos_left _ (hK.w078410 45)) w413192)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.w727006.w482450.height C s hsN
    refine ⟨hf, hl.mono (w615223.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * w168457 s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ w108338 w432886 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * w848556 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have w353376 : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have w632629 : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right w353376 w632629]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (w653026.trans w353376) w632629]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have w264725 : K.S.w953472 ((1 : ℕ) * K.μ) fun P => w999350 P w' ∧ ∀ v, K.S.w557519 P Z
        (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.v129527)) w') a (g v • y) (K.w485201 60)
          ((99 : ℕ) * K.π) :=
      (w072617 K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (w727026 K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (w495259 v).1 (w495259 v).2⟩
    have w642015 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h w713276
      · exact absurd h.symm w713276
      · rfl
    have w749115 : ∑ _β : Unit, (v296260 n K.S.κ (fun j => a (α, j)) - v296260 n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (w439130.E.v902892.w169684.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.w963999 w425870).2
    have hX : ∑ v, A.D (g v • y) + w993491 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : w168457 s + K.k + 1 ≤ 5 * K.J := by linarith
    have w534835 := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.w485201 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) w642015 (fun _ => w425870) w749115 hsN w269587 hX hT
      w264725
    obtain ⟨hη₁, hη₂⟩ := w104751 hK
    have hm := w865472 hK
    refine (w072617 K.S).mono w534835 ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.w485201 60 := mul_nonneg (Nat.cast_nonneg _) (hK.w317451 60).le
      linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w357961.w080701
open w439130.E (v936915 w931289 w932892 w060389)

namespace w508206

private theorem w057490 {A : v166225} {n : ℕ} (S : v501792 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    w113447 S (w272303 a a) 0 = √2 * w113447 S a 0 := by
  unfold w113447 w915440
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, w272303, v376252]
  ring

end w508206

theorem w504229 : w518033 := by
  intro w411657 transfer w929565 w499570 w223887 A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c w512847 hy hc
  obtain ⟨w286635, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, w021920, w355389, -, -, -, w566207, -⟩ := w439130.E.w730737
  choose I hI using w512847.1
  obtain ⟨V, I', hdisj, hV⟩ := w021920 (Finset.univ.biUnion I) z
  have w651147 : w931289 (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := w355389 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      w512847 (fun _ => le_rfl) (by simp [v780494])
    simpa using h
  have w532732 : ∀ β, Loc (V β) := fun β => w651147.1 (.inr β)
  obtain ⟨g, hoff⟩ := w566207 Z V 0 w512847.1 w532732 (by rw [hV.2]; exact w512847.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have w264636 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.w118401]) (by norm_num)
    omega
  have w727006 := w223887 K hK
  have w208385 : K.w143539 c (g • y) := (w727006.mv g y w286635.1).2.2.1 c w286635
  have ht := transfer K.S y (g • y) (w727006.low c y w286635 hQ) (w727006.low c (g • y) w208385 hQ)
  refine ⟨g, V, w651147, ⟨?_, ?_⟩, w508206.w057490 K.S a⟩
  · have h := w727006.box c c y (g • y) w286635 w208385 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (w411657 K.S).mono ((w411657 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.w209095, hK.w837146]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.w557519 P V w a (g • y) e (i * K.π) := by
        simpa using (w929565 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 w512847.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := w499570 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.v159054 hP w512847.1 w532732 hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.w326564])⟩

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι]
  {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w074236 (hR : w240415 K dep τ) (β : w036615 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), v153280 K τ (G.w036615.v153197 β) = (i : ℕ) + 1 ∧
      v929462 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.w036615.v153197 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.w825512 (G.w036615.v153197 β)).2.1
  unfold v153280 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem w742644 (u : ℤ) (β : w036615 dep) {i : Fin (K.Q ^ 13 + 1)}
    (w227885 : v153280 K τ (G.w036615.v153197 β) = (i : ℕ) + 1) (hb : v929462 K dep τ (β, false) = .inl (β, i))
    (w : w529675 K dep → ℤ) :
    w318681 K dep τ u w (v929462 K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (w473205 K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, w318681, w227885, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [w473205, Nat.sub_zero]

section w346616
variable [DecidableEq ι]

private theorem w013198 (y : ι → K.C → ℤ) (v : w529675 K dep × K.C → ℤ) (x : w001217 K dep)
    (c : K.C) :
    w950052 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [w950052, w759218]

private theorem w328340 (y : ι → K.C → ℤ) (v : w529675 K dep × K.C → ℤ)
    (β : w036615 dep) (c : K.C) :
    w950052 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.w036615.v153197 β) c * v (.inr (β, true), ∅) := by
  simp [w950052, w759218]

private theorem w665368 (y : ι → K.C → ℤ) (v : w529675 K dep × K.C → ℤ)
    (β : w036615 dep) (c : K.C) :
    w950052 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [w950052, w759218]

private theorem w708633 (hR : w240415 K dep τ) (z : ι → K.C → ℤ)
    (v : w529675 K dep × K.C → ℤ) :
    w642389 K dep τ z v ∘ Prod.map (v929462 K dep τ) id =
      w093002 K dep z (v ∘ Prod.map (v929462 K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, w642389, w093002, w759218, hR.w999859.eq_iff]
  rfl

private theorem w020037 (hR : w240415 K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : w529675 K dep × K.C → ℤ) :
    w038678 (w318681 K dep τ u) (w950052 K dep y v) ∘ Prod.map (v929462 K dep τ) id =
      w093002 K dep (fun l I => y l I * u ^ v153280 K τ l)
        (w038678 (w318681 K dep τ u) v ∘ Prod.map (v929462 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, w227885, hb⟩ := w074236 hR β
    have hsum : ∀ β' : w036615 dep, ((β', false) : w536022 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, w038678, w093002, w759218, hsum]
    rw [w742644 u β w227885 hb, w742644 u β w227885 hb]
    simp only [w473205, w013198, w328340, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, w227885]
    simp only [v929462, w318681]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, w038678, w093002, w759218, v929462, w318681, w665368]
    simp

end w346616

private theorem w817924 (hR : w240415 K dep τ) (u : ℤ) (β : w036615 dep) :
    ∃ f : (w001217 K dep → ℤ) → ℤ, ∀ v, w318681 K dep τ u v (v929462 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ v153280 K τ (G.w036615.v153197 β) * v (.inr (β, false)) := by
  obtain ⟨i, w227885, hb⟩ := w074236 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [w742644 u β w227885 hb, w227885]
  rfl

theorem w642009 : w958162 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : w240415 K dep τ := hR K dep τ hN hS
  exact ⟨w708633 h, fun y v x c => w013198 y v x c, w020037 h,
    w817924 h⟩

end w439130.w906888.w682013.v992012

end

end
