import P.M73092
import P.M39834

noncomputable section

namespace w439130.v917244.w831621

open w351061 Matrix w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w214750 w439130.v262029.w374723
open w439130.V.w564828.v131027 (v485645)
open Fintype (card)

theorem v044035 {G G' : ℕ → ℕ} (hS : v516805) (hP : w564828.v131027.w110534) (hL : Lift G G') (w712974 : v074912.v602443 G)
    (hV : w189488 G) (hC : w364625 G) (X : w289150) (A : w571033 X) (Φ : Finset X.K) (g : ℕ) (J : ℝ)
    (hR : X.w131981 g (G' g) J) (hΦ : X.w302273 g Φ) (k : Fin X.m) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
      w440787 w (t * X.row A.w107538 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w := by
  classical
  have hG : w767388 G := hL.1
  have w240261 : v686540 g X.tov386368 X.y X.c X.w := hR.1
  have hy : AlgebraicIndependent ℚ X.y := w240261.indep
  have w005232 := w240261.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at w005232
  have hms : X.m + X.s ≤ g := by omega
  have hγ : card X.γ ≤ g := by omega
  have w571516 := w712974.1
  have w890316 := w712974.2.1
  have w188932 := w712974.2.2.2.2.2.2.2.1
  have w675665 : X.D = fun a => A.w107538 (Fin.natAdd X.m a) := funext fun a => (A.vertical a).symm
  have hΦs : ∀ f ∈ Φ, w854558 (g + 2) X.y f := fun f hf => w374404.w968506 (hΦ.1.2 f hf) (by omega)
  have hcs : ∀ i, w854558 (g + 2) X.y (X.c (X.j i)) := fun i =>
    w374404.w968506 (v879065.w194035.w385598 X.y (Sum.inl i)) (by omega)
  have hfr : ∀ f ∈ Φ, ∀ I : Fin X.s → Φ, ∀ i, w854558 (g + 2) X.y (v761929 X k f (Subtype.val ∘ I) i) := by
    intro f hf I i
    refine Fin.addCases (motive := fun i => w854558 (g + 2) X.y (v761929 X k f (Subtype.val ∘ I) i))
      (fun i => ?_) (fun b => ?_) i
    · by_cases h : i = k
      · rw [h, w217708]
        exact hΦs f hf
      · rw [w707867 h]
        exact hcs i
    · rw [w155348]
      exact hΦs _ (I b).2
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = G (G (G (g + 2))) + (X.m + X.s) + card ((Fin X.s → Φ) × Φ) := ⟨_, rfl⟩
  have w585466 : card ((Fin X.s → Φ) × Φ) = Φ.card ^ X.s * Φ.card := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have w911673 : g₁ ≤ G^[6] g := by
    rw [hg₁, w585466]
    exact w841050 hG hΦ.1.1 (by omega) hms
  have h3g : g + 2 ≤ G (G (G (g + 2))) := hG.w016201 3 (g + 2)
  have h7 : G g₁ ≤ G^[7] g := hG.v073861 w911673
  have w376869 : G (G g₁) ≤ G^[8] g := hG.v073861 h7
  have w567135 : g₁ < G g₁ := hG.v269580 g₁
  have w633919 : G g₁ < G (G g₁) := hG.v269580 (G g₁)
  have w829611 : X.w131981 (G g₁) (G (G g₁)) J :=
    w374404.w289150.w594278 X hR (by omega) (hL.le w376869 (by norm_num))
  have w596461 := (hV X (G g₁) J).2 w829611
  have hmem : ∀ x, w854558 (G g₁) X.y x → x ∈ X.z.A := fun x hx =>
    w829611.2.2.2 x (w374404.w968506 hx w633919.le)
  have w974735 : ∀ x, w854558 (G (G (G (g + 2)))) X.y x → w854558 (G g₁) X.y x := fun x hx =>
    w374404.w968506 hx (by omega)
  have w558977 : G (G (g + 2)) ≤ G (G (G (g + 2))) := (hG.v269580 _).le
  have w023342 : ∀ r {x : X.K}, w854558 (g + 2) X.y x → A.w107538 r x / x ∈ X.z.A := fun r x hx =>
    hmem _ (w974735 _ (w374404.w968506 (w947882 A w571516 w188932 hy hms r hx) w558977))
  have w356195 : ∀ a {x : X.K}, w854558 (g + 2) X.y x → X.D a x / x ∈ X.z.A := fun a x hx => by
    rw [← A.vertical a]
    exact w023342 _ hx
  let B := {p : (Fin X.s → Φ) × Φ // w693344 (⇑A.w107538) (v761929 X k p.2 (Subtype.val ∘ p.1)) ≠ 0}
  let u : B → Fin (X.m + X.s) → X.K := fun p => v761929 X k p.1.2 (Subtype.val ∘ p.1.1)
  have hB : card B ≤ card ((Fin X.s → Φ) × Φ) := Fintype.card_subtype_le _
  have hlj : ∀ p : B, w854558 g₁ X.y (w693344 (⇑A.w107538) (u p)) := fun p =>
    w374404.w968506 (w696858 A hG w571516 w188932 w890316 hy hms (fun r => r) (u p)
      (by simp only [Fintype.card_fin]; exact hms) (hfr _ p.1.2.2 p.1.1)) (by omega)
  obtain ⟨ψ, S, 𝒢, w794032, w146114, w580810, hz⟩ := hC g₁ X.tov386368 (Fin X.m ⊕ Fin X.s) X.γ X.ι X.y X.c X.w
    (w374404.w289150.w666759 X hR.1 (by omega)) X.K A.w363722 (RingHom.id X.K) (X.m + X.s) A.w107538 X.T rfl B u
    (by omega) (fun p i => w374404.w968506 (hfr _ p.1.2.2 p.1.1 i) (by omega)) fun p => ⟨p.2, hlj p⟩
  obtain ⟨hψ, w700477⟩ := hz ℚ X.z fun f hf => hmem f (w794032.2 f hf)
  have w107972 : ∀ x, w854558 (G g₁) X.y x → x ≠ 0 → X.z.val x ≠ 0 := fun x hx h0 => (w596461 x hx).1 h0
  have w009678 : ∀ i, w854558 (G g₁) X.y (X.c (X.j i)) := fun i => w974735 _ (w374404.w968506 (hcs i) h3g)
  have w144612 : ∀ i, X.z.val (X.c (X.j i)) ≠ 0 := fun i => w107972 _ (w009678 i) (hy.ne_zero (Sum.inl i))
  have hci : ∀ i, X.z.val (X.c (X.j i))⁻¹ ≠ 0 := fun i => by
    rw [(w374404.v122144 X.z X.isLocal (hmem _ (w009678 i)) (w144612 i)).2]
    exact inv_ne_zero (w144612 i)
  obtain ⟨w544874, w513159⟩ : ∃ x : ℚ, x = ∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨w962158, w547519⟩ : ∃ x : ℚ, x = ∏ a ∈ S, ((X.z.val a).den : ℚ) := ⟨_, rfl⟩
  have w948701 : w544874 ≠ 0 := by
    rw [w513159]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  have w798521 : w962158 ≠ 0 := by
    rw [w547519]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (X.z.val a).den_nz
  obtain ⟨t, w709570⟩ : ∃ x : ℚ, x = X.z.val ψ * w544874 * w962158 := ⟨_, rfl⟩
  have w732275 : 1 ≤ G' g := hL.le (i := 1) (show 1 ≤ G^[1] g from Nat.one_le_of_lt (hG.v269580 g)) (by norm_num)
  have hP0 : (0 : ℝ) < G' g := by exact_mod_cast w732275
  have hPJ : (G' g : ℝ) ≤ J := hR.2.2.1.1
  have w887180 : 0 ≤ J / G' g := div_nonneg (hP0.le.trans hPJ) hP0.le
  have w277847 : ∀ c : X.γ, ht (X.z.val (X.c c)) ≤ J / G' g := fun c => by
    rw [le_div_iff₀ hP0, mul_comm]
    exact hR.2.2.1.2 c
  have w687996 : ∑ c, ht (X.z.val (X.c c)) ≤ g * (J / G' g) := by
    calc ∑ c, ht (X.z.val (X.c c)) ≤ ∑ _c : X.γ, J / G' g := Finset.sum_le_sum fun c _ => w277847 c
      _ = card X.γ * (J / G' g) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (J / G' g) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) w887180
  have w279961 : S.card ≤ G g₁ := (Finset.card_le_card w580810).trans w794032.1
  have hσ : ∑ a ∈ S, ht (X.z.val a) ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) := by
    have hS1 : ∀ a ∈ S, ht (X.z.val a) ≤ G (G g₁) * (1 + g * (J / G' g)) := fun a haS =>
      ((w596461 a (w794032.2 a (w580810 haS))).2.2 (w146114 a haS)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc ∑ a ∈ S, ht (X.z.val a) ≤ ∑ _a ∈ S, G (G g₁) * (1 + g * (J / G' g)) := Finset.sum_le_sum hS1
      _ = S.card * (G (G g₁) * (1 + g * (J / G' g))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast w279961)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) w887180)))
  have w359144 : g + 1 ≤ G^[8] g := (by omega : g + 1 ≤ g + 8).trans (hG.w877084 8 g)
  have w398051 : (g + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by
    have w586233 := hG.up h7 (show 7 ≤ 8 by norm_num)
    have w089285 := hG.v904578 w586233 w376869
    have w931234 := hG.v904578 w089285 (hG.up w359144 (show 8 ≤ 8 + 1 by norm_num))
    have w341140 := hG.v707039 (hG.up w586233 (show 8 ≤ 8 + 1 + 1 by norm_num)) w931234
    have w824796 := hG.v904578 (hG.up w359144 (show 8 ≤ 8 + 1 + 1 + 1 by norm_num)) w341140
    exact hL.le w824796 (by norm_num)
  have hQ : ((g : ℝ) + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by exact_mod_cast w398051
  have hinfty : (G g₁ : ℝ) * Real.exp (∑ a ∈ S, ht (X.z.val a)) ≤ Real.exp (J / (g + 1)) :=
    w131251 (G g₁) (G (G g₁)) g (G' g) J _ (by omega) hP0 hPJ hσ hQ
  refine ⟨t, by rw [w709570]; exact mul_ne_zero (mul_ne_zero hψ w948701) w798521, fun w => ?_⟩
  haveI : Nonempty (Fin X.s → Φ) := ⟨fun b => ⟨X.T b, (hΦ.2.2 b).1⟩⟩
  obtain ⟨w143419, hIm⟩ := Finite.exists_max fun I : Fin X.s → Φ => w440787 w (X.z.val (w693344 X.D (Subtype.val ∘ I)))
  obtain ⟨I, hI⟩ : ∃ I : Fin X.s → X.K, I = Subtype.val ∘ w143419 := ⟨_, rfl⟩
  have hIs : ∀ b, w854558 (g + 2) X.y (I b) := fun b => by
    rw [hI]
    exact hΦs _ (w143419 b).2
  have w353089 : X.z.val (w693344 X.D I) = (w759531 X I).det := w568965 fun a b => w356195 a (hIs b)
  have w404670 : X.z.val (w693344 X.D X.T) ≠ 0 := by
    refine w107972 _ ?_ (w254493 fun b => hΦ.2.1 _ (hΦ.2.2 b).1)
    rw [w675665]
    exact w974735 _ (w696858 A hG w571516 w188932 w890316 hy hms (Fin.natAdd X.m) X.T
      (by simp only [Fintype.card_fin]; omega) fun b => hΦs _ (hΦ.2.2 b).1)
  have w632629 : X.z.val (w693344 X.D I) ≠ 0 := by
    intro h0
    have h1 : w440787 w (X.z.val (w693344 X.D X.T)) ≤ w440787 w (X.z.val (w693344 X.D I)) := by
      rw [hI]
      exact hIm fun b => ⟨X.T b, (hΦ.2.2 b).1⟩
    have h2 : 0 < w440787 w (X.z.val (w693344 X.D X.T)) := by
      rw [← hP.1]
      exact (v485645 w).pos w404670
    have h3 : w440787 w (0 : ℚ) = 0 := by
      rw [← hP.1]
      exact map_zero _
    rw [h0, h3] at h1
    linarith
  have w557112 : IsUnit (w759531 X I).det := isUnit_iff_ne_zero.2 (by rw [← w353089]; exact w632629)
  obtain ⟨rk, hrk⟩ : ∃ v : Fin X.s → ℚ, v = fun b => X.row A.w107538 (I b) (Fin.castAdd X.s k) := ⟨_, rfl⟩
  obtain ⟨c₀, w697497⟩ : ∃ v : Fin X.s → ℚ, v = -(rk ᵥ* (w759531 X I)⁻¹) := ⟨_, rfl⟩
  have w573381 : c₀ ᵥ* w759531 X I = -rk := by
    rw [w697497, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ w557112, Matrix.vecMul_one]
  have hc₀ : ∀ b, X.row A.w107538 (I b) (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D (I b) a = 0 := by
    intro b
    have h := congrFun w573381 b
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, w759531, Matrix.of_apply, hrk] at h
    linarith
  refine ⟨fun a => t * c₀ a, fun f hf => ?_⟩
  obtain ⟨w406007, w469546⟩ : ∃ x : ℚ, x = X.row A.w107538 f (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D f a :=
    ⟨_, rfl⟩
  have w354342 : t * X.row A.w107538 f (Fin.castAdd X.s k) + ∑ a, t * c₀ a * X.row X.D f a = t * w406007 := by
    rw [w469546, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  beta_reduce
  rw [w354342, ← hP.1]
  have w090468 : ∀ i, w854558 (g + 2) X.y (v761929 X k f I i) := by
    rw [hI]
    exact hfr f hf w143419
  have w980278 : X.z.val (w693344 (⇑A.w107538) (v761929 X k f I)) = w544874 * X.z.val (w693344 X.D I) * w406007 := by
    rw [w135321 A fun r i => w023342 r (w090468 i), w477326 A hS k f I c₀ hc₀, w353089, ← w469546, ← w513159]
  have hpos : 0 < v485645 w (X.z.val (w693344 X.D I)) := (v485645 w).pos w632629
  by_cases hB0 : w693344 (⇑A.w107538) (v761929 X k f I) = 0
  · have h0 : w406007 = 0 := by
      rw [hB0, w374404.v767216] at w980278
      rcases mul_eq_zero.1 w980278.symm with h | h
      · exact absurd h (mul_ne_zero w948701 w632629)
      · exact h
    rw [h0, mul_zero, map_zero]
    exact w252979 _ w
  have hBI : w693344 (⇑A.w107538) (v761929 X k f (Subtype.val ∘ w143419)) ≠ 0 := by
    rw [← hI]
    exact hB0
  let p : B := ⟨(w143419, ⟨f, hf⟩), hBI⟩
  obtain ⟨w383109, hmw⟩ : ∃ x : ℝ, x = ∏ a ∈ S, max 1 (w440787 w (X.z.val a)) := ⟨_, rfl⟩
  have w313712 : ∀ T : Finset X.K, 1 ≤ ∏ a ∈ T, max 1 (w440787 w (X.z.val a)) := fun T =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun x _ => le_max_left _ _
  have hm1 : 1 ≤ w383109 := by
    rw [hmw]
    exact w313712 S
  have ha : ∀ a ∈ S, v485645 w (X.z.val a) ≤ w383109 := by
    intro a haS
    rw [hP.1, hmw, ← Finset.mul_prod_erase S (fun x => max 1 (w440787 w (X.z.val x))) haS]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (w313712 _))
  obtain ⟨e, he0, hinf, hnon⟩ := w700477 (v485645 w) w383109 hm1 ha p
  have w533272 : X.z.val (w693344 X.D (v761929 X k f (Subtype.val ∘ w143419) ∘ e)) ≠ 0 := he0
  have w896121 : v485645 w (X.z.val ψ * X.z.val (w693344 (⇑A.w107538) (v761929 X k f (Subtype.val ∘ w143419)))) ≤
      G g₁ * w383109 * v485645 w (X.z.val (w693344 X.D (v761929 X k f (Subtype.val ∘ w143419) ∘ e))) := hinf
  have w832921 : IsNonarchimedean (v485645 w) →
      v485645 w (X.z.val ψ * X.z.val (w693344 (⇑A.w107538) (v761929 X k f (Subtype.val ∘ w143419)))) ≤
        w383109 * v485645 w (X.z.val (w693344 X.D (v761929 X k f (Subtype.val ∘ w143419) ∘ e))) := hnon
  rw [← hI] at w533272 w896121 w832921
  have hcol : ∀ b, ∃ q : Φ, v761929 X k f I (e b) = q := by
    intro b
    refine Fin.addCases (motive := fun i => e b = i → ∃ q : Φ, v761929 X k f I i = q)
      (fun i hi => ?_) (fun b' _ => ⟨w143419 b', by rw [w155348, hI]; rfl⟩) (e b) rfl
    by_cases hik : i = k
    · rw [hik]
      exact ⟨⟨f, hf⟩, w217708 k f I⟩
    · refine (w533272 ?_).elim
      rw [w147000 A (v761929 X k f I ∘ e) b i (by rw [Function.comp_apply, hi, w707867 hik]),
        w374404.v767216]
  choose I' hI' using hcol
  have hcomp : v761929 X k f I ∘ e = Subtype.val ∘ I' := funext fun b => hI' b
  have hJ' : v485645 w (X.z.val (w693344 X.D (v761929 X k f I ∘ e))) ≤ v485645 w (X.z.val (w693344 X.D I)) := by
    rw [hcomp, hP.1, hP.1, hI]
    exact hIm I'
  have w759487 : t * w406007 * X.z.val (w693344 X.D I) =
      w962158 * (X.z.val ψ * X.z.val (w693344 (⇑A.w107538) (v761929 X k f I))) := by
    rw [w980278, w709570]
    ring
  have hA : v485645 w (t * w406007) * v485645 w (X.z.val (w693344 X.D I)) =
      v485645 w w962158 * v485645 w (X.z.val ψ * X.z.val (w693344 (⇑A.w107538) (v761929 X k f I))) := by
    rw [← map_mul, ← map_mul, w759487]
  have w728137 : v485645 w w962158 * w383109 ≤ ∏ a ∈ S, bound (ht (X.z.val a)) w := by
    rw [w547519, hmw, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg ((v485645 w).nonneg _) (zero_le_one.trans (le_max_left _ _)))
      fun a _ => ?_
    rw [hP.1]
    exact w472775 w (X.z.val a)
  have hm0 : 0 ≤ w383109 := zero_le_one.trans hm1
  rcases w with _ | q
  · have h1 : v485645 none (t * w406007) * v485645 none (X.z.val (w693344 X.D I)) ≤
        G g₁ * (v485645 none w962158 * w383109) * v485645 none (X.z.val (w693344 X.D I)) := by
      rw [hA]
      calc v485645 none w962158 * v485645 none (X.z.val ψ * X.z.val (w693344 (⇑A.w107538) (v761929 X k f I)))
          ≤ v485645 none w962158 * (G g₁ * w383109 * v485645 none (X.z.val (w693344 X.D I))) :=
            mul_le_mul_of_nonneg_left (w896121.trans (mul_le_mul_of_nonneg_left hJ'
              (mul_nonneg (Nat.cast_nonneg _) hm0))) ((v485645 none).nonneg _)
        _ = G g₁ * (v485645 none w962158 * w383109) * v485645 none (X.z.val (w693344 X.D I)) := by ring
    calc v485645 none (t * w406007) ≤ G g₁ * (v485645 none w962158 * w383109) := le_of_mul_le_mul_right h1 hpos
      _ ≤ G g₁ * ∏ a ∈ S, bound (ht (X.z.val a)) none := mul_le_mul_of_nonneg_left w728137 (Nat.cast_nonneg _)
      _ = G g₁ * Real.exp (∑ a ∈ S, ht (X.z.val a)) := by rw [w643720]; rfl
      _ ≤ bound (J / (g + 1)) none := hinfty
  · have h1 : v485645 (some q) (t * w406007) * v485645 (some q) (X.z.val (w693344 X.D I)) ≤
        v485645 (some q) w962158 * w383109 * v485645 (some q) (X.z.val (w693344 X.D I)) := by
      rw [hA]
      calc v485645 (some q) w962158 * v485645 (some q) (X.z.val ψ * X.z.val (w693344 (⇑A.w107538) (v761929 X k f I)))
          ≤ v485645 (some q) w962158 * (w383109 * v485645 (some q) (X.z.val (w693344 X.D I))) :=
            mul_le_mul_of_nonneg_left ((w832921 (hP.2.1 q)).trans (mul_le_mul_of_nonneg_left hJ' hm0))
              ((v485645 (some q)).nonneg _)
        _ = v485645 (some q) w962158 * w383109 * v485645 (some q) (X.z.val (w693344 X.D I)) := by ring
    calc v485645 (some q) (t * w406007) ≤ v485645 (some q) w962158 * w383109 := le_of_mul_le_mul_right h1 hpos
      _ ≤ ∏ a ∈ S, bound (ht (X.z.val a)) (some q) := w728137
      _ = bound (J / (g + 1)) (some q) := by rw [w643720]; rfl

end w439130.v917244.w831621
