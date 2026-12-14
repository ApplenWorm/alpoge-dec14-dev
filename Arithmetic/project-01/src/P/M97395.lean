import P.M99354
import P.M55080
import P.M61738
import P.M85386
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace ComplexOrder
open w341306 w341306.w776185
namespace w675311.w776185
namespace w036596
variable {n r r' : ℕ}

theorem w765584 (x y : Fin r → ℂ) : ⟪ev x, ev y⟫_ℂ = star x ⬝ᵥ y := by simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem w451356 (x : Fin r → ℂ) : w142498 x = ‖ev x‖ ^ 2 := by simp [w142498, EuclideanSpace.norm_sq_eq]

theorem fin {S : Matrix (Fin r) (Fin r) ℂ} {S' : Matrix (Fin r') (Fin r') ℂ} {U : Matrix (Fin r') (Fin r) ℂ} {x : Fin r → ℂ}
    {ε : ℂ} (hε : ‖ε‖ = 1) (h1 : Uᴴ * S' * U = S) (h2 : S'ᴴ * S' = 1) (h3 : S *ᵥ x = ε • x) : w142498 x ≤ w142498 (U *ᵥ x) := by
  have a : star x ⬝ᵥ S *ᵥ x = star (U *ᵥ x) ⬝ᵥ S' *ᵥ (U *ᵥ x) := by
    rw [← h1, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  generalize U *ᵥ x = x' at a
  have b : ‖ev (S' *ᵥ x')‖ = ‖ev x'‖ :=
    w306342.w339795 (by rw [w765584, w765584, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec])
  have c := norm_inner_le_norm (𝕜 := ℂ) (ev x') (ev (S' *ᵥ x'))
  rw [w765584, ← a, h3, dotProduct_smul, ← w765584, b, norm_smul, hε, one_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, ← sq] at c
  rw [w451356, w451356]
  exact c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : w451715 n V} {Z : w990568 n}

theorem v509967 (K : v827334 G Z) (b : Fin r → Completion K.S) (Ω : Z.M → ℂ) : K.v500975 b [] Ω = co b (K.top Ω) := one_mulVec _
theorem v189870 (K : v827334 G Z) (b : Fin r → Completion K.S) (μ : Z.M → E n →L[ℝ] E n) (l : List (Z.M → E n →L[ℝ] E n))
    (Ω : Z.M → ℂ) : K.v500975 b (μ :: l) Ω = w718061 b (K.w076561 μ) *ᵥ K.v500975 b l Ω := by
  rw [v827334.v500975, v827334.v500975, List.map_cons, List.prod_cons, mulVec_mulVec]

theorem w524161 [FiniteDimensional ℂ V] (H : w623878) (K : v827334 G Z) {b : Fin r → Completion K.S} (f : K.P.w012146 b) {Ω : Z.M → ℂ}
    (t : v256876 (n := n) Ω) (l : List (Z.M → E n →L[ℝ] E n)) (w : ∀ μ ∈ l, w654877 (w718061 b K.P.T) (w718061 b (K.w076561 μ)) (-2)) :
    w718061 b K.P.σ *ᵥ K.v500975 b l Ω = (-1 : ℂ) ^ l.length • K.v500975 b l Ω := by
  obtain ⟨-, -, w894543, -, w743280, w399601, -⟩ := H.w399263 K.S K.P ((H.w254642 n V G Z).2 K).1 r b f
  rw [w399601]
  induction l with
  | nil =>
    have h1 := (w894543 _ (w032855.w560129 K.P)).2 ((K.top Ω : K.S) : Completion K.S)
    have h2 : K.P.T.completion ((K.top Ω : K.S) : Completion K.S) = (((n : ℂ) • K.top Ω : K.S) : Completion K.S) := by
      rw [← (H.w774718 n V G Z K Ω t).2.2.2.1]
      simp
    rw [h2, w032855.w811128] at h1
    rw [v509967]
    exact ((H.A1 _ n (w718061 b K.P.T)).2.2.2 (Fin r → ℂ) (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom 0 _ n.zero_le
      (h1.symm.trans (by simp [v272779]))).2
  | cons μ l ih =>
    have a := (((H.A1 _ K.P.n (w718061 b K.P.T)).2.2.1 w743280).2.2.2.2.2.2.1 _ (w μ (List.mem_cons_self ..))).2.2
    rw [v189870, mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, ih fun ν h => w ν (List.mem_cons_of_mem _ h), mulVec_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

end w036596

open w036596 in
theorem w345772 : w623878 → w922719 → w480528 := by
  intro H w685942 n V _ _ _ G Z K g h K'
  refine ⟨fun F hF => ?_, fun r r' b b' l Ω f f' t w => ?_⟩
  · have c1 := (w685942 n Z g fun x => ⟨_, Z.w499379 x, mem_chart_source _ x, continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
      (((H.w033410 n V G (Z.v382633 g h)).2.2.1 _ (Z.w499379 x) _ (mem_chart_target _ x)).2.1 j k).continuousAt⟩).comp
      (Continuous.prodMk_right (0 : ℝ))
    have c2 : Continuous fun x => (g x).det.re / (Z.g x).det.re := c1.congr fun x => by simp
    have w915672 : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
    have w905775 : Continuous fun x => ((F x * ((g x).det.re / (Z.g x).det.re) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.mul c2)
    obtain ⟨m, c, A, hA, w511153⟩ := w260135.v738330 H.tov285448 Z
    have v₀ := K'.w907786.1
    have v₁ := K.w907786.1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    refine w260135.w497879 (X := (Z.v382633 g h).M) (Y := Z.M) K'.μ K.μ id continuous_id (fun l => (c l).source)
      (fun l => (c l).open_source) (fun z => (w511153 z).imp fun l h => h.1) w915672 w905775 fun l B hB w734432 => ?_
    refine (K'.w907786.2.2 (c l) (hA l).1 _ w915672 B hB w734432).trans (Eq.trans ?_ (K.w907786.2.2 (c l) (hA l).1 _ w905775 B hB w734432).symm)
    refine congrArg _ (funext fun y => ?_)
    obtain ⟨p1, p2, -⟩ := (H.w400965 n).2.1 _ (Z.pos ((c l).symm y))
    obtain ⟨-, w105579, -⟩ := (H.w400965 n).2.1 _ (h.1 ((c l).symm y))
    have w042049 : (((Z.g ((c l).symm y)).det.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
    change _ * (g ((c l).symm y)).det * _ = _
    rw [Complex.ofReal_mul, Complex.ofReal_div, ← w105579, ← p2]
    rw [← p2] at w042049
    field_simp
  · let Φ : Z.M ≃ₜ (Z.v382633 g h).M := Homeomorph.refl Z.M
    have w601501 : ∀ c, v037707 Φ c = c := fun c => OpenPartialHomeomorph.refl_trans c
    have w309973 : w826695 Φ := fun z => by
      rw [w601501]
      exact ((H.D1 n Z).1 _ (Z.w499379 z)).1
    obtain ⟨e, he, -⟩ := H.w260135 n V G _ K' Z K Φ w309973
    obtain ⟨e', w681963, -⟩ := H.w260135 n V G Z K _ K' Φ.symm ((H.w047994 n Z _ Φ).1 w309973).1
    have iso := (H.w645496 n V G _ K' Z K Φ w309973 e e' he w681963).1
    have p := ((H.w254642 n V G Z).2 K).1
    have p' := ((H.w254642 n V G _).2 K').1
    have w140793 : ∀ s x, K.ι (e s) x = K'.ι s x := fun s x => by
      have := he _ ((H.D1 n Z).1 _ (Z.w499379 x)).1 s _ (mem_chart_target _ x)
      rw [w601501] at this
      exact ((H.D2 n V G Z).1 _ x).1.symm.trans (this.trans ((H.D2 n V G Z).1 _ x).1)
    have w032096 : ∀ X' X a, K'.w140551 X' a → K.w140551 X a → v978183 e e' X' = X := fun X' X a a' a₀ =>
      ContinuousLinearMap.ext fun u => K.inj (funext fun x => (w140793 (X' (e' u)) x).trans ((a' _ x).trans
        ((congrArg (a x) ((w140793 _ x).symm.trans (congrArg (K.ι · x) (iso.right u)))).trans (a₀ u x).symm)))
    have w466947 : ∀ (Z : w990568 n) (K : v827334 G Z), K.w140551 K.P.N fun _ => G.N := fun Z K =>
      (H.w655658 n V G Z K).1 (fun _ => G.N) ((H.w033410 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
    obtain ⟨-, -, w823203, w748634, -⟩ := H.w442963 K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f
    obtain ⟨-, c2, w915672, -⟩ := H.w455145 K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f (w032096 _ _ _ (w466947 _ K') (w466947 Z K))
    have key : ∀ l : List (Z.M → E n →L[ℝ] E n), (∀ μ ∈ l, w645109 μ) → w127261 b' b e' *ᵥ K.v500975 b l Ω = K'.v500975 b' l Ω := by
      intro l w
      induction l with
      | nil =>
        have o := H.w774718 n V G Z K Ω t
        have o' := H.w774718 n V G _ K' Ω t
        have q : e (K'.top Ω) = K.top Ω := K.inj (funext fun x => (w140793 _ x).trans ((congrFun o'.1 x).trans (congrFun o.1 x).symm))
        rw [v509967, v509967 K', ← q, w915672 _ o'.2.2.1, mulVec_mulVec, w823203, one_mulVec]
      | cons μ l ih =>
        have k := w μ (List.mem_cons_self ..)
        obtain ⟨a1, -, a3, -⟩ := H.K1 n V G _ K' μ k
        have q := c2 _ a3
        rw [w032096 _ _ _ a1 (H.K1 n V G Z K μ k).1] at q
        rw [v189870, v189870 K', ← ih fun ν h => w ν (List.mem_cons_of_mem _ h), ← q, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, w823203, Matrix.one_mul]
    obtain ⟨-, -, -, w258653, w743280, w399601, -⟩ := H.w399263 K'.S K'.P p' r' b' f'
    rw [← key l fun μ m => (w μ m).1]
    refine fin (by simp) w748634 ?_ (w524161 H K f t l fun μ m => (w μ m).2)
    rw [← w258653 _ _ (H.w971503 _ _ p'.1).2.2.2.1, w399601]
    exact ((H.A1 _ _ _).2.2.1 w743280).2.2.2.2.1

end w675311.w776185
