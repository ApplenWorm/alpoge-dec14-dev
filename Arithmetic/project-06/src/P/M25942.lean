module

public import P.M06566
import P.M50951
import P.M50206

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

private theorem w103737 {L : Type*} [w694147 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (w512847 : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := w919496.w472769 (inf_le_inf_left E w512847)
  have h₂ := w919496.w181751 E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := w919496.w391512 (Y ⊔ V') T
  have h₄ := w694147.w919790 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    w919496.w472769 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section w237707
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w416544 {g : M.tov747052.w775052} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.w884235 (g ^ n) ⊥) : w553964 (A.v945542 (Polynomial.aeval g f) : M.Sub Unit) = w553964 A := by
  have w073250 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := w073250.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.w884235 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.w830938 _).ge.trans ?_)
    rw [← one]
    refine (Sub.w588601 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.w135733] <;>
      refine (Sub.w316784 _ ((Sub.w702029 _).l_le ?_)).trans (Sub.w257148 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [w193360 (Polynomial.aeval g f) A, bot, w629957, add_zero]

private theorem w416304 {g : M.tov747052.w775052} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.w884235 (g ^ n) ⊥) (h : ∀ i ≤ n, A.v945542 (g ^ i) ≤ B) : A.v945542 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.w962122 fun i _ => (Sub.w245241 _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.w135733]
    exact ((Sub.w316784 _ ((Sub.w702029 _).l_le hA)).trans (Sub.w257148 _).le).trans bot_le
end w237707

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace w342987
variable (S : w342987 dep)

private theorem w160482 : (S.w856897 : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.w161285.le

private theorem w265841 : 8 ≤ S.P.N := by
  have h₁ := S.w360961
  have h₂ := S.ok.w421817
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) * S.P.ε := by positivity
  rw [S.ok.w339360] at h₁
  nlinarith [S.w161285]

private theorem w895583 (c : ℝ) :
    MeasurableSet (S.P.w682062 ∩ {ω | ∀ β' : w846893.v973332 dep, S.P.y ω β' ≤ c}) := by
  have := S.P.w880542 (B := w846893.v973332 dep)
  refine S.P.w041753.inter ?_
  measurability

private theorem w065543 {ω : v080436 (w846893.v973332 dep)} (h : ω ∈ S.P.w682062) (β : w846893.v973332 dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [w340883] at h₁
  exact ⟨(h.2 β).1, by simp only [w478944.y]; linarith⟩

private theorem w481660 : (w733344 (w957165 dep) S.κ).real (S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (w846893.v973332 dep)) := by
  have hN := S.w265841
  have w815254 := S.w160482
  let G : Set (w846893.v973332 dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2} ⊆ S.P.w040854 G := fun ω h =>
    ⟨h.1.1, fun β => (S.w065543 h.1 β).1, fun β => by linarith [(S.w065543 h.1 β).2, h.2 β]⟩
  have w907786 : volume.real G = (3 * S.P.N) ^ Fintype.card (w846893.v973332 dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.w543108 G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [w907786] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (w846893.v973332 dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (w846893.v973332 dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.w421817, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem w971354 (β : w846893.v973332 dep) :
    w553964 (S.X.C.cell (S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.w856897)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.w856897 - 2) _ S.P.s (S.w895583 _) S.ok.w356112
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [w478944.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.w065543 h.1 β
    have w938749 := S.ok.w938749 β
    simp only [w478944.y] at h₁
    have hj : (0 : ℝ) < (w957165 dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (w957165 dep β * (ω β).1 + (ω β).2) / (w957165 dep β + 1) + (S.P.A + S.P.Δ) / (w957165 dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (w957165 dep β)) (h₀.trans h₁.le)]
    linarith [S.w160482, S.w161285]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.w481660 (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem w050165 (β : w846893.v973332 dep) :
    w553964 (S.m.lift (S.X.C.cell (S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.w856897))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  have meet := S.w971354 β
  set E := S.X.C.cell (S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.w856897) with hY
  let T : Set (v080436 (w846893.v973332 dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.w450023 (B := w846893.v973332 dep)
  have hK : S.X.v436134 S.P ≤ S.X.C.cell S.P.w207015ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.w816944 _ _ hV.compl hT]
    refine S.X.C.w872841 (S.P.w352401.diff S.P.w041753) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.w207015 ⊔ Y ⊓ S.X.C.cell S.P.w207015ᶜ :=
    S.X.w402734 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have w630835 : w553964 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.v436134 S.P)) ≤ w553964 (E ⊓ Y) + val (S.X.C.cell T) :=
    w103737 (S.X.C.w966704 hV) keep
      (S.X.C.w872841 (S.w895583 _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.w950659 T hT, S.X.law] at w630835
  rw [← S.m.w895121 Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.w459166 _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [w168669 (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.v436134 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    w847496 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.v436134 S.P) ⊓ S.X.v436134 S.P)]

private theorem w623880 (β : w846893.v973332 dep) (i : ℕ) :
    S.w219439 β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [w219439, ← pow_mul, map_pow]

private theorem w543982 (β : w846893.v973332 dep) (i : ℕ) {H H' : Set (w846893.v973332 dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.w726233 d' β = S.w726233 d β + i → (∀ β' ≠ β, S.w726233 d' β' = S.w726233 d β') → d' ∈ H') :
    (S.m.a.G.v121055 H).v945542 (S.w219439 β ^ i) ≤ S.m.a.G.v121055 H' := by
  have mv := S.w066179 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← w623880] at mv
  refine (S.m.a.G.w651474 (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.w020777 ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [w779380.w726233, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [w779380.w726233, Finsupp.single_eq_of_ne hβ]

private theorem w893205 : S.m.a.G.v121055 {d | ∀ β', S.w726233 d β' ≤ 2 * S.w856897} ≤
    S.m.lift (S.X.C.cell (S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2})) := by
  refine S.m.a.G.v796781 fun d hd => (S.m.w389415 d).trans (S.m.mono (S.X.C.w872841 ?_ (S.w895583 _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.w880542 (B := w846893.v973332 dep)
    refine S.P.w041753.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem w702320 (β : w846893.v973332 dep) {J : S.m.N.tov747052.w775052}
    (w513829 : J ∈ w846893.w189907 S.p (w646443 S.p) (dep := w846893.w088082 dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.w396367 + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.v121055 {d | S.w726233 d β ≤ S.w856897}).v945542
      (w165243 S.m.a.T (w846893.w664217 S.p (w646443 S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.w856897)) := by
  have w269544 : w344779 {β} = Pi.single β 1 := by
    funext β'
    simp [w344779, Pi.single_apply]
  rw [Sub.w135733, ← w269544]
  refine (Sub.w316784 _ (S.w523429 w513829 _)).trans (S.m.a.G.w712659 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.w396367 + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.w396367 + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.w726233 (d + w) β = S.w726233 d β + (w β : ℝ) / (S.p : ℝ) ^ (S.w396367 + β.1.2) := by
    simp only [w779380.w726233, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.w726233 d β ≤ S.w856897 from hd]

theorem v846113 (β : w846893.v973332 dep) :
    w553964 (Sub.w884235 (S.w219439 β ^ S.w856897) ⊥ ⊓ S.m.a.G.v121055 {d | S.w726233 d β ≤ S.w856897 ∧ ∀ β', S.w726233 d β' ≤ 2 * S.w856897}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  obtain ⟨J, w513829, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.w219439 β) f := e
  rw [← w416544 hf inf_le_left]
  refine (w168669 (le_inf ?_ ?_)).trans (S.w050165 β)
  · refine (w416304 f inf_le_left fun i hi => ?_).trans S.w893205
    refine (Sub.w316784 _ inf_le_right).trans (S.w543982 β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    exact (Sub.w316784 _ (inf_le_right.trans (S.m.a.G.w020777 fun d hd _ => hd.1))).trans (S.w702320 β w513829)

private theorem w118637 (T : Finset (w846893.v973332 dep)) :
    w553964 (Sub.w884235 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.w856897))) ⊥ ⊓
      S.m.a.G.v121055 {d | (∀ β ∈ T, S.w726233 d β ≤ S.w856897) ∧ ∀ β, S.w726233 d β ≤ 2 * S.w856897}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.w884235 (1 : S.m.N.tov747052.w775052) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.w830938 _).ge.trans ((Sub.w702029 _).l_u_le _))
    simp [bot, w629957]
  | insert β T hβ ih =>
    rw [w193360 (S.w219439 β ^ S.w856897), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← w623880]
    refine add_le_add ((w168669 (le_inf ?_ ?_)).trans ih) ((w168669 (le_inf inf_le_right ?_)).trans (S.v846113 β))
    · refine (Sub.w702029 _).le_u ?_
      rw [← Sub.w135733]
      exact (Sub.w702029 _).l_le inf_le_left
    · refine (Sub.w316784 _ inf_le_right).trans
        (S.w543982 β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.w020777 fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : w553964 (S.v569334 ⊓ S.m.a.G.v121055 {d | ∀ β, S.w726233 d β ≤ S.w856897}) ≤
    5 * Fintype.card (w846893.v973332 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  refine le_trans (w168669 (inf_le_inf_left _ (S.m.a.G.w020777 fun d hd _ => ?_)))
    ((S.w118637 Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.w856897]⟩
  · rw [Finset.card_univ]
    ring
end w342987

end w357961.w560388.w779380
