module

public import P.M69628
public import P.M50951

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w602720
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem w150651 (p : ℕ) (ω : ι → ℝ) (a : w846893.v174850 dep) :
    w846893.w935783 p ω a = ∑ β : w846893.v973332 dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [w846893.w935783, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem w342805 {K : Type} [Field K] {s : Set (w846893.v174850 dep)} {U : Submodule K (w846893.v129527 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem w542970 (T : Finset ι) (β : w846893.v973332 dep) : (w344779 (v834982 dep T) β : ℝ) = w846893.w502878 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [w344779, v834982, w846893.w502878, h]

theorem w945650 {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (w344779 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [w344779, h]]
  exact Finset.sum_congr rfl fun β h => by simp [w344779, h]

variable (S : w342987 dep)

def w995028 (t : w846893.v973332 dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (w646443 S.p) (w846893.v129527 (w646443 S.p) dep) where
  carrier := {φ | (S.v382616 t).v945542 (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.w588601 _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.w661116]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.w245241 _ _ _).trans hφ

theorem v544855 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem v523752 (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem w130278 (d : w846893.v973332 dep → ℕ) (β : w846893.v973332 dep) : 0 ≤ S.w726233 d β := by
  have := v544855 S
  unfold w342987.w726233 w779380.w726233
  positivity
theorem w719327 (d w : w846893.v973332 dep → ℕ) (β : w846893.v973332 dep) :
    S.w726233 (d + w) β = S.w726233 d β + w β / (S.p : ℝ) ^ (S.w396367 + β.1.2) := by
  simp only [w342987.w726233, w779380.w726233, Pi.add_apply, Nat.cast_add, add_div]
theorem w179288 : Fintype.card (w846893.v973332 dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.w421817
  have := S.ok.ε_pos
  have := S.w161285
  rw [S.ok.w339360]
  nlinarith

variable {S} {t : w846893.v973332 dep → ℕ} {C₀ : ℝ}
theorem w214143 (h : S.v893965 t C₀) {s : w846893.v174850 dep} {d : w846893.v973332 dep → ℕ} (hd : d ∈ S.v015092 (t + s)) (β : w846893.v973332 dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.w726233 d β ∧ S.w726233 d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.w101330.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (v523752 S _) (pow_pos (v544855 S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem w014731 (h : S.v893965 t C₀) : w846893.w807993 S.p dep (w646443 S.p) 1 S.P.N ≤ w995028 S t (S.m.lift (S.X.v129527 S.P)) := by
  refine w342805 fun a (ha : S.P.N ≤ _) => ?_
  refine (S.w483318 a t).trans (le_trans (S.m.a.G.w020777 ?_) S.w347542)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (w214143 h hd β).1
  rw [← hs, w150651] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (w846893.v973332 dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (w846893.v973332 dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem w185997 {Z : S.Ω.Sub Unit} {v : w529675 S.p dep S.P.N → w646443 S.p}
    (w573381 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ w995028 S t (S.m.lift Z)) : (S.v382616 t).v345744 v ≤ S.w626286 t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.w972515.1 hx
  refine ⟨Sub.v998217.2 fun a => (S.v382616 t).1.smul_mem (v a) hg, w573381 ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [w442151, w342987.v494687]

theorem w484123 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.v129527 S.P) := by
  rw [← S.m.w895121 Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.w265151 _)

theorem w595755 {f : S.m.N.tov747052.w775052} (hf : f ∈ w846893.w189907 S.p (w646443 S.p) (dep := w846893.w088082 dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.w396367 + β.1.2)) (U : S.m.N.Sub Unit) :
    U.v945542 f ≤ S.m.lift (S.X.v129527 S.P) := by
  refine (Sub.w316784 f (le_top.trans S.m.a.G.w566913.ge)).trans ((S.w523429 hf _).trans ?_)
  refine le_trans (S.m.a.G.w020777 ?_) S.w347542
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (w846893.v973332 dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (w846893.v973332 dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.w726233 d β := Finset.sum_nonneg fun β _ => w130278 S d β
  show _ ≤ _
  simp only [w719327, Finset.sum_add_distrib]
  linarith [w179288 S, S.cut, S.ok.w492416, S.w360961, S.w161285]

theorem w205574 (h : S.v893965 t C₀) (z : w846893.v973332 dep → ℤ) (T : Finset ι) {θ : ℝ} {a : w846893.v174850 dep}
    (ha : w846893.w935783 S.p (w846893.w502878 T) a ≤ θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ) {J : S.m.N.tov747052.w775052}
    (w513829 : J ∈ w846893.w189907 S.p (w646443 S.p) (dep := w846893.w088082 dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.w396367 + β.1.2)) :
    (S.v382616 t).v945542
        (w846893.val (dep := w846893.w088082 dep) S.m.a.T (w846893.w664217 S.p (w646443 S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (w344779 (v834982 dep T)) 0 ((v834982 dep T).card * S.P.A - θ)) := by
  rw [Sub.w135733, Sub.w135733]
  refine (Sub.w316784 _ ((Sub.w316784 J (S.w483318 a t)).trans (S.w523429 w513829 _))).trans ?_
  refine S.m.a.G.w712659 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have w038678 : ∀ β ∈ v834982 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.w726233 (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.w396367 + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (v544855 S) _)).2 (by exact_mod_cast hw β)
    linarith [w719327 S d w β, (w214143 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum w038678)
  rw [← hs, w150651] at ha
  simp only [← w542970, w945650] at ha
  have card : ((v834982 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (w846893.v973332 dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.w360961]) (by linarith [S.w360961])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem w444316 (h : S.v893965 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (w846893.w582451 S.p dep (w646443 S.p) (w846893.w502878 T) (θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ)).map
      (LinearMap.mulLeft (w646443 S.p) (S.h.e z)) ≤ w995028 S t (S.m.lift (S.w824822 z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (w342805 fun a ha => ?_)
  obtain ⟨J, w513829, err⟩ := S.h.lift.point z
  have main := (w205574 h (fun β => z β.1.1) T ha w513829).trans (w484123 _)
  have small := (w595755 err ((S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.w824822 z T θ))
  rw [← Sub.w135733] at small
  have total := (Sub.w588601 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem w336172 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : v080436 B | c ≤ v957874 s t ω} := measurableSet_le measurable_const (w261979 s t)

theorem w401075 (h : S.v893965 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    w846893.w807993 S.p dep (w646443 S.p) (fun l => ω l) γ ≤ w995028 S t (S.m.lift (S.w257974 ω γ)) := by
  refine w342805 fun a (ha : γ ≤ _) => ?_
  refine (S.w483318 a t).trans (S.m.a.G.v796781 ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.w389415 d).trans (le_trans (S.m.mono ?_) (w484123 _))
  have w766448 : MeasurableSet {x : v080436 (w846893.v973332 dep) | ∀ β, |S.P.y x β - S.w726233 d β| ≤ 2} := by
    have := S.P.w880542 (B := w846893.v973332 dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.w536150]
  refine S.X.C.w872841 (S.P.w041753.inter w766448) (w336172 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, w305471⟩
  rw [← hs, w150651] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.w726233 d β := (abs_le.1 (w305471 β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(w214143 h hd β).1, S.w360961]) (ω _).2

end w357961.w560388.w779380.w602720
