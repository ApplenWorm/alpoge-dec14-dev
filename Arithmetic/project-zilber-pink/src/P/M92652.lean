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
    w846893.w935783 p ω a = ∑ β : w846893.v973332 dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2)
        := by
  rw [w846893.w935783, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem w342805 {K : Type} [Field K] {s : Set (w846893.v174850 dep)} {U : Submodule
    K (w846893.v129527 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := by
  rw [MvPolynomial.restrictSupport_eq_span]
  exact Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem w542970 (T : Finset ι) (β : w846893.v973332 dep) : (w344779 (v834982 dep T) β : ℝ) =
    w846893.w502878 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [w344779, v834982, w846893.w502878, h]

theorem w945650 {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (w344779 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  simp [w344779, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul, Finset.sum_ite_mem]

variable (S : w342987 dep)

def w995028 (t : w846893.v973332 dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (w646443 S.p)
    (w846893.v129527 (w646443 S.p) dep) where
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

private theorem w865260 {t : w846893.v973332 dep → ℕ} {L : S.m.N.Sub Unit} {φ} :
    φ ∈ w995028 S t L ↔ (S.v382616 t).v945542 (S.h.ϱ φ) ≤ L := Iff.rfl

theorem v544855 : (0 : ℝ) < S.p := by
  exact_mod_cast S.hp.out.pos
theorem v523752 (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := by
  exact one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)
theorem w719327 (d w : w846893.v973332 dep → ℕ) (β : w846893.v973332 dep) :
    S.w726233 (d + w) β = S.w726233 d β + w β / (S.p : ℝ) ^ (S.w396367 + β.1.2) := by
  simp [w342987.w726233, w779380.w726233, add_div]
theorem w179288 : Fintype.card (w846893.v973332 dep) * S.P.Δ ≤ S.P.N / 100 := by
  have h := mul_le_mul_of_nonneg_right S.ok.w421817 S.w161285.le
  have := mul_pos S.ok.ε_pos S.w161285
  rw [S.ok.w339360]
  nlinarith

private theorem w028071 :
    Fintype.card (w846893.v973332 dep) * (S.P.Δ + 2) ≤ 2 * (Fintype.card (w846893.v973332
        dep) * S.P.Δ) := by
  nlinarith [S.w360961, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep))]

variable {S} {t : w846893.v973332 dep → ℕ} {C₀ : ℝ}
theorem w214143 (h : S.v893965 t C₀) {s : w846893.v174850 dep} {d : w846893.v973332 dep → ℕ}
    (hd : d ∈ S.v015092 (t + s)) (β : w846893.v973332 dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.w726233 d β ∧ S.w726233 d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^
        β.1.2 := by
  obtain ⟨h1, h2⟩ := S.w101330.1 hd β
  have h3 : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (v523752 S _) (pow_pos (v544855 S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at h1 h2
  constructor <;> linarith [h.low β, h.high β]

theorem w014731 (h : S.v893965 t C₀) : w846893.w807993 S.p dep (w646443 S.p) 1 S.P.N ≤ w995028 S t
    (S.m.lift (S.X.v129527 S.P)) := by
  refine w342805 fun a ha => (S.w483318 a t).trans
    ((S.m.a.G.w020777 fun d hd _ => ?_).trans S.w347542)
  obtain ⟨s, hs, hd⟩ := hd
  have key := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (w214143 h hd β).1
  have ha : S.P.N ≤ _ := ha
  rw [← hs 1, w150651] at ha
  simp [Finset.sum_add_distrib] at key ha
  have := w028071 S
  show _ ≤ _
  linarith

theorem w185997 {Z : S.Ω.Sub Unit} {v : w529675 S.p dep S.P.N → w646443 S.p}
    (w573381 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ w995028 S t (S.m.lift Z)) : (S.v382616 t).v345744 v ≤
             S.w626286 t Z := by
  refine le_inf (Sub.v186788.2 fun x hx => ?_) (Sub.v186788.2 fun x hx => ?_) <;>
    obtain ⟨w, hw, rfl⟩ := Sub.w972515.1 hx
  · exact Sub.v998217.2 fun i => by simpa [Pi.smul_def] using (S.v382616 t).1.smul_mem (v i) hw
  · have := Sub.v186788.1 ((w865260 S).1 w573381) (Submodule.mem_map_of_mem hw)
    refine Submodule.mem_comap.2 ?_
    convert this using 1
    funext u
    simp [w442151, w342987.v494687, map_sum, map_smul]

theorem w484123 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.v129527 S.P) := by
  exact (S.m.w895121 Y).ge.trans (S.m.mono (sup_le_sup (inf_comm _ _).le S.w265151))

theorem w595755 {f : S.m.N.tov747052.w775052} (hf : f ∈ w846893.w189907 S.p (w646443 S.p) (dep :=
    w846893.w088082 dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.w396367 + β.1.2)) (U : S.m.N.Sub Unit) :
    U.v945542 f ≤ S.m.lift (S.X.v129527 S.P) := by
  refine (Sub.w316784 f le_top).trans ?_
  rw [← S.m.a.G.w566913]
  refine (S.w523429 hf _).trans ((S.m.a.G.w020777 fun d hd _ => ?_).trans S.w347542)
  obtain ⟨d', -, w, hw, rfl⟩ := hd
  have h0 : ∀ β, 0 ≤ S.w726233 d' β := fun β => by simp only [w342987.w726233, w779380.w726233]; positivity
  have := w028071 S
  have := w179288 S
  show _ ≤ _
  simp only [w719327, Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => h0 β, S.ok.w492416, S.cut, S.w161285,
      S.w360961]

theorem w205574 (h : S.v893965 t C₀) (z : w846893.v973332 dep → ℤ) (T : Finset ι) {θ : ℝ} {a :
    w846893.v174850 dep}
    (ha : w846893.w935783 S.p (w846893.w502878 T) a ≤ θ - 3 * Fintype.card
        (w846893.v973332 dep) * S.P.Δ) {J : S.m.N.tov747052.w775052}
    (w513829 : J ∈ w846893.w189907 S.p (w646443 S.p) (dep := w846893.w088082 dep) S.m.a.T fun w =>
             ∀ β, w β ≤ 2 * S.p ^ (S.w396367 + β.1.2)) :
    (S.v382616 t).v945542
        (w846893.val (dep := w846893.w088082 dep) S.m.a.T (w846893.w664217 S.p (w646443
            S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (w344779 (v834982 dep T)) 0 ((v834982 dep T).card * S.P.A - θ)) := by
  rw [Sub.w135733, Sub.w135733]
  refine (Sub.w316784 _ (Sub.w316784 _ (S.w483318 a t))).trans
    ((Sub.w316784 _ (S.w523429 w513829 _)).trans (S.m.a.G.w712659 fun d hd => S.m.move _ _ d
        _ ?_))
  obtain ⟨d', ⟨s, hs, hd'⟩, w, hw, rfl⟩ := hd
  have hb : ∀ β, (w β : ℝ) / (S.p : ℝ) ^ (S.w396367 + β.1.2) ≤ 2 := fun β => by
    rw [div_le_iff₀ (pow_pos (v544855 S) _)]; exact_mod_cast hw β
  have key : ∑ β ∈ v834982 dep T, (S.P.A - (2 * S.P.Δ + 6) - (s β : ℝ) / (S.p : ℝ) ^ β.1.2) ≤
      ∑ β ∈ v834982 dep T, (S.P.A + S.P.Δ - 3 - S.w726233 (d' + w) β) :=
    Finset.sum_le_sum fun β _ => by
      have := (w214143 h hd' β).2; rw [w719327]; linarith [hb β]
  rw [← hs, w150651] at ha
  simp only [← w542970, w945650] at ha
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  have hc : ((v834982 dep T).card : ℝ) ≤ Fintype.card (w846893.v973332 dep) := by
    exact_mod_cast Finset.card_le_univ _
  have := S.w360961
  simp only [Finset.sum_const, nsmul_eq_mul] at key
  nlinarith

theorem w444316 (h : S.v893965 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (w846893.w582451 S.p dep (w646443 S.p) (w846893.w502878 T) (θ - 3 * Fintype.card
        (w846893.v973332 dep) * S.P.Δ)).map
      (LinearMap.mulLeft (w646443 S.p) (S.h.e z)) ≤ w995028 S t (S.m.lift (S.w824822 z T θ)) := by
  rw [Submodule.map_le_iff_le_comap]
  refine w342805 fun a ha => Submodule.mem_comap.2 ?_
  obtain ⟨J, w513829, w032394⟩ := S.h.lift.point z
  refine (w865260 S).2 ?_
  rw [LinearMap.mulLeft_apply, map_mul, ← sub_add_cancel (S.h.ϱ (S.h.e z)) (_ * J), add_mul]
  exact (Sub.w588601 _ _ _).trans (sup_le ((Sub.w135733 _ _ _).le.trans
    ((w595755 w032394 _).trans (S.m.mono le_sup_right)))
    ((w205574 h (fun β => z β.1.1) T ha w513829).trans (w484123 _)))

theorem w336172 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : v080436 B | c ≤ v957874 s t ω} := by
  exact measurableSet_le measurable_const (w261979 s t)

theorem w401075 (h : S.v893965 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    w846893.w807993 S.p dep (w646443 S.p) (fun l => ω l) γ ≤ w995028 S t (S.m.lift (S.w257974 ω γ)) := by
  refine w342805 fun a ha => (S.w483318 a t).trans (S.m.a.G.v796781 fun d hd => ?_)
  obtain ⟨s, hs, hd⟩ := hd
  refine (S.m.w389415 d).trans ((w484123 _).trans (S.m.mono (sup_le_sup_right (inf_le_inf_left
      _ ?_) _)))
  rw [S.X.w536150]
  have hy := S.P.w880542 (B := w846893.v973332 dep)
  refine S.X.C.w872841 (S.P.w041753.inter (by measurability)) (w336172 _ _
      _) (Filter.Eventually.of_forall fun x hx => ?_)
  obtain ⟨⟨w573381, -⟩, hy⟩ := hx
  have ha : γ ≤ _ := ha
  rw [← hs, w150651] at ha
  show γ ≤ ∑ β, _
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have h1 := (w214143 h hd β).1
  have h2 := (abs_le.1 (hy β)).1
  have h3 := (w573381 β).1
  simp only [w478944.y, w340883] at h2 h3
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (NNReal.coe_nonneg _)

end w357961.w560388.w779380.w602720
