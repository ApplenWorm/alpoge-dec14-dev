module

public import P.M29448
public import P.M17319
public import P.M91836
public import P.M62172
public import P.M19582
import P.M42264
import P.M83421

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w922516 {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (w646443 p) A]
    {T : w846893.v174850 (w846893.w088082 dep) →₀ A} {D : ℕ}
    (h : w846893.w710721 p (w646443 p) T)
    (w469651 : ∀ I (β : w846893.v973332 dep),
      p ^ (D + β.1.2 + 1) ≤ w846893.w731930 p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (v352836 p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := w846893.v118388 p dep (w646443 p)
  obtain ⟨ϱ, ν, hL⟩ := hl A D T h w469651
  obtain ⟨μ, hμ⟩ := w611122.w373096 (K := w646443 p) ν fun β γ =>
    w611122.w864581 h (hL.w870149 β) (hL.w870149 γ)
  obtain ⟨b, hb⟩ := w611122.v059528 (π N) {a | w846893.w935783 p 1 a < N}
    (hd.surj N hN) (by
      rw [hd.ker N hN, w846893.w807993]
      congr 1
      ext a
      simp [not_lt])
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ : (fun β => μ (MvPolynomial.X β)) = ν) ▸ hL, b, hb⟩⟩
theorem v974137.v036057 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
    {Ω : w322504.{0} (w646443 p)} {κ : ℝ}
    {X : w207321 p Ω j κ} {P : w478944} {D : ℕ} (m : v974137 X P D) (h : P.R + P.Δ + 3 ≤ p)
    (I : w846893.v174850 (w088082 j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ w846893.w731930 p I β) : m.a.T I = 0 := by
  refine w611122.w947037 m.a.G fun d => ?_
  by_cases w713276 : m.a.G.π (d + w846893.w731930 p I) = 0
  · rw [m.a.w378219 I d, w713276, zero_mul]
  have h1 := m.top _ w713276 β
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [w726233, div_le_iff₀ (pow_pos hp _)] at h1
  have h2 : (p : ℝ) ^ (D + j β + 1) ≤ (d + w846893.w731930 p I) β := by
    exact_mod_cast hI.trans (Nat.le_add_left _ _)
  rw [pow_succ] at h2
  nlinarith [pow_pos hp (D + j β)]
namespace w342987
variable (S : w342987 dep)
abbrev w726233 (d : w846893.v973332 dep → ℕ) (β : w846893.v973332 dep) : ℝ :=
  w779380.w726233 S.p (w957165 dep) S.w396367 d β

private theorem w421817 : S.P.ε ≤ 1 / 100 := by
  have h0 : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.cast_nonneg _
  nlinarith [S.ok.w421817, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le]
private theorem w916685 : 0 < S.P.Δ := by
  by_contra h
  nlinarith [S.ok.w641148, S.ok.ε_pos]
private theorem v544855 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem w161285 : 0 < S.P.N := by
  by_contra h
  nlinarith [S.ok.w339360, S.w916685, S.ok.ε_pos]
theorem w360961 : 8 ≤ S.P.Δ := by nlinarith [S.ok.w641148, S.w421817, S.w916685]
theorem w314989 : S.P.N ≤ S.p := by linarith [S.ok.w492416, S.cut, S.w161285, S.w916685]
theorem w926815 : 0 < S.w818240 := Finset.prod_pos fun _ _ => pow_pos S.v544855 _
theorem w265151 : S.X.v436134 S.P ≤ S.X.v129527 S.P := by
  refine S.X.C.w872841 (S.P.w352401.diff S.P.w041753) S.P.w190127
    (HasSubset.Subset.eventuallyLE ?_)
  rintro ω ⟨hM, hg⟩
  refine ⟨hM, ?_⟩
  by_cases w573381 : ∃ β, S.P.A + S.P.Δ ≤ w340883 ω β
  · exact Or.inl w573381
  push_neg at w573381
  obtain ⟨β, hβ⟩ := not_forall.1 fun (h' : ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.R) =>
    hg ⟨fun β => ⟨(hM β).1, w573381 β⟩, h'⟩
  have := Finset.single_le_sum (fun γ _ => (hM γ).2) (Finset.mem_univ β)
  exact Or.inr (show S.P.N ≤ ∑ γ, (ω γ).2 by
    linarith [not_lt.1 (not_and.1 hβ (hM β).2), S.ok.w492416, S.w161285])
theorem w298902 : S.X.v129527 S.P ≤ S.X.M S.P :=
  S.X.C.w872841 S.P.w190127 S.P.w352401
    (HasSubset.Subset.eventuallyLE Set.inter_subset_left)
private theorem w246950 :
    S.P.w178482 \ S.P.w179815 = S.P.w040854 (w790592 (w846893.v973332 dep) S.P.N) := by
  ext ω
  simp [w478944.w178482, w478944.w179815, w478944.w040854, w478944.w207015, w790592, w799124, forall_and]
  tauto
private theorem w184124 : MeasurableSet (w790592 (w846893.v973332 dep) S.P.N) := by
  simp only [w790592, w799124, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.iInter fun β => measurableSet_le measurable_const
    (measurable_pi_apply β)).inter ((measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))
theorem w201863 : S.X.w702372 S.P =
    (w733344 (w957165 dep) S.κ).real (S.P.w040854 (w790592 (w846893.v973332 dep) S.P.N)) := by
  have hO := S.P.w190127 (B := w846893.v973332 dep)
  have hM := S.P.w352401 (B := w846893.v973332 dep)
  have hsub : (S.P.w179815 : Set (v080436 (w846893.v973332 dep))) ⊆ S.P.w178482 := Set.inter_subset_left
  rw [w207321.w702372, w919496.rel, w207321.M, w207321.v129527, ← S.X.C.w391559 _ _ hM hO, Set.inter_eq_right.2 hsub,
    S.X.C.w950659 _ hM, S.X.C.w950659 _ hO, ← measureReal_sdiff hsub hO, w246950, S.X.law]
private theorem w304045 {x : w846893.v973332 dep → ℝ}
    (hx : x ∈ w790592 (w846893.v973332 dep) S.P.N) (β) : 0 ≤ x β ∧ x β ≤ 4 * S.P.N :=
  ⟨hx.1 β, by
    linarith [Finset.single_le_sum (fun γ _ => hx.1 γ) (Finset.mem_univ β), hx.2.1, S.w161285]⟩
theorem w391641 : |S.X.w702372 S.P - S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N)| ≤
    10 * Fintype.card (w846893.v973332 dep) * S.P.ε *
      (S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N)) := by
  rw [S.w201863]
  exact S.ok.w543108 _ S.w184124 fun x hx => S.w304045 hx
private theorem w778085 :
    S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep) ≤ 2 * S.X.w702372 S.P := by
  have h0 : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.cast_nonneg _
  have hb : (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.Δ < S.P.N := by
    rw [S.ok.w339360]
    nlinarith [S.ok.w421817, S.ok.ε_pos, S.w161285, mul_nonneg h0 S.ok.ε_pos.le]
  have hG : Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) S.P.Δ) ⊆
      w790592 (w846893.v973332 dep) S.P.N := fun x hx => by
    simp at hx
    refine ⟨fun β => (hx β).1, ?_, by simp⟩
    have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (hx β).2.le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have w573381 : volume.real (Set.pi Set.univ fun _ : w846893.v973332 dep => Set.Ico (0 : ℝ) S.P.Δ) =
      S.P.Δ ^ Fintype.card (w846893.v973332 dep) := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal fun _ => S.w916685.le]
    simp
  have h := (abs_le.1 (S.ok.w543108 _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun x hx => S.w304045 (hG hx))).1
  rw [w573381] at h
  have hm : (w733344 (w957165 dep) S.κ).real (S.P.w040854 (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) S.P.Δ)) ≤
      S.X.w702372 S.P := by
    rw [S.w201863]
    exact measureReal_mono (Set.inter_subset_inter_right _ fun ω h => hG h)
  nlinarith [S.ok.w421817, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le,
    mul_pos S.ok.r_pos (pow_pos S.w916685 (Fintype.card (w846893.v973332 dep)))]
theorem w309776 : 0 < S.X.w702372 S.P := by
  linarith [S.w778085,
    mul_pos S.ok.r_pos (pow_pos S.w916685 (Fintype.card (w846893.v973332 dep)))]
theorem w797967 : S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep) ≤ 2 * S.X.w702372 S.P :=
  S.w778085
theorem w101330 {t d : w846893.v973332 dep → ℕ} : d ∈ S.v015092 t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.w726233 d β ∧ S.w726233 d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  simp only [v015092, Set.mem_setOf_eq, w726233, w779380.w726233]
  refine forall_congr' fun β => ?_
  have hr : (0 : ℝ) < (S.p : ℝ) ^ β.1.2 := pow_pos S.v544855 _
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.floor_eq_iff (by positivity), pow_add, ← div_div,
    div_le_div_iff_of_pos_right hr, div_lt_div_iff_of_pos_right hr]
  push_cast
  exact Iff.rfl
theorem w164745 {t d : w846893.v973332 dep → ℕ} (s : w846893.v973332 dep → ℕ) :
    d + S.p ^ S.w396367 • s ∈ S.v015092 (t + s) ↔ d ∈ S.v015092 t := by
  simp [v015092, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos S.w396367)]
theorem w347542 : S.m.a.G.v121055 {d | S.P.N + Fintype.card (w846893.v973332 dep) * (S.P.Δ + 2) ≤
      ∑ β, S.w726233 d β} ≤ S.m.lift (S.X.v129527 S.P) := by
  refine S.m.a.G.v796781 fun d hd => (S.m.w389415 d).trans (S.m.mono (S.X.C.w872841
    (S.P.w041753.inter ?_) S.P.w190127 (HasSubset.Subset.eventuallyLE ?_)))
  · simp only [w478944.y, Set.setOf_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rintro ω ⟨⟨w573381, hx⟩, hy⟩
  simp only [w478944.y, w478944.w207015, w340883, abs_le, Set.mem_setOf_eq] at w573381 hy
  refine ⟨fun β => ⟨(w573381 β).1, (hx β).1⟩, Or.inr (show S.P.N ≤ _ from ?_)⟩
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    w779380.w726233 S.p (w957165 dep) S.w396367 d β ≤ (ω β).2 + (S.P.Δ + 2) by linarith [(w573381 β).1, (hy β).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hd' : _ ≤ ∑ β, w779380.w726233 S.p (w957165 dep) S.w396367 d β := hd
  linarith
theorem w590059 : S.m.lift (S.X.v129527 S.P) ≤
    S.m.a.G.v121055 {d | S.P.N - 2 * Fintype.card (w846893.v973332 dep) ≤ ∑ β, S.w726233 d β} := by
  refine (S.m.w905240 _ S.P.w190127).trans
    (S.m.a.G.w020777 fun d ⟨ω, ⟨⟨_, w574403⟩, w573381, _⟩, hy⟩ _ => ?_)
  simp only [w478944.y, w478944.w207015, w340883, abs_le, Set.mem_setOf_eq] at w573381 hy
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    (ω β).2 ≤ w779380.w726233 S.p (w957165 dep) S.w396367 d β + 2 by linarith [(w573381 β).2, (hy β).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rcases w574403 with ⟨β, hβ⟩ | h
  · exact absurd (w573381 β).2 (not_lt.2 hβ)
  · show _ ≤ ∑ β, w779380.w726233 S.p (w957165 dep) S.w396367 d β
    have h' : S.P.N ≤ ∑ β, (ω β).2 := h
    linarith

variable {S}
theorem w492574.mul {s s' : w846893.v973332 dep → ℕ} {f g} (h : S.w492574 s f) (h' : S.w492574 s' g) :
    S.w492574 (s + s') (f * g) := fun d => by
  rw [mul_assoc, h' d, ← mul_assoc, h, smul_add, add_comm (S.p ^ S.w396367 • s), add_assoc, mul_assoc]
theorem w492574.v382616 {s : w846893.v973332 dep → ℕ} {f} (h : S.w492574 s f)
    (t : w846893.v973332 dep → ℕ) :
    (S.v382616 t).v945542 f ≤ S.v382616 (t + s) :=
  w611122.w766450 S.m.a.G h fun _ hi => (S.w164745 s).2 hi
theorem w626333 {s : w846893.v174850 dep} {f}
    (h : f ∈ w846893.w406730 S.p (w646443 S.p) S.w396367 S.m.a.T s) : S.w492574 s f := by
  refine Submodule.span_induction (fun x ⟨I, hI, e⟩ d => e ▸ (S.m.a.w378219 I d).trans
    (congrArg (fun x => S.m.a.G.π x * S.m.a.T I) (funext fun β => congrArg (d β + ·) (hI β))))
    (fun d => by simp) (fun x y _ _ hx hy d => by rw [add_mul, mul_add, hx, hy])
    (fun c x _ hx d => by rw [smul_mul_assoc, hx, mul_smul_comm]) h
private theorem w188206 : S.w492574 0 1 := fun d => by simp
private theorem w492574.pow {s : w846893.v973332 dep → ℕ} {f} (h : S.w492574 s f) (n : ℕ) :
    S.w492574 (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact w188206
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem w492574.w652197 {s a : w846893.v973332 dep → ℕ} {f} (h : S.w492574 s f) (w713276 : s ≠ a)
    (t : w846893.v973332 dep → ℕ) :
    S.m.a.G.v780494 (S.v015092 (t + a)) * f * S.m.a.G.v780494 (S.v015092 t) = 0 :=
  w611122.w000487 S.m.a.G h fun _ hi hi' =>
    w713276 (add_left_cancel (funext fun β => (((S.w164745 s).2 hi) β).symm.trans (hi' β)))
variable (S)
theorem w066179 (a : w846893.v174850 dep) : S.w492574 a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, Finsupp.coe_zero]
    exact w188206
  | add f g hf hg =>
    rw [← one_mul (1 : w646443 S.p), ← MvPolynomial.monomial_mul_monomial, map_mul, Finsupp.coe_add]
    exact hf.mul hg
  | single β n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ← Finsupp.smul_single_one, Finsupp.coe_smul]
    exact (w626333 (S.h.lift.w870149 β)).pow n
theorem w523429 {Q : (w846893.v973332 dep → ℕ) → Prop} {f}
    (h : f ∈ w846893.w189907 S.p (w646443 S.p) (dep := w846893.w088082 dep) S.m.a.T Q)
    (H : Set (w846893.v973332 dep → ℕ)) :
    (S.m.a.G.v121055 H).v945542 f ≤ S.m.a.G.v121055 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  show f ∈ w611122.v687374 _ _
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact w611122.w766450 S.m.a.G (S.m.a.w378219 I) fun d hd => ⟨d, hd, _, hI, rfl⟩
private theorem lead (a : w846893.v174850 dep) {U : Submodule (w646443 S.p) S.m.N.tov747052.w775052}
    (hU : ∀ s : w846893.v174850 dep,
      (∀ ω, w846893.w935783 S.p ω s = w846893.w935783 S.p ω a) →
      w846893.v818239 S.p a < w846893.v818239 S.p s → ∀ f, S.w492574 s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _)
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  beta_reduce at h
  rw [← w611122.v185175] at h
  refine (iSup₂_le ?_ : _ ≤ U) h
  intro s hs f hf
  exact hU s (w611122.w580878 hs.1) hs.2 f (w626333 hf)
theorem w483318 (a : w846893.v174850 dep) (t : w846893.v973332 dep → ℕ) :
    (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.v121055 {d | ∃ s : w846893.v174850 dep,
      (∀ ω, w846893.w935783 S.p ω s = w846893.w935783 S.p ω a) ∧ d ∈ S.v015092 (t + s)} := by
  show S.h.ϱ _ ∈ w611122.v687374 (S.v382616 t) _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a 1))]
  refine add_mem (S.lead a fun s hs _ f hf => ?_) ?_
  · exact (hf.v382616 t).trans (S.m.a.G.w020777 fun d hd _ => ⟨s, hs, hd⟩)
  · exact ((S.w066179 a).v382616 t).trans (S.m.a.G.w020777 fun d hd _ => ⟨a, fun _ => rfl, hd⟩)
theorem w736188 (a : w846893.v174850 dep) (t : w846893.v973332 dep → ℕ) :
    S.m.a.G.v780494 (S.v015092 (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.v780494 (S.v015092 t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.v780494 (S.v015092 t) := by
  have h := S.lead a (U := w611122.w174628 (S.m.a.G.v780494 (S.v015092 (t + a))) (S.m.a.G.v780494 (S.v015092 t)))
    fun s _ hh f hf => w611122.w398187.2 (hf.w652197 (fun e =>
      hh.ne' (congrArg (w846893.v818239 S.p) (DFunLike.coe_injective e))) t)
  rw [w611122.w398187, mul_sub, sub_mul, sub_eq_zero] at h
  rw [h]
  exact w611122.w235241 S.m.a.G (S.w066179 a) fun _ hi => (S.w164745 a).2 hi
theorem w602493 {a a' : w846893.v174850 dep} (w713276 : a' ≠ a)
    (h : w846893.v818239 S.p a ≤ w846893.v818239 S.p a') (t : w846893.v973332 dep → ℕ) :
    S.m.a.G.v780494 (S.v015092 (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.v780494 (S.v015092 t) = 0 := by
  show S.h.ϱ _ ∈ w611122.w174628 _ _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a' 1))]
  exact add_mem (S.lead a' fun s _ hh f hf => hf.w652197 (fun e => (h.trans_lt hh).ne'
    (congrArg (w846893.v818239 S.p) (DFunLike.coe_injective e))) t)
    ((S.w066179 a').w652197 (fun e => w713276 (DFunLike.coe_injective e)) t)
private def top : w846893.v174850 dep :=
  Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.w856897
private theorem v933488 : S.v569334 = Sub.w884235 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [w342987.v569334, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [w342987.top, Finsupp.coe_equivFunOnFinite_symm]
theorem w187603 {a : w846893.v174850 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897) :
    Sub.w884235 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.v569334 := by
  have w694113 : MvPolynomial.monomial S.top (1 : w646443 S.p) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
    exact fun β => by simpa [w342987.top] using h β
  rw [S.v933488, w694113, map_mul, ← Sub.w702029, Sub.w135733]
  exact ((Sub.w702029 _).monotone_l ((Sub.w702029 _).l_u_le ⊥)).trans (Sub.w702029 _).l_bot.le
theorem w605820 : S.m.a.G.v897839 S.v569334 :=
  S.v933488 ▸ S.m.a.G.w605820 (S.w066179 S.top)
end w342987

end w357961.w560388.w779380
