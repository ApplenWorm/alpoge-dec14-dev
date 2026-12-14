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

theorem w922516 {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (w646443 p) A] {T : w846893.v174850 (w846893.w088082 dep) →₀ A} {D : ℕ}
    (h : w846893.w710721 p (w646443 p) T) (w469651 : ∀ I (β : w846893.v973332 dep), p ^ (D + β.1.2 + 1) ≤ w846893.w731930 p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (v352836 p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := w846893.v118388 p dep (w646443 p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h w469651
  obtain ⟨μ, hμ⟩ := w611122.w373096 (K := w646443 p) ν fun β β' => w611122.w864581 h (hν.w870149 β) (hν.w870149 β')
  obtain ⟨b, hb⟩ := w611122.v059528 (π N) {a | w846893.w935783 p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem v974137.v036057 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : w322504.{0} (w646443 p)} {κ : ℝ}
    {X : w207321 p Ω j κ} {P : w478944} {D : ℕ} (m : v974137 X P D) (h : P.R + P.Δ + 3 ≤ p) (I : w846893.v174850 (w088082 j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ w846893.w731930 p I β) : m.a.T I = 0 := by
  refine w611122.w947037 m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + w846893.w731930 p I) = 0 := by
    by_contra w713276
    have top := m.top _ w713276 β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + w846893.w731930 p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [w726233, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.w378219, zero, zero_mul]

namespace w342987
variable (S : w342987 dep)
abbrev w726233 (d : w846893.v973332 dep → ℕ) (β : w846893.v973332 dep) : ℝ := w779380.w726233 S.p (w957165 dep) S.w396367 d β

private theorem w421817 : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.w421817]
private theorem w916685 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.w641148]) S.ok.ε_pos.le
private theorem v544855 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem w161285 : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.w339360, S.w916685]) S.ok.ε_pos.le
theorem w360961 : 8 ≤ S.P.Δ := by nlinarith [S.ok.w641148, S.w421817, S.w916685]
theorem w314989 : S.P.N ≤ S.p := by linarith [S.ok.w492416, S.cut, S.w916685, S.w161285]
theorem w926815 : 0 < S.w818240 := Finset.prod_pos fun _ _ => pow_pos S.v544855 _

theorem w265151 : S.X.v436134 S.P ≤ S.X.v129527 S.P := by
  refine S.X.C.w872841 (S.P.w352401.diff S.P.w041753) S.P.w190127
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.w492416, S.w161285]
theorem w298902 : S.X.v129527 S.P ≤ S.X.M S.P :=
  S.X.C.w872841 S.P.w190127 S.P.w352401 Set.inter_subset_left.eventuallyLE
private theorem w246950 : S.P.w178482 \ S.P.w179815 = S.P.w040854 (w790592 (w846893.v973332 dep) S.P.N) := by
  ext ω
  simp only [w478944.w179815, w478944.w178482, w478944.w040854, w478944.w207015, w790592, w799124, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have w494166 := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => w494166 (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => w494166 (.inr h)⟩
  · rintro ⟨w573381, hx, hN⟩
    refine ⟨fun β => ⟨(w573381 β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (w573381 β).2.not_ge h
    · exact hN.not_ge h
theorem w201863 : S.X.w702372 S.P = (w733344 (w957165 dep) S.κ).real (S.P.w040854 (w790592 (w846893.v973332 dep) S.P.N)) := by
  rw [← S.w246950, measureReal_sdiff (s₂ := S.P.w179815) Set.inter_subset_left S.P.w190127, w207321.w702372, w919496.rel,
    inf_eq_right.2 S.w298902, w207321.M, w207321.v129527, S.X.C.w950659 _ S.P.w352401,
    S.X.C.w950659 _ S.P.w190127, S.X.law]
theorem w391641 : |S.X.w702372 S.P - S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N)| ≤
    10 * Fintype.card (w846893.v973332 dep) * S.P.ε * (S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N)) := by
  rw [S.w201863]
  refine S.ok.w543108 _ (w736871 _ _ _) fun x hx β => ⟨(w810282 _ _ _ x hx β).1, ?_⟩
  linarith [(w810282 _ _ _ x hx β).2, S.w161285]
private theorem w968119 : S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤ 2 * S.X.w702372 S.P := by
  have h := (abs_le.1 S.w391641).1
  have w573381 := (mul_pos S.ok.r_pos (w899139 (B := w846893.v973332 dep) S.w161285)).le
  have hε : 10 * Fintype.card (w846893.v973332 dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.w421817, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε w573381]
theorem w309776 : 0 < S.X.w702372 S.P := by
  linarith [S.w968119, mul_pos S.ok.r_pos (w899139 (B := w846893.v973332 dep) S.w161285)]
theorem w797967 : S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep) ≤ 2 * S.X.w702372 S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (w410910 S.w161285)) S.ok.r_pos.le).trans S.w968119
  rcases Nat.eq_zero_or_pos (Fintype.card (w846893.v973332 dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.w916685.le ?_ _
    have hε : S.P.ε * Fintype.card (w846893.v973332 dep) ≤ 1 := by nlinarith [S.ok.w421817, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.w339360]
    nlinarith [S.w161285]

theorem w101330 {t d : w846893.v973332 dep → ℕ} : d ∈ S.v015092 t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.w726233 d β ∧ S.w726233 d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.w396367 := pow_pos S.v544855 _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.v544855 _
  have e : S.w726233 d β = d β / S.p ^ S.w396367 / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem w164745 {t d : w846893.v973332 dep → ℕ} (s : w846893.v973332 dep → ℕ) : d + S.p ^ S.w396367 • s ∈ S.v015092 (t + s) ↔ d ∈ S.v015092 t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem w013925 {t t' d : w846893.v973332 dep → ℕ} (h : d ∈ S.v015092 t) (h' : d ∈ S.v015092 t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem w347542 : S.m.a.G.v121055 {d | S.P.N + Fintype.card (w846893.v973332 dep) * (S.P.Δ + 2) ≤ ∑ β, S.w726233 d β} ≤
    S.m.lift (S.X.v129527 S.P) := by
  refine S.m.a.G.v796781 fun d hd => (S.m.w389415 d).trans (S.m.mono ?_)
  have w766448 : MeasurableSet {ω : v080436 (w846893.v973332 dep) | ∀ β, |S.P.y ω β - S.w726233 d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.w880542).sub_const _).abs) measurable_const
  refine S.X.C.w872841 (S.P.w041753.inter w766448) S.P.w190127 (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨w573381, hx⟩, hy⟩
  refine ⟨fun β => ⟨(w573381 β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.w726233 d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (w573381 β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.w726233 d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem w590059 : S.m.lift (S.X.v129527 S.P) ≤ S.m.a.G.v121055 {d | S.P.N - 2 * Fintype.card (w846893.v973332 dep) ≤ ∑ β, S.w726233 d β} := by
  refine (S.m.w905240 _ S.P.w190127).trans (S.m.a.G.w020777 ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, w573381, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (w573381 β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.w726233 d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (w573381 β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.w726233 d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem w492574.mul {s s' : w846893.v973332 dep → ℕ} {f g} (h : S.w492574 s f) (h' : S.w492574 s' g) : S.w492574 (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem w492574.v382616 {s : w846893.v973332 dep → ℕ} {f} (h : S.w492574 s f) (t : w846893.v973332 dep → ℕ) :
    (S.v382616 t).v945542 f ≤ S.v382616 (t + s) :=
  w611122.w766450 _ h fun _ hd => (S.w164745 s).2 hd
theorem w626333 {s : w846893.v174850 dep} {f} (h : f ∈ w846893.w406730 S.p (w646443 S.p) S.w396367 S.m.a.T s) : S.w492574 s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show w846893.w731930 S.p I = S.p ^ S.w396367 • (s : w846893.v973332 dep → ℕ) from funext hI]
    exact S.m.a.w378219 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem w188206 : S.w492574 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem w492574.pow {s : w846893.v973332 dep → ℕ} {f} (h : S.w492574 s f) (n : ℕ) : S.w492574 (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact w188206
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem w492574.w652197 {s a : w846893.v973332 dep → ℕ} {f} (h : S.w492574 s f) (w713276 : s ≠ a) (t : w846893.v973332 dep → ℕ) :
    S.m.a.G.v780494 (S.v015092 (t + a)) * f * S.m.a.G.v780494 (S.v015092 t) = 0 :=
  w611122.w000487 _ h fun _ hd hd' =>
    w713276 (add_left_cancel (S.w013925 ((S.w164745 s).2 hd) hd'))
variable (S)
theorem w066179 (a : w846893.v174850 dep) : S.w492574 a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ w188206
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((w626333 (S.h.lift.w870149 β)).pow n)
theorem w523429 {Q : (w846893.v973332 dep → ℕ) → Prop} {f} (h : f ∈ w846893.w189907 S.p (w646443 S.p) (dep := w846893.w088082 dep) S.m.a.T Q)
    (H : Set (w846893.v973332 dep → ℕ)) :
    (S.m.a.G.v121055 H).v945542 f ≤ S.m.a.G.v121055 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := w611122.v687374 _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact w611122.w766450 _ (S.m.a.w378219 I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : w846893.v174850 dep) {U : Submodule (w646443 S.p) S.m.N.tov747052.w775052}
    (hU : ∀ s : w846893.v174850 dep, (∀ ω, w846893.w935783 S.p ω s = w846893.w935783 S.p ω a) → w846893.v818239 S.p a < w846893.v818239 S.p s →
      ∀ f, S.w492574 s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← w611122.v185175] at h
  refine (iSup₂_le fun s hs f hf => hU s (w611122.w580878 hs.1) hs.2 f (w626333 hf) : _ ≤ U) h

theorem w483318 (a : w846893.v174850 dep) (t : w846893.v973332 dep → ℕ) : (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.v121055 {d | ∃ s : w846893.v174850 dep, (∀ ω, w846893.w935783 S.p ω s = w846893.w935783 S.p ω a) ∧ d ∈ S.v015092 (t + s)} := by
  have one : ∀ s : w846893.v174850 dep, (∀ ω, w846893.w935783 S.p ω s = w846893.w935783 S.p ω a) → ∀ f, S.w492574 s f → f ∈ w611122.v687374 (S.v382616 t)
      (S.m.a.G.v121055 {d | ∃ s : w846893.v174850 dep, (∀ ω, w846893.w935783 S.p ω s = w846893.w935783 S.p ω a) ∧ d ∈ S.v015092 (t + s)}) :=
    fun s hs f hf => (hf.v382616 t).trans (S.m.a.G.w020777 fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.w066179 a))).1 (S.lead a fun s hs _ => one s hs)
theorem w736188 (a : w846893.v174850 dep) (t : w846893.v973332 dep → ℕ) :
    S.m.a.G.v780494 (S.v015092 (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.v780494 (S.v015092 t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.v780494 (S.v015092 t) := by
  have h := S.lead a (U := w611122.w174628 (S.m.a.G.v780494 (S.v015092 (t + a))) (S.m.a.G.v780494 (S.v015092 t)))
    fun s _ hs f hf => hf.w652197 (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [w611122.w398187, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (w611122.w235241 _ (S.w066179 a) fun _ hd => (S.w164745 a).2 hd)
theorem w602493 {a a' : w846893.v174850 dep} (w713276 : a' ≠ a) (h : w846893.v818239 S.p a ≤ w846893.v818239 S.p a') (t : w846893.v973332 dep → ℕ) :
    S.m.a.G.v780494 (S.v015092 (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.v780494 (S.v015092 t) = 0 := by
  have one : ∀ s : w846893.v174850 dep, s ≠ a → ∀ f, S.w492574 s f →
      f ∈ w611122.w174628 (S.m.a.G.v780494 (S.v015092 (t + a))) (S.m.a.G.v780494 (S.v015092 t)) :=
    fun s hs f hf => hf.w652197 (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' w713276 _ (S.w066179 a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : w846893.v174850 dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.w856897
private theorem v933488 : S.v569334 = Sub.w884235 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem w187603 {a : w846893.v174850 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897) :
    Sub.w884235 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.v569334 := by
  have e : (MvPolynomial.monomial S.top 1 : w846893.v129527 (w646443 S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.v933488, e, map_mul, ← (Sub.w702029 _).le_iff_le, Sub.w135733,
    le_bot_iff.1 ((Sub.w702029 _).l_u_le ⊥), Sub.w257148]
theorem w605820 : S.m.a.G.v897839 S.v569334 := S.v933488 ▸ S.m.a.G.w605820 (S.w066179 S.top)
end w342987

end w357961.w560388.w779380
