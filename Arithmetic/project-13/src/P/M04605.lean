import P.M84160

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w560388 w357961.w560388.w779380 w439130.E.w497490
open w322504 v747052
open w357961.w080701 (w702044)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : w342987 dep)

private theorem w400734 {t : w846893.v973332 dep → ℕ} {C₀ : ℝ} (h : S.v893965 t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : w846893.v973332 dep → v608917 S.p) (T : Finset ι)
    (w399197 : ∀ d (c : ℝ), c ≤ ∑ β ∈ v834982 dep T, (S.P.A + S.P.Δ - 3 - w779380.w726233 S.p (w957165 dep) S.w396367 d β) →
      (S.m.a.G.v121055 {d}).v945542 (w165243 S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : w846893.v174850 dep}
    (ha : w846893.w935783 S.p (w846893.w502878 T) a ≤
      θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ) {J : S.m.N.tov747052.w775052}
    (w513829 : J ∈ w846893.w189907 S.p (w646443 S.p) (dep := w846893.w088082 dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.w396367 + β.1.2)) :
    (S.v382616 t).v945542 (w846893.val (dep := w846893.w088082 dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((v834982 dep T).card * S.P.A - θ)) := by
  rw [Sub.w135733, Sub.w135733]
  refine (Sub.w316784 _ ((Sub.w316784 J (S.w483318 a t)).trans (S.w523429 w513829 _))).trans ?_
  refine S.m.a.G.w712659 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine w399197 _ _ ?_
  have w038678 : ∀ β ∈ v834982 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.w726233 (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.w396367 + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (w602720.v544855 S) _)).2 (by exact_mod_cast hw β)
    linarith [w602720.w719327 S d w β, (w602720.w214143 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum w038678)
  rw [← hs, w602720.w150651] at ha
  simp only [← w602720.w542970, w602720.w945650] at ha
  have card : ((v834982 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (w846893.v973332 dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.w360961]) (by linarith [S.w360961])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem w498842 {t : w846893.v973332 dep → ℕ} {C₀ : ℝ} (h : S.v893965 t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : w846893.v973332 dep → v608917 S.p} {e : w846893.v129527 (w702044 S.p) dep}
    (T : Finset ι) (θ : ℝ) (w592256 : w666214 S.w396367 S.m.a.T S.h.ϱ e x)
    (w399197 : ∀ d (c : ℝ), c ≤ ∑ β ∈ v834982 dep T, (S.P.A + S.P.Δ - 3 - w779380.w726233 S.p (w957165 dep) S.w396367 d β) →
      (S.m.a.G.v121055 {d}).v945542 (w165243 S.m.a.T x) ≤ S.m.lift (Y c)) :
    (w846893.w582451 S.p dep (w646443 S.p) (w846893.w502878 T)
        (θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ)).map (LinearMap.mulLeft (w646443 S.p) e) ≤
      w602720.w995028 S t (S.m.lift (S.X.M S.P ⊓ Y ((v834982 dep T).card * S.P.A - θ) ⊔ S.X.v129527 S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (w602720.w342805 fun a ha => ?_)
  obtain ⟨J, w513829, err⟩ := w592256
  have main := (w400734 S h x T w399197 ha w513829).trans (w602720.w484123 _)
  have small := (w602720.w595755 err ((S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((v834982 dep T).card * S.P.A - θ) ⊔ S.X.v129527 S.P))
  rw [← Sub.w135733] at small
  have total := (Sub.w588601 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem w447059 {t : w846893.v973332 dep → ℕ} {C₀ : ℝ} (h : S.v893965 t C₀) {y : ι → v608917 S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : w837462 S y T Y) (θ : ℝ) :
    S.v804134 t (w846893.w181772 S.p dep (w702044 S.p) S.P.N (w846893.w084218 dep (w702044 S.p) y (w846893.w502878 T)
        (θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ))) ≤
      S.w626286 t (S.X.M S.P ⊓ Y ((v834982 dep T).card * S.P.A - θ) ⊔ S.X.v129527 S.P) := by
  obtain ⟨x, e, w905348, tr, mv⟩ := hY.move
  rw [← w905348.2 _ S.w314989]
  refine w599750.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.w060536 h φ le_sup_right (w498842 S h T θ tr mv hφ)

private theorem w580561 {y : ι → v608917 S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : w837462 S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    w846893.w181772 S.p dep (w702044 S.p) S.P.N (w846893.w084218 dep (w702044 S.p) y (w846893.w502878 T) θ) ≤
      w846893.w181772 S.p dep (w702044 S.p) S.P.N (w846893.w084218 dep (w702044 S.p) y (w846893.w502878 T) θ') := by
  obtain ⟨x, e, w905348, -⟩ := hY.move
  rw [← w905348.2 _ S.w314989, ← w905348.2 _ S.w314989]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem w265083 (y : ι → v608917 S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (w646443 S.p) (w846893.w181772 S.p dep (w702044 S.p) S.P.N
        (w846893.w084218 dep (w702044 S.p) y (w846893.w502878 T) θ)) : ℝ) =
      w602720.w361913 S (fun β => w344779 (v834982 dep T) β) θ := by
  rw [w846893.w143246, w602720.w361913]
  simp only [w602720.w542970]
  exact congrArg (fun s : Set (w846893.v174850 dep) => (s.ncard : ℝ))
    (Set.ext fun a => (w602720.w241452 S _ θ a).symm)

private theorem w509426 {y : ι → v608917 S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : w837462 S y T Y)
    (θ : ℝ) : w553964 (S.X.M S.P ⊓ Y ((v834982 dep T).card * S.P.A - θ) ⊔ S.X.v129527 S.P) - w553964 (S.X.v129527 S.P) ≤
      (w733344 (w957165 dep) S.κ).real (S.P.w040854 (w799124 (fun β => w344779 (v834982 dep T) β)
        (θ + Fintype.card (w846893.v973332 dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact w602720.w467218 S.X S.P (by linarith [S.w360961]) _ _ θ

theorem w493978 : w078176 := by
  intro w153129 w555794 w481141 ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := w602720.w430413 hT
  have wide : (Fintype.card (w846893.v973332 dep) : ℝ) * 1 ≤ Fintype.card (w846893.v973332 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ with w425588
  set Z := S.X.M S.P ⊓ Y ((v834982 dep T).card * S.P.A - θ) ⊔ S.X.v129527 S.P with w512847
  set b := fun c : ℝ => w846893.w181772 S.p dep (w702044 S.p) S.P.N
    (w846893.w084218 dep (w702044 S.p) y (w846893.w502878 T) c) with hb
  have below : S.v804134 t (b θ') ≤ S.w626286 t Z := w447059 S h hY θ
  have w650123 : S.v804134 t (b θ') ≤ S.v804134 t (b θ) :=
    w602720.w172157 S t (w580561 S hY (show θ' ≤ θ by linarith))
  have w881442 := w919496.w654087 (S.w626286 t Z) (S.v804134 t (b θ')) (S.v804134 t (b θ))
  rw [w919496.w640794 _ (S.v804134 t (b θ')), w919496.w217093 below, w919496.w217093 w650123] at w881442
  simp only [w230914, w602720.w357344, hb, w265083] at w881442
  have len := (abs_le.1 (w153129 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.w298902))).2
  have w185648 := w509426 S hY θ
  have flat := (abs_le.1 (w602720.w100459 S (fun β => w344779 (v834982 dep T) β)
    (θ + Fintype.card (w846893.v973332 dep) * S.P.Δ))).2
  have cut := (w602720.w433690 S _ (c := θ + Fintype.card (w846893.v973332 dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (w555794 dep S _ θ' hτ)
  have low := w602720.w641486 h hτ θ'
  have high := w481141 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : w002476 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P = w353513 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P +
      20 * (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.ε * S.X.w702372 S.P + w022712 (o097893 dep) * S.P.ε * S.X.w702372 S.P +
      w752234 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P + 2 * (2 * |C₀| * S.P.ε * S.X.w702372 S.P) := by
    simp only [w002476, w439130.E.w497490.o097893]; ring
  show _ ≤ w002476 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P
  rw [split]
  linarith

end w439130.w906888
