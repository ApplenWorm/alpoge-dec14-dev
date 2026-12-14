import P.M59200
import P.M80041
import P.M89013
import P.M89735

section

open w403962.w732699
namespace w595962

open w439130.w611278 MvPolynomial w277889

def w845944 (g M : ℕ) : Set (w935068 g M → ℂ) :=
  {p | ∃ τ, w137641 τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • w667951 M τ}

noncomputable def w270997 {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K)
    (b : w935068 g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def w266929 : Prop :=
  ∀ g M : ℕ, w493923 g ≤ M → 4 ∣ M → ∀ p : w935068 g M → ℂ, p ∈ w845944 g M ↔
  (∃ χ, w134742 χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ,
    G.IsHomogeneous (w742928 (w800418 g M)) →
    (∀ q ∈ w845944 g M, eval q G = 0) → eval p G = 0

def w876732 : Prop :=
  ∀ g M : ℕ, w493923 g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (w935068 g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ w845944 g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ,
    d.degree ≤ w800418 g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (w270997 M (w244397 (2 / M ^ 2))) G) = 0)

def _root_.w277889.System.v774258 {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) →
    ξ ∈ K

end w595962

end

section

namespace w277889

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ →
    ι}

private def w256622 (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem w732686 {p : ι → ℂ} (hp : p ∈ X.v439092) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ w256622 X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', w005195, w474137, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', w005195), mul_ne_zero hc hc', w474137, by rw [w256622, h, smul_smul]⟩

private theorem w243947 (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) :
    AnalyticAt ℂ (w256622 X s) x :=
  analyticAt_fst.smul ((X.v950055 s _ hx).comp analyticAt_snd)

private theorem w104477 {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, w256622 X s z ∈ X.v439092 := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2,
      z.1, h1, rfl⟩

private theorem w711510 (hX : X.w332782 id) (hχ : X.v774258 χ) :
    ∀ p ∈ X.v439092, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.v439092) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := w732686 hp
  have hd := X.w633720 hξ
  refine ⟨w256622 X s, (c, ξ), w243947 s hd, rfl, w104477 hc hd, ?_⟩
  rintro ⟨a, w⟩ w573381
  have hg := (X.v950055 s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (w256622 X s) (c, ξ) = _ from hφ.fderiv] at w573381
    simpa using w573381
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem w719198 [Finite γ] [Nonempty γ] (hχ : X.v774258 χ) :
    ∀ p ∈ closure X.v439092, (∀ c, p (χ c) ≠ 0) → p ∈ X.v439092 := by
  intro p hp h0
  obtain ⟨δ, hδ, w697374⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp
      fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm w895501 using fun s =>
    (hK s).exists_forall_le' ((X.v950055 s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, w256622 X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (w243947 s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 w697374,
    lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨w094685, w423175⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := w732686 hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 w094685 c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (w895501 s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt w423175))

private theorem w263476 (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.v439092, (∀ᶠ q in 𝓝[X.v439092] p, eval q G = 0) → ∀ q ∈ X.v439092, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := w732686 hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.w633720 hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (w256622 X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (w243947 s hx.2)
  rw [h, smul_smul]
  change eval (w256622 X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(w243947 s hd).continuousAt, w104477 hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.w933115 {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B)
    (hX : X.w332782 id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.v774258 χ) {p : ι →
      ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (w742928 B) →
      (∀ q ∈ X.v439092, eval q G = 0) → eval p G = 0) : p ∈ X.v439092 := by
  have ne (c : γ) : ∃ q ∈ X.v439092, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : w742928 B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ w742928 B) (isHomogeneous_X_pow _ _) fun q hq => by
      simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := w602247 (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := w742928 B) (T := X.v439092) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (w711510 hX hχ) ne (w719198 hχ) w263476
      (w307082 σ ι S B X)
  exact w719198 hχ p
    (w014385 hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end w277889

end

section

open w403962.w732699
namespace w595962

open w439130.w611278 MvPolynomial w277889

variable {g M : ℕ}

private theorem w822243 {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D →
    Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) :
      HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v w573381 => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v w573381) f]
  refine hasSum_sum_of_ne_finset_zero fun v w573381 => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem w931917 (hM : M ≠ 0) (N : ℤ) :
    w244397 (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = w244397 (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [w244397, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _),
    ← w487193 (N / (M : ℤ) ^ 2), w244397, w244397,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem w928318 (v : Fin g → ℤ) (i : Fin g) :
    |v i| ≤ (v495401 v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (v495401 v).degree := Finsupp.le_degree s(i, i) (v495401 v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem w398678 (hM : M ≠ 0) (b : w935068 g M) :
    w935909 {ξ | w021954 (v348260 M ξ)}
    (w270997 M (w244397 (2 / M ^ 2)) b) fun ξ => w667951 M (v348260 M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ :=
    fun x => w244397 (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * w759223 (v495401 x) ξ else 0
  have w573381 : ∀ l i, (M : ℂ) * w356441 (w680086 b) l i = v l i := fun l i => by
    simp only [w356441, w680086, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have w220495 : ∀ l, w855666 b * term (v348260 M ξ) (w680086 b) l = F (v l) :=
    fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [w931917 hM, term, w294183 (w573381 l), w928827, mul_left_comm, mul_comm,
      w855666,
      ← w928827]
    congr 2
    simp only [dotProduct, w903786, w680086, v, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (w667951 M (v348260 M ξ) b) := by
    have h := (w547766 hξ.2 (w680086 b) none).of_norm.hasSum.mul_left
      (w855666 b)
    rw [w360781 hξ.1, ← w766430 hξ.1]
    simpa only [Option.elim_none, one_mul, w754681, Function.comp_def, ← w220495] using h
  have h2 : HasSum F (w667951 M (v348260 M ξ) b) :=
    (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have w354342 : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ},
    (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      v495401 x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := w822243 h2 v495401 (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => w354342 (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
        Finset.mem_Icc.2 (abs_le.1 (w928318 x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, w270997, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, w354342 he]

end w595962

end

section

open w403962.w732699
namespace w595962

open w439130.w611278 MvPolynomial w277889

variable {g M : ℕ}

private theorem w401746 (hM : M ≠ 0) (p : v697191 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → v892385 (Fin g) M → v892385 (Fin g) M × Polynomial.nthRootsFinset
    (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.w033751 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| v697191.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b =>
      congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (v892385 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem w089666 (hM : M ≠ 0) (s : v697191 g M) (b : v892385 (Fin g) M) :
    ‖s.phase b * w855666 (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.w033751 b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (w864774 _) (by positivity), one_mul]

private theorem w921157 (hM : M ≠ 0) (s : v697191 g M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : w021954 Ω)
    (b : v892385 (Fin g) M) : ‖s.null Ω b‖ = ‖w498431 Ω (w680086 (s.map b))‖ := by
  rw [v697191.null, w360781 h.1, ← mul_assoc, norm_mul, w089666 hM,
    one_mul]

private theorem w481928 (hM : M ≠ 0) (hL : w493923 g ≤ M) (s : v697191 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : v354052 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.w801792 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (w921157 hM _ h.w499241 a).symm).trans (norm_le_pi_norm _ a)

private theorem v016495 {s t : v697191 g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hs : s.w891620 Ω W)
    (ht : t.w891620 Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem w831122 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (w935068 g M) S (w800418 g M)) (o : S),
      X.domain = {ξ | w021954 (v348260 M ξ)} ∧
      X.domain.Nonempty ∧ X.v439092 = w845944 g M ∧ X.w332782 id ∧ (∀ χ, w134742 χ →
        X.v774258 χ) ∧
      (∀ ξ, X.value o ξ = w667951 M (v348260 M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : w935068 g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := w401746 (g := g) hM v697191.v223920
  let := Fintype.ofFinite {s : v697191 g M // s.v223920}
  have w669257 : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (w935068 g M) {s : v697191 g M // s.v223920}
    (w800418 g M) :=
    { domain := {ξ | w021954 (v348260 M ξ)}
      reduced := {ξ | v354052 (v348260 M ξ)}
      value := fun s ξ => s.1.null (v348260 M ξ)
      pos := by unfold w800418; positivity
      w455934 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      w323271 := by
        rw [← Nat.card_eq_fintype_card, w800418]
        omega
      isOpen := w187598
      isPreconnected := w487032
      w633720 := fun ξ hξ => v354052.w499241 hξ
      w270036 := fun ξ hξ t ht => w048728 hξ ht
      w148789 := fun s b => by
        refine ((((w048753 g M (s.1.map b) none).v319878 (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, w864774 (s.1.map b)⟩)).v319878 (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.w033751 b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by
              nlinarith))
        rw [v697191.null, w360781 hξ.1, w766430 hξ.1,
          Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.1
        exact ⟨w005195, k₁, v016495 h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := w453894 h₁
        obtain ⟨t, k₃, k₄⟩ := w423476 hM h₂ h₁ k₂
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.symm
        exact ⟨⟨t, k₃⟩, w005195, k₁, v016495 h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((w561484 g).w258963 _ hξ).shift (by
          simpa using w669257) (B := w800418 g M)
          (by rw [w800418]; omega) ht
        have k := w034953.v458770 (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [w921157 hM _ k, ← w279448 k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ w800418 g M :=
          Nat.cast_le.2 (by rw [w800418]; omega)
        push_cast at e
        refine (w351552 w669257 im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (w481928 hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := v697191.w280352 (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : w021954 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) :=
      ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := w615091 hM h.1
    exact ⟨ξ, show w021954 (v348260 M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := w615091 hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine w526190 hM (v354052.w752385 hξ hL (w587005 v)
      (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * w855666 (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, w089666 hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * w855666 (s.1.map a))⁻¹
    simp only [X, id, v697191.null, w360781 (w587005 _),
      ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [w945310] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, w118076 hM (w256963 g (C / (δ * (1 / 2)) / ρ)),
      fun ξ hξ => hξ.1.w499241,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (w481928 hM hL s.1 hξ.1)),
        fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.w537560 χ hχ (v422919 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (w481928 hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((w921157 hM _ (v354052.w499241 hξ) _).trans_le (v354052.w085758 hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by
      positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * w090844 (v348260 M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e =>
      ?_) _).symm⟩
    simpa [e] using w089666 hM s.1 j

end w595962

end

section

open w403962.w732699
namespace w595962

open w439130.w611278 MvPolynomial w277889

private theorem w087962 {g M : ℕ} (h : w493923 g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold w493923; positivity) h).ne'

theorem w744081 : w266929 := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ :=
      w501563 w814561 w359012 (w087962 hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [w360781 hτ.1]
    exact mul_ne_zero (w232323 _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, w729444, proper, -⟩ := w831122 hL h₄
    rw [← cone] at h ⊢
    exact X.w933115 w729444 (proper χ hχ) h₀ h

theorem w768852 : w876732 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := w831122 hL h₄
  rw [← cone]
  refine X.w738919 ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact w398678 (w087962 hL) b

end w595962

end
