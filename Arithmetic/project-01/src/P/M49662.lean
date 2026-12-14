import P.M13043
import P.M84734

set_option autoImplicit false

noncomputable section
namespace w810138.w527224.w497977
open w810138.w250134 MvPolynomial Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 w468274 w177209)

section w964983
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def w964983 (S : Set X) : Subring (S → ℂ) where
  carrier := {F | ∃ F' : X → ℂ, (∀ p ∈ S, AnalyticAt ℂ F' p) ∧ ∀ p : S, F p = F' p}
  mul_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F * G, fun p hp => (h p hp).mul (h' p hp), fun p => by simp [e, e']⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F + G, fun p hp => (h p hp).add (h' p hp), fun p => by simp [e, e']⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  neg_mem' := fun ⟨F, h, e⟩ => ⟨-F, fun p hp => (h p hp).neg, fun p => by simp [e]⟩

def w333193 {S : Set X} (F : X → ℂ) (h : ∀ p ∈ S, AnalyticAt ℂ F p) : w964983 S := ⟨fun p => F p, F, h, fun _ => rfl⟩

def w588466 {S : Set X} (p : S) : w964983 S →+* ℂ := (Pi.evalRingHom (fun _ : S => ℂ) p).comp (w964983 S).subtype

def w220534 (S : Set X) : ℂ →+* w964983 S :=
  (Pi.constRingHom S ℂ).codRestrict (w964983 S) fun z => ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

theorem w134004 {S : Set X} {a b : w964983 S} (h : ∀ p, w588466 p a = w588466 p b) : a = b := Subtype.ext (funext h)

end w964983

theorem w606926 (hC : w468798.w980996) (w513829 : w468798.w710860) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)} (hc : w925139 h S Γ) (hs : ∀ p ∈ S, p.2.1 ∈ w468798.w624951 g)
    (hS : IsConnected S) : IsDomain (w964983 S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (w964983 S) := (w588466 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (w964983 S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, w772004⟩ := a.2
    obtain ⟨G, hG, w659517⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => w134004 fun q => (w659517 q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (w134004 fun p => (w772004 p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, w747348, w583709⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := w583709 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((w747348 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => w468274 γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := w177209 γ) (f := fun w => (s w).1)
        (((w513829 g).2.2 γ).1 _ (hs _ ((w747348 s hs').2 _ (mem_ball_self hr)))).continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, w468274 γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC g d _ h S Γ hc hS.isPreconnected G (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.w050415 γ hγ _ ((w747348 s hs').2 w h1)
    have := congrArg (w588466 ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (w659517 ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((w772004 ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem w797208 {g : ℕ} (b : Bool) (v : w541248 (g + g)) : AnalyticAt ℂ (w701003 b) v := by
  refine AnalyticAt.pi fun q => ?_
  simp only [w701003, w468798.w074208, sym, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w468798.w612121 (g + g) => ℂ) _).analyticAt v

theorem w308537 (hA : w193751) {g M m : ℕ} (l : ℕ) (c₀ : w529675 g M) (b : Bool) (a : v574918 g) (q : v996760 (g + g) (Fin m))
    (h : sym (w701003 b q.1) ∈ w499241 g) (h0 : w814753 M (sym (w701003 b q.1)) c₀ ≠ 0) :
    AnalyticAt ℂ (fun q : v996760 (g + g) (Fin m) => v482476 l c₀ (sym (w701003 b q.1)) a) q := by
  have h1 : ∀ y, AnalyticAt ℂ (fun q : v996760 (g + g) (Fin m) => w456816 (sym (w701003 b q.1)) y) q := fun y =>
    AnalyticAt.comp (g := fun v : w541248 g => w456816 (sym v) y) (f := fun q : v996760 (g + g) (Fin m) => w701003 b q.1) (hA g y _ h)
      (AnalyticAt.comp (g := w701003 b) (w797208 b _) analyticAt_fst)
  exact (h1 _).div (h1 _) h0

theorem w744098 {n : ℕ} {w : Option (Fin n) → ℂ} {f : Fin (n + 1) → ℂ} :
    w = w364621 f ↔ ∀ i, f i = w (finSuccEquiv n i) :=
  ⟨fun h i => by simp [h, w364621], fun h => funext fun o => by simp [w364621, h]⟩

theorem w896293 {h : ℕ} (hh : 0 < h) (k : ℤ) : IsAlgebraic ℚ (w977481 h k) := by
  refine IsAlgebraic.of_pow (n := 8 * h ^ 2) (by positivity) ?_
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : w977481 h k ^ (8 * h ^ 2) = 1 := by
    rw [w977481, ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  rw [this]; exact isAlgebraic_one

theorem w324735 {g : ℕ} {h : ℤ} {ζ : ℤ → ℂ} {u : v574918 g → ℂ} (S : w911996 h ζ u) (κ : ℂ) (a : v574918 g) :
    ∃ s : (w613553 g → Fin 2) → Fin 2, (u a / κ) ^ 4 = ∑ m, ζ (4 * h ^ 2 * (s m : ℕ) + 2 * h * v657442 (-a) (v229546 m)) / 2 ^ g *
      (u (h • v229546 m) / κ) ^ 3 * (u (-a + -a + h • v229546 m) / κ) := by
  obtain ⟨s, hs⟩ := S.w404077
  refine ⟨fun m => ⟨(s m % 2).toNat, by omega⟩, ?_⟩
  have e := hs a a a (-a) (-a) (by module)
  simp only [add_neg_cancel, zero_add, S.even] at e
  have e1 : (u a / κ) ^ 4 = 2 ^ g * (u a * u a * u a * u a) / (2 ^ g * κ ^ 4) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]; ring
  rw [e1, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e2 : (((s m % 2).toNat : ℕ) : ℤ) = s m - 2 * (s m / 2) := by omega
  rw [w557246.w889756 S (b := 4 * h ^ 2 * ((s m % 2).toNat : ℕ) + 2 * h * v657442 (-a) (v229546 m)) (s m / 2) (by rw [e2]; ring)]
  ring

theorem w877735 (hC : w468798.w980996) (w513829 : w468798.w710860) (hA : w193751) (hS : w777587) (hE : w745613) : w865545 := by
  intro g M m n w980278 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l hT hξ w511153 hl p₀ hp₀ hind
  classical
  haveI := w606926 hC w513829 w511153.w511153 w511153.hs w511153.conn
  have w308160 : 0 < 2 * l := by have := hl.pos; omega
  obtain ⟨⟨M', hM'⟩, ⟨_, ⟨hM, -⟩, -⟩, -⟩ := w980278
  let W : Fin (n + 1) → w964983 𝒮 := fun i => w333193 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let w500984 : MvPolynomial (Fin (n + 1)) ℚ →+* w964983 𝒮 := eval₂Hom ((w220534 𝒮).comp (algebraMap ℚ ℂ)) W
  have w462557 : ∀ p : 𝒮, (w588466 p).comp w500984 = w482091 fun i => p.1.1 (finSuccEquiv n i) := fun p => v849161 fun i => by
    rw [w146092, RingHom.comp_apply, eval₂Hom_X']; rfl
  have w990987 : ∀ i, w500984.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((w220534 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact w500984.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → w500984.IsIntegralElem (w220534 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (w500984.comp C) ((w220534 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let w532075 : Fin m → w964983 𝒮 := fun i => w333193 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, w500984.IsIntegralElem (w532075 i) := fun i => by
    obtain ⟨q, hq, e⟩ := w021587.1 (hξ i)
    refine ⟨q, hq, w134004 fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := w511153.w715738 p p.2
    rw [Polynomial.hom_eval₂, w462557, map_zero, ← funext (w744098.1 e1), show w588466 p (w532075 i) = val φ (ξ i) from e2 i]
    exact w766869 φ (hξ i) e
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (w701003 b p.2.1) ∈ w499241 g ∧ w814753 M (sym (w701003 b p.2.1)) c₀ ≠ 0 ∧
      ∀ c, p.2.2 (cond b (I.u' c) (I.u c)) = v455516 M c₀ (sym (w701003 b p.2.1)) c := by
    intro b p hp
    obtain ⟨a1, a2, a3, w560602, -, w142267⟩ := (w511153.w715738 p hp).1
    cases b
    exacts [⟨a1, a3, fun c => (w142267 c).1⟩, ⟨a2, w560602, fun c => (w142267 c).2⟩]
  let U : Bool → v574918 g → w964983 𝒮 := fun b a => w333193 (fun p => v482476 l c₀ (sym (w701003 b p.2.1)) a) fun p hp =>
    AnalyticAt.comp (g := fun q : v996760 (g + g) (Fin m) => v482476 l c₀ (sym (w701003 b q.1)) a)
      (w308537 hA l c₀ b a _ (hτ b p hp).1 (hτ b p hp).2.1) analyticAt_snd
  have w094317 : ∀ b a (p : 𝒮), w588466 p (U b a) = w259060 (2 * l) (sym (w701003 b p.1.2.1)) a / w814753 M (sym (w701003 b p.1.2.1)) c₀ :=
    fun _ _ _ => rfl
  have iU : ∀ b a, w500984.IsIntegralElem (U b a) := by
    intro b
    have sys := fun p : 𝒮 => (hS g (2 * l) w308160 _ (hτ b p p.2).1).1
    have w399631 : ∀ μ : w613553 g → Fin 2, w500984.IsIntegralElem (U b (((2 * l : ℕ) : ℤ) • v229546 μ)) := fun μ => by
      let c : w529675 g M := fun i => ⟨8 * M' * μ i, by
        have := Nat.mul_le_mul_left (8 * M') (Nat.lt_succ_iff.1 (μ i).2); omega⟩
      have : U b (((2 * l : ℕ) : ℤ) • v229546 μ) = w532075 (cond b (I.u' c) (I.u c)) := w134004 fun p => by
        refine Eq.trans ?_ ((hτ b p p.2).2.2 c).symm
        rw [w094317, v455516, w259060]
        have h1 : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h3 : (M : ℚ) = 16 * M' := by exact_mod_cast hM'
        refine congrArg (fun y => w456816 _ y / _) (funext fun i => ?_)
        show _ = ((8 * M' * μ i : ℕ) : ℚ) / M
        simp only [Pi.smul_apply, smul_eq_mul, v229546, h3]
        push_cast; field_simp; ring
      rw [this]; exact iX _
    refine w768967 (κ := w613553 g → Fin 2) w500984 (U b)
      (w557246.w398329 _ (N := 8 * ((2 * l : ℕ) : ℤ) ^ 2) (by positivity) fun a ν => w134004 fun p => ?_) fun a => ?_
    · have e : (8 * ((2 * l : ℕ) : ℤ) ^ 2) • ν = (4 * ((2 * l : ℕ) : ℤ)) • (2 * ((2 * l : ℕ) : ℤ)) • ν := by module
      rw [w094317, w094317, e, w557246.w911126 (sys p), w557246.w404260, w557246.w889756 (sys p) (b := 0) (v657442 ν a) (by ring), (sys p).z0, one_mul]
    · let c : ((w613553 g → Fin 2) → Fin 2) → (w613553 g → Fin 2) → w964983 𝒮 := fun s μ =>
        w220534 𝒮 (w977481 (2 * l) (4 * ((2 * l : ℕ) : ℤ) ^ 2 * (s μ : ℕ) + 2 * ((2 * l : ℕ) : ℤ) * v657442 (-a) (v229546 μ)) / 2 ^ g) *
          U b (((2 * l : ℕ) : ℤ) • v229546 μ) ^ 3
      have h0 : ∏ s, (U b a ^ 4 - ∑ μ, c s μ * U b (-a + -a + ((2 * l : ℕ) : ℤ) • v229546 μ)) = 0 := w134004 fun p => by
        obtain ⟨s, hs⟩ := w324735 (sys p) (w814753 M (sym (w701003 b p.1.2.1)) c₀) a
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp only [map_sub, map_pow, map_sum, map_mul, c, w094317]
        exact sub_eq_zero.2 hs
      obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨c s, _, fun μ => (iC _ ?_).mul _ ?_, sub_eq_zero.1 hs⟩
      · rw [div_eq_mul_inv]
        exact (w896293 w308160 _).mul ((isAlgebraic_nat 2).pow g).inv
      · rw [pow_three]; exact (w399631 μ).mul _ ((w399631 μ).mul _ (w399631 μ))
  obtain ⟨w552858, φ₀, e1, e2⟩ := w511153.w715738 p₀ hp₀
  have w105903 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := w599980 hT φ₀ (by rw [funext (w744098.1 e1)]; exact w105903)
  have w415066 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (w113124 T i)).trans (w744098.1 e1 i)
  have w329916 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := w770869 hE hT.1 w500984 (w588466 ⟨p₀, hp₀⟩) j (by
    rw [w462557]; exact v849161 fun i => by rw [w146092, RingHom.comp_apply, w146092, w415066])
  choose Z w617143 w020316 using fun k => h1 _ (iC _ (w896293 w308160 k))
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : v893965 g L := ⟨Z, V false, V true, j, v379739 p₀.2, v405800 p₀.2⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w484119 G c₀ l T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (w588466 ⟨p, hp⟩)
    exact ⟨ψ, ⟨w744098.2 fun i => hψ _ (w990987 i) _ (w415066 i), fun i => (hψ _ (iX i) _ (w329916 i)).symm,
      fun k => hψ _ (iC _ (w896293 w308160 k)) _ (w020316 k),
      fun a => ⟨hψ _ (iU false a) _ (v2 false a), hψ _ (iU true a) _ (v2 true a)⟩⟩,
      fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, w020316, fun a => ⟨v2 false a, v2 true a⟩⟩,
    ⟨w744098.2 w415066, fun i => (w329916 i).symm, w020316, fun a => ⟨v2 false a, v2 true a⟩⟩, h3, fun p hp e => ?_⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext w329916]; exact w552858
  · obtain ⟨ψ, ⟨u1, w780697, w991243, u4⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := w599980 hT ψ (by rw [funext (w744098.1 u1), e]; exact w105903)
    obtain ⟨s, hs⟩ := w240783 hT j j' fun i => by rw [hj' _ (w113124 T i), w744098.1 u1 i, e, w415066]
    have k : ∀ a ∈ w377109 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (w498144 h)).trans (ha a h)),
      w744098.2 fun i => (k _ (w113124 T i)).trans (w744098.1 u1 i), fun i => (w780697 i).trans (k _ (hξ i)).symm,
      fun i => (k _ (w617143 i)).trans (w991243 i),
      fun a => ⟨(k _ (v1 false a)).trans (u4 a).1, (k _ (v1 true a)).trans (u4 a).2⟩⟩

end w810138.w527224.w497977
