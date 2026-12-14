import P.M23651
import P.M56581
import P.M50368

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open w933418 (v083616 v088177)
open w397618 (w340002 w534253 w057085)
open w399838.C.w816299 (w053306)
section
variable {B B' : Type} [CommRing B] [CommRing B'] {N n R j : ℕ} {P : w544874 B N n}
theorem w423829 {S : ℕ → B → Prop} (k : w053306 R S) (w966260 : N ≤ R) (n1 : n ≤ R) (ok : P.v364617) (w726233 : ∀ i l a, j ≤ l → S l a → S (l + 3) (P.d i a))
    (w636601 : ∀ u a, u.length ≤ 3 → ∀ q, S j (P.w324956 u a q))
    (bs : ∀ b p q, (P.l b ᵥ* P.c p) q = ∑ i, (P.l i q * P.w324956 [i] b p - P.l i p * P.w324956 [i] b q))
    (h : ∀ i, ∃ w b, w.length ≤ 2 ∧ P.w324956 w b = Pi.single i 1) : (∀ i p q, S j (P.Γ i p q)) ∧ ∀ p i q, S (j + 12) (P.c p i q) := by
  replace w966260 := (Fintype.card_fin N).trans_le w966260
  have e : ∀ i u a, P.w324956 (i :: u) a = P.d i ∘ P.w324956 u a + P.w324956 u a ᵥ* P.Γ i := fun _ _ _ => rfl
  have g : ∀ i p q, S j (P.Γ i p q) := fun i p q => by
    obtain ⟨w, b, l, s⟩ := h p
    simpa [e, s, Pi.single_apply, apply_ite (P.d i)] using w636601 (i :: w) b (Nat.succ_le_succ l) q
  have x : ∀ a u p q, S (j + 4 * u.length + 4) ((P.w324956 u a ᵥ* P.c p) q) := fun a u => by
    induction u with
    | nil => exact fun p q => (congrArg (S _) (bs a p q)).mpr (k.w473002 ((Fintype.card_fin n).trans_le n1) fun i =>
        k.v121055 (k.mul (w636601 [] i (by simp) q) (w636601 _ _ (by simp) p)) (k.mul (w636601 [] i (by simp) p) (w636601 _ _ (by simp) q)))
    | cons i u ih =>
      intro p q
      have : (P.w324956 (i :: u) a ᵥ* P.c p) q = P.d i ((P.w324956 u a ᵥ* P.c p) q) + (∑ l, (P.w324956 u a ᵥ* P.c p) l * P.Γ i l q +
          ∑ l, P.Γ i l p * (P.w324956 u a ᵥ* P.c l) q) := by
        rw [e, add_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.w107538 i p), vecMul_add, vecMul_add, ← vecMul_vecMul, v654344, vecMul_sum]
        simp only [vecMul_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul]
        simp only [vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, map_apply, Function.comp_apply,
          mul_comm (P.c p _ q)]
        ring
      rw [this]
      exact k.add (w726233 i _ _ (by omega) (ih p q)) (k.add (k.v580090 w966260 (ih p) fun l => k.le (g i l q)) (k.v580090 w966260 (fun l => k.le (g i l p)) fun l => ih l q))
  refine ⟨g, fun p i q => ?_⟩
  obtain ⟨w, b, l, s⟩ := h i
  simpa [s] using k.le (x b w p q) (j := j + 12)
theorem w803181 (ok : P.v364617) (𝒬) {φ : B' →+* B} (inj : Function.Injective φ) (a : ∀ b, P.t b ∈ φ.range ∧ ∀ i, P.l b i ∈ φ.range ∧
    ∀ j, P.Γ b i j ∈ φ.range) (a' : ∀ i, P.h i ∈ φ.range ∧ ∀ j k, P.c i j k ∈ φ.range) (q : ∀ Q ∈ 𝒬, ∀ e, (P.τ Q).coeff e ∈ φ.range)
    (st : ∀ i a, P.d i (φ a) ∈ φ.range) (g : ∀ i, ∃ w b, P.w324956 w b = Pi.single i 1) : ∃ P' : w544874 B' N n, P'.v364617 ∧ P'.w938593 φ 𝒬 P := by
  choose t ht using fun i => (a i).1
  choose c hc using fun i j k => (a' i).2 j k
  choose h hh using fun i => (a' i).1
  choose Γ hΓ using fun i j k => ((a i).2 j).2 k
  choose l hl using fun i j => ((a i).2 j).1
  choose! τ hτ using fun Q (u : Q ∈ 𝒬) => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := φ) (x := P.τ Q)).2 fun b p =>
    let ⟨e, _, v⟩ := MvPolynomial.mem_coeffs_iff.1 p; v ▸ q Q u e
  choose d hd using st
  let P' : w544874 B' N n := ⟨t, fun i => .mk' (AddMonoidHom.mk' (d i) fun a b => inj (by simp only [hd, map_add])).toIntLinearMap
    fun a b => inj (by simp [hd]), fun i => of (c i), h, fun i => of (Γ i), of l, τ⟩
  have up : P'.w938593 φ 𝒬 P := ⟨(funext hh).symm, (Matrix.ext hl).symm, fun i => (Matrix.ext (hc i)).symm,
    fun Q a => (hτ Q a).symm, fun i => ⟨(ht i).symm, (Matrix.ext (hΓ i)).symm, fun a => (hd i a).symm⟩⟩
  refine ⟨P', w373497 up inj ok fun i => ?_, up⟩
  obtain ⟨w, b, s⟩ := g i
  exact Submodule.subset_span ⟨w, b, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ])
    (congrFun ((w028621 up w b).trans s) k).symm)⟩
end
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {T : w534253} {o : w057085 T D} {m : T.w558391} {ψ : T.F →+* μ.M} {x : T.X}
theorem w541131 (el : w234091.w538196) (w408590 : w299484) (fs : w061410) (va : w026662) (pt : w188430) (fr : w640954) (hk : w804156) (w265582 : w758121 μ o m ψ) {s : v088177} {l : ℕ}
    {H : w692049.w555103 s.N l} {ν 𝒬 E₀} (sh : w681938 s H ν 𝒬) (w296653 : w439279 D s E₀) {a : v204123 m s.m} {P : w544874 a.A s.N s.m} {c : v405338 μ s.m} {𝓔}
    (dt : w704127 o ψ a P c 𝓔) (w801325 : w257410 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀) (w766109 : T.ev x a.u ≠ 0)
    (W : ∀ a : v204123 m s.m, w544874 a.A s.N s.m → Prop) (hW : W a P) :
    ∃ b : v930451 o m H 𝒬 E₀, w704127 o ψ b.tov204123 b.P c 𝓔 ∧ (b.E = fun y => 𝓔.map (μ.val y)) ∧ W b.tov204123 b.P := by
  classical
  obtain ⟨w785716, ex, al⟩ := (pt T m s.m).1 a
  have ok := dt.ok
  have w510753 := dt.w510753
  have f := fun x ε (h : a.w588642 x ε) => fr D s l H ν 𝒬 E₀ sh w296653 K μ c a.A P _ 𝓔 _ ε ok dt.re (w510753 x (w747505 a h.1)) (w390841 w265582 h)
  have iso : ∀ x ε, a.w588642 x ε → ∃ g, v463352 P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 w801325).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.w994966, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q w801325).1, fun γ p => ?_, fun w412269 z hd => ?_⟩, fun x w u w661122 w579066 => ?_⟩,
    dt, rfl, hW⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => w766109 (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ w884072 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← w388901, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := w532320 w408590 va pt hk w265582 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (w310433 a γ p ▸ (T.w231077 γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => w995280 q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.w994966 b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (w408590 _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : w427199 s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, w544874.v748064]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((w265582.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (w445168.v122109 (w781586 o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (w781586 o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (w356084 a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := w532320 w408590 va pt hk w265582 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := v453422 rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have w857491 : ∀ Q : Polynomial ℚ, V * v083616 (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show v083616 _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine w431114 (sh.w739279.1 ▸ sh.w739279.2.1.w825663) gi (fun f => w412269 _ _ (v584202 (h.2 f))) (fun i j => w412269 _ _ (v i j)) Q
      (gi.1.mul_left_cancel (v745273 (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← w857491, ← a3]
    exact congrArg (fun M : w427199 D.n ℂ => g * (V * M)) (w600122 (Rat.castHom ℂ) z).symm
  · have w731930 : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := w870217 K w661122 (Metric.mem_ball_self one_pos)
      w579066 ▸ ((w240050.Ab.w538269 K.tow122178 (w661122.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (w781586 o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((w615513 K o a.hu.1 _
      (w781586 o x)).tendsto.comp w731930).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (w661122.2.1 z p1)).1
    have r := e ▸ w510753 _ (w747505 a p2)
    have v := e ▸ w390841 w265582 h
    have w774227 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (w390841 w265582 (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (w661122.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((w969316 w661122 p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (w969316 w661122 p1 r (w774227 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (w445168.mul r.1 (fun _ _ => v _) (fun i k => ⟨w774227 i k, rfl⟩) i k).2)

end w581521.w704916.P
