import P.M19575
import P.M71016
import P.M12172
import P.M02884
import P.M84162

namespace w595962

open w242173.K w807688 CategoryTheory
open private v134199 from P.M84162

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {g k N m : ℕ}

section
variable {c δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

open Matrix in
private theorem w825309.v439727 (h : w825309 Ω Ω' T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun a e => ?_
  have e' := h.form a (-a.2, a.1)
  rw [e] at e'
  simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
  have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

private theorem w095571.w029656 {σ : K →+* ℂ} (X : w095571 A σ g k N m) (N₀ : N ≠ 0)
    (hN : Even N) (h : w825309 X.Ω Ω' T) (δ₀ : δ ≠ 0) (exponent : ∀ l, δ • w502884 l ∈ w170456 T) :
    ∃ f Λ, w100347 f Λ ∧ (∀ a, w443008 Ω' a ∈ Λ ↔ X.v738330 (T a) = 0) ∧
      ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · (T a)) = κ • f (w443008 Ω' a) := by
  obtain ⟨f, Λ, E, mem, value⟩ := X.w597433 N₀ hN
  obtain ⟨P, hP⟩ := X.w499241.w867373
  obtain ⟨Q, hQ⟩ := h.w499241.w867373
  obtain ⟨M, hM⟩ := h.linear
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := M.mulVecLin.toContinuousLinearMap
  have hB (a) : B (w443008 Ω' a) = w443008 X.Ω (T a) := (hM a).symm
  have mem' (a) : B (w443008 Ω' a) ∈ Λ ↔ X.v738330 (T a) = 0 := hB a ▸ mem _
  refine ⟨f ∘ B, Λ.comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ q => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (k * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem',
    fun a => by simpa only [Function.comp_apply, hB] using value (T a)⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at q
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.w808836 _ _ _ q
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, map_eq_zero_iff _ h.v439727] at e
    rw [e, map_zero]
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < k * δ := by have := X.ne_zero; positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((k : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((k : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      refine mul_le_of_le_one_right p.le (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le
    · obtain ⟨l, hl⟩ := w824545.1 (exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      have e : a - (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)) =
          w502884 (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋) := by ext <;> simp [w502884]
      rw [← map_sub, ← smul_sub, e, hQ]
      refine (mem' _).2 ?_
      rw [mul_smul, map_smul, Nat.cast_smul_eq_nsmul ℝ δ, hl, X.w764974]

end

private theorem w095571.v950857 (X : w095571 A (e.comp (algebraMap K w340002)) g k N m) {y : Fin m → w340002} {x}
    (h : v760179 e y (X.form · x)) : ∃ P : w207321 A, X.w961102.w375031 P.v207258 y := by
  obtain ⟨u, u₀, q⟩ := h
  let c := X.w961102
  let d : w123946.v209447 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  exact (w123946.v209447.w588642.v478784 d (algebraMap K w340002) e (P := (X.v738330 x).hom) ((w123946.v209447.w588642.smul d (X.w817967 x)).2
    ⟨Units.mk0 u⁻¹ (inv_ne_zero u₀), (eq_inv_smul_iff₀ u₀).2 q.symm⟩)).imp fun _ => And.left

theorem w095571.w845864 [NumberField K] (X : w095571 A (e.comp (algebraMap K w340002)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {p : V (Fin g) →ₗ[ℝ] V (Fin g)} {δ : ℕ} (hp : w780547 X.Ω p) (ne : p ≠ LinearMap.id)
    (δ₀ : δ ≠ 0) (w129731 : ∀ l, ∃ l', δ • p (w502884 l) = w502884 l')
    (w050415 : ∀ (τ : RingAut ℂ) h x, ∃ x', w300491.map A (τ : ℂ →+* ℂ) h (X.v738330 (p x)) = X.v738330 (p x')) :
    ∃ (B : w589644 K) (φ : w207321 B →+ w207321 A), w043975 φ ∧ dim B < g ∧
      ∀ (Q : w207321 A) x, w300491.map A e rfl Q = X.v738330 (p x) → Q ∈ φ.range := by
  obtain ⟨c, le, Ω', T, hT, range⟩ := hp.w021899 X.w499241 δ₀ w129731
  have lt : c < g := le.lt_of_ne fun q => by
    subst q
    refine ne (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range p := range ▸ LinearMap.injective_iff_surjective.1 hT.v439727 x
    exact hp.idempotent y
  obtain ⟨f, Λ, embeds, mem, value⟩ := X.w029656 N₀ hN hT δ₀ (hT.w403075 hp δ₀ w129731 range).1
  obtain ⟨W, hW⟩ := hT.w499241.w867373
  rw [← hW] at mem value
  have rep {y : Fin m → w340002} (a) : v760179 e y (X.form · (T a)) ↔ v760179 e y (f (W a)) := by
    obtain ⟨κ, w568087, q⟩ := value a
    exact ⟨fun ⟨u, u₀, r⟩ => ⟨κ⁻¹ * u, by positivity, by rw [mul_smul, ← r, q, inv_smul_smul₀ w568087]⟩,
      fun ⟨u, u₀, r⟩ => ⟨κ * u, by positivity, by rw [mul_smul, ← r, q]⟩⟩
  have point (P : w207321 A) (a) (h : w300491.map A e rfl P = X.v738330 (T a)) : ∃ y, v760179 e y (f (W a)) :=
    (X.w887413 P).imp fun y k => (rep a).1 ((X.w372333 e rfl k _).1 h)
  have conj {τ : RingAut ℂ} {h} {a a'} (q : w300491.map A (τ : ℂ →+* ℂ) h (X.v738330 (T a)) = X.v738330 (T a')) :
      ∃ t : ℂ, τ ∘ f (W a) = t • f (W a') := by
    obtain ⟨u, u₀, r⟩ := (X.w372333 _ h (P := X.v738330 (T a)) (X.w817967 (T a)) _).1 q
    obtain ⟨κ, w568087, s⟩ := value a
    obtain ⟨κ', -, s'⟩ := value a'
    have := (map_ne_zero τ).2 w568087
    refine ⟨κ' / (u * τ κ), funext fun i => ?_⟩
    have := congrFun (s'.symm.trans (r.trans (congrArg (u • τ ∘ ·) s))) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at this ⊢
    rw [div_mul_eq_mul_div, this]
    field_simp
  obtain ⟨B, F, ch, S, ker, w281695, coord, -⟩ := w847612 K (e := e) embeds (fun n z n₀ q => by
      obtain ⟨a, rfl⟩ := W.surjective z
      rw [← map_nsmul, mem, map_nsmul, map_nsmul] at q
      obtain ⟨P, hP⟩ := v790910.w996960 (A := w357067.w664428.w321856 A) (v790910.w491231 w123946.v490912) rfl n₀ q
      exact point P a hP) fun σ => by
    have h : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K w340002)) = e.comp (algebraMap K w340002) :=
      RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩
    refine ⟨map_zero W ▸ conj (h := h) (by simp only [map_zero]), fun z => ?_⟩
    obtain ⟨a, rfl⟩ := W.surjective z
    obtain ⟨x, hx⟩ : T a ∈ LinearMap.range p := range ▸ ⟨a, rfl⟩
    obtain ⟨x', q⟩ := w050415 σ.1 h x
    obtain ⟨a', ha'⟩ : p x' ∈ LinearMap.range T := range ▸ ⟨x', rfl⟩
    exact ⟨W a', conj (hx ▸ ha' ▸ q)⟩
  have inj (C : w589644 K) : Function.Injective (w300491.map C (i := algebraMap K w340002) e rfl) :=
    v790910.w350878 (w357067.w664428.w321856 C) e rfl
  have param (R : w207321 B) : ∃ a, w300491.map B e rfl R = F.exp (S (W a)) :=
    ((F.w930496.surj.comp (S.surjective.comp W.surjective)) _).imp fun _ => Eq.symm
  obtain ⟨u, hu⟩ := v134199 ch X.w961102 fun y R k => (param R).elim fun a ha =>
    X.v950857 ((rep a).2 ((coord R y _ ha).1 k))
  let φ (R : w207321 B) : w207321 A := Additive.ofMul (R.hom ≫ u)
  have key {R : w207321 B} {a} (h : w300491.map B e rfl R = F.exp (S (W a))) : w300491.map A e rfl (φ R) = X.v738330 (T a) := by
    obtain ⟨y, k⟩ : ∃ y, ch.w375031 R.v207258 y :=
      w123946.v209447.w360555 ⟨ch.1, ch.2, ch.3, ch.4, ch.5, ch.6, ch.7, ch.8⟩ R.v207258
    have r := (rep a).2 ((coord R y _ h).1 k)
    obtain ⟨P, k'⟩ := X.v950857 r
    rw [show φ R = P from hu y R P k k']
    exact (X.w372333 e rfl k' _).2 r
  refine ⟨B, .mk' φ fun R R' => inj A ?_, ⟨(injective_iff_map_eq_zero _).2 fun R q => inj B ?_, u, fun _ => rfl⟩,
    F.dim_eq ▸ lt, fun P x h => ?_⟩
  · obtain ⟨a, ha⟩ := param R
    obtain ⟨a', ha'⟩ := param R'
    rw [map_add, key ha, key ha', key (a := a + a') (by simp only [map_add, ha, ha']), map_add, map_add]
  · obtain ⟨a, ha⟩ := param R
    rw [ha, map_zero, ker, mem, ← key ha]
    exact (congrArg _ q).trans (map_zero _)
  · obtain ⟨a, ha⟩ : p x ∈ LinearMap.range T := range ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := point P a (ha ▸ h)
    obtain ⟨R, hR⟩ := w281695 y _ hy
    exact ⟨R, inj A ((key hR).trans (ha ▸ h.symm))⟩

end w595962
