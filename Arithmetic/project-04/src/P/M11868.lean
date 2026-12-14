import P.M08591
import P.M12807
set_option autoImplicit false

namespace w901613.C
open E291425 MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]
abbrev w702044 (K : Type) [Field K] : Type := AlgebraicClosure K
def up {ι : Type} (x : ι → K) : ι → w702044 K := fun i => algebraMap K _ (x i)
def w534253 (P : w300491 (w702044 K) 2) (σ : w702044 K ≃ₐ[K] w702044 K) (τ : P.Φ →+* P.Φ) : Prop :=
  (∀ a, τ (algebraMap (w702044 K) P.Φ a) = algebraMap (w702044 K) P.Φ (σ a)) ∧ ∀ j, τ (P.y j) = P.y j
def w673381 (P : w300491 (w702044 K) 2) : Prop := ∀ σ, ∃ τ, w534253 P σ τ
def v050344 (P : w300491 (w702044 K) 2) (v : w877358 (w702044 K) P.Φ) : Prop := ∀ σ τ, w534253 P σ τ → ∀ u, v.v121985 (τ u) = v.v121985 u
def v405338 (P : w300491 (w702044 K) 2) (O : w877358 (w702044 K) P.Φ) (x : P.Φ) : Prop := w014574 O x ∧ ∀ σ τ, w534253 P σ τ → τ x = x
def Val (P : w300491 (w702044 K) 2) (x : P.Φ) (v : w877358 (w702044 K) P.Φ) (c : K) : Prop :=
  v.w961495 (x - algebraMap (w702044 K) P.Φ (algebraMap K _ c)) 1
variable {P P' : w300491 (w702044 K) 2} {σ : w702044 K ≃ₐ[K] w702044 K} {τ : P.Φ →+* P.Φ} {v O : w877358 (w702044 K) P.Φ} {x : P.Φ}

section
omit [CharZero K]
theorem w986986 (S : Subfield P.Φ) (h1 : ∀ a, algebraMap (w702044 K) P.Φ a ∈ S) (h2 : ∀ j, P.y j ∈ S) (u : P.Φ) : u ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField h1)).2 (Set.range_subset_iff.2 h2) (P.gen.ge trivial)
theorem w534253.v403300 (h : w534253 P σ τ) : Function.Surjective τ :=
  w986986 τ.fieldRange (fun a => ⟨_, (h.1 _).trans (congrArg _ (σ.apply_symm_apply a))⟩) fun j => ⟨_, h.2 j⟩
def w534253.v132842 (h : w534253 P σ τ) (v : w877358 (w702044 K) P.Φ) : w877358 (w702044 K) P.Φ :=
  ⟨v.val.comap τ, v.surj.comp h.v403300, fun c hc => (congrArg v.val (h.1 c)).trans (v.const _ ((map_ne_zero σ).2 hc))⟩
theorem v050344.v494659 (h : v050344 P v) (t : w534253 P σ τ) (u : P.Φ) (n : ℤ) : v.w961495 (τ u) n ↔ v.w961495 u n := by
  rw [v.w520643, v.w520643, h σ τ t, map_eq_zero]
theorem w534253.aeval (h : w534253 P σ τ) (F : MvPolynomial (Fin 3) K) :
    τ (aeval P.y (map (algebraMap K (w702044 K)) F)) = aeval P.y (map (algebraMap K (w702044 K)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, h.1, σ.commutes]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h.2]
theorem w338237 {p : Fin 3 → K} (h : v.w615998 P.y (up p)) (u : ∀ w : w877358 (w702044 K) P.Φ, w.w615998 P.y (up p) → w = v) :
    v050344 P v := fun σ τ t a => by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨c, rfl⟩ := t.v403300 c
  refine congrArg (w877358.v121985 · a) (u (t.v132842 v) ⟨h0, c, fun i => ?_⟩)
  change v.w961495 (τ _) 1
  rw [map_sub, map_mul, t.1, t.2, up, σ.commutes]
  exact hc i
theorem w007417 {c c' : w702044 K} (h : v.w961495 (x - algebraMap _ P.Φ c) 1) (h' : v.w961495 (x - algebraMap _ P.Φ c') 1) : c = c' := by
  have h1 := h'.v121055 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.w209885, sub_eq_zero] at h1
end

theorem w593485 {ι : Type} (t : Finset ι) (p : ι → Fin 3 → K) (ht : P.e * P.e < t.card)
    (hx : ∀ i j, ∀ c : w702044 K, up (p i) = c • up (p j) → i = j)
    (h : ∀ j ∈ t, ∃ v : w877358 (w702044 K) P.Φ, v.w615998 P.y (up (p j))) : w673381 P := fun σ => by
  obtain ⟨τ, a, b⟩ := hom P ((algebraMap _ P.Φ).comp (σ : w702044 K →+* w702044 K)) P.y (by
    rw [← eval₂_map]
    refine w949577 P (P.w425752.2.map _) t _ ht hx fun j hj => ⟨?_, h j hj⟩
    obtain ⟨v, w573381⟩ := h j hj
    have h1 := (w573381.w454966 P.w425752.2).1 ((w877358.w454966 P.w425752.2).2 (by
      rw [(P.w316870 P.w425752.2).2 dvd_rfl]; exact v.w874764 _))
    have h2 := MvPolynomial.map_eval (σ : w702044 K →+* w702044 K) (up (p j)) P.H
    rw [h1, map_zero, show (σ : w702044 K →+* w702044 K) ∘ up (p j) = up (p j) from funext fun i => σ.commutes _] at h2
    exact h2.symm) fun c x => w711479 P c fun j => σ (x j)
  exact ⟨τ, a, fun j => by rw [b, P.one, inv_one, one_mul]⟩

theorem w059339 (hO : v050344 P O) (h : w014574 O x) {m : ℕ} (hm : -(m : ℤ) ≤ O.v121985 x) (S : Finset (w877358 (w702044 K) P.Φ))
    (hS : O ∉ S) (hn : m * 1 < S.card) (hF : ∀ v ∈ S, v050344 P v) : ∃ x', v405338 P O x' ∧ -(m : ℤ) ≤ O.v121985 x' := by
  obtain ⟨V, h1, h2⟩ := h.v896483 hm S hS hn
  obtain ⟨c₀, a₀, c₁, a₁, ne⟩ := Finset.one_lt_card.1 h1
  obtain ⟨v₀, b₀, e₀⟩ := h2 c₀ a₀
  obtain ⟨v₁, b₁, e₁⟩ := h2 c₁ a₁
  have d := sub_ne_zero.2 ne.symm
  obtain ⟨h3, h4⟩ := h.w255389 (inv_ne_zero d) (-((c₁ - c₀)⁻¹ * c₀))
  have ev : ∀ {v : w877358 (w702044 K) P.Φ} {x : P.Φ} {c : w702044 K} (α β : w702044 K), v.w961495 (x - algebraMap _ P.Φ c) 1 →
      v.w961495 (α • x + algebraMap _ P.Φ β - algebraMap _ P.Φ (α * c + β)) 1 := fun α β e => by
    convert e.smul α using 1
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  have f₀ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₀
  have f₁ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₁
  rw [add_neg_cancel] at f₀
  rw [← sub_eq_add_neg (_ * c₁), ← mul_sub, inv_mul_cancel₀ d] at f₁
  refine ⟨_, ⟨h3, fun σ τ t => ?_⟩, h4.symm ▸ hm⟩
  generalize (c₁ - c₀)⁻¹ • x + algebraMap _ P.Φ (-((c₁ - c₀)⁻¹ * c₀)) = y at h3 f₀ f₁
  obtain ⟨α, β, e⟩ := h3.v957874 (a := τ y) (fun v w573381 => h3.reg (t.v132842 v) fun e => w573381 (w877358.v561332 fun u hu => by
    obtain ⟨u, rfl⟩ := t.v403300 u
    rw [hO.v494659 t, ← e]
    exact hu)) (hO σ τ t y).ge
  have g₀ := ((hF _ b₀).v494659 t _ _).2 f₀
  have g₁ := ((hF _ b₁).v494659 t _ _).2 f₁
  rw [map_sub, t.1, e] at g₀ g₁
  have k₀ := w007417 g₀ (ev α β f₀)
  have k₁ := w007417 g₁ (ev α β f₁)
  rw [map_zero, mul_zero, zero_add] at k₀
  rw [map_one, mul_one, ← k₀, add_zero] at k₁
  rw [e, ← k₀, ← k₁, one_smul, map_zero, add_zero]

theorem v405338.val (h : v405338 P O x) (d : w673381 P) (w573381 : v050344 P v) {c : w702044 K} (e : v.w961495 (x - algebraMap _ P.Φ c) 1) :
    ∃ a, algebraMap K _ a = c := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 fun σ => by
  obtain ⟨τ, t⟩ := d σ
  have h1 := (w573381.v494659 t _ _).2 e
  rw [map_sub, t.1, h.2 σ τ t] at h1
  exact w007417 h1 e

variable {f : E291425.v838904 (w702044 K) 2} (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (w702044 K)) F) (o : Over f P' P)
include hf
omit [CharZero K] in
theorem v473848 {τ' : P'.Φ →+* P'.Φ} (t' : w534253 P' σ τ') (t : w534253 P σ τ) (u : P.Φ) : τ' (o.φ u) = o.φ (τ u) := by
  have h1 : ∀ i, τ' (f.v987712 P'.y i) = f.v987712 P'.y i := fun i => by
    obtain ⟨F, e⟩ := hf i
    rw [E291425.v838904.v987712, e]
    exact t'.aeval F
  have h2 := eq_inv_of_mul_eq_one_left ((o.eq P.b).symm.trans (by rw [P.one, map_one]))
  refine w986986 (RingHom.eqLocusField (τ'.comp o.φ) ((o.φ : P.Φ →+* P'.Φ).comp τ)) (fun a => ?_) (fun j => ?_) u
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.1, o.φ.commutes, o.φ.commutes, t'.1]
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.2, o.eq, h2, map_mul, map_inv₀, h1, h1]
theorem v050344.v163401 (d : w673381 P') {w : w877358 (w702044 K) P'.Φ} (h : v050344 P' w) : v050344 P (v163401 o.φ w) := fun σ τ t u => by
  obtain ⟨τ', t'⟩ := d σ
  have h1 := h σ τ' t' (o.φ u)
  rw [v473848 hf o t' t, w732177, w732177] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (w744465 _ _).ne') h1

theorem v034202 (d' : w673381 P') (d : w673381 P) {O : w877358 (w702044 K) P'.Φ} {x : P'.Φ} {z : P.Φ} (h : v405338 P' O x)
    (h' : v405338 P (v163401 o.φ O) z) (le : (v163401 o.φ O).v121985 z ≤ O.v121985 x) : ∃ (m : ℕ) (ψ : v838904 K 1 m), 0 < m ∧ m ≤ v857391 o.φ ∧
      (m = 1 → v857391 o.φ = 1) ∧ aeval ![x, 1] (map (algebraMap K (w702044 K)) (ψ.F 0)) =
        aeval ![x, 1] (map (algebraMap K (w702044 K)) (ψ.F 1)) * o.φ z ∧ ∀ w (c c' : K), Val P' x w c → Val P z (v163401 o.φ w) c' →
        ∃ a : K, a ≠ 0 ∧ a • ψ.v089970 ![c, 1] = ![c', 1] := by
  obtain ⟨m, α, β, m0, m1, w066881, rel, w544947, w073250⟩ := (v791119 o.φ h.1 h'.1).2 le
  have fx : ∀ σ : w702044 K ≃ₐ[K] w702044 K, ∀ i < m, σ (α i) - α i = 0 ∧ σ (β i) - β i = 0 := fun σ => by
    obtain ⟨τ', t'⟩ := d' σ
    obtain ⟨τ, t⟩ := d σ
    have h1 := congrArg τ' rel
    simp only [Algebra.smul_def, map_add, map_sum, map_mul, map_pow, map_zero, t'.1, h.2 σ τ' t', v473848 hf o t' t,
      h'.2 σ τ t] at h1 rel
    refine w544947 _ _ (Eq.trans ?_ (sub_eq_zero.2 (h1.trans rel.symm)))
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_sub, map_sub]; ring
  choose! a ha using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).1
  choose! b hb using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (β i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).2
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → K) → v514832 K 1, ∀ a, G a = ∑ i ∈ Finset.range m, C (a i) * (X 0 ^ i * X 1 ^ (m - i)) :=
    ⟨_, fun _ => rfl⟩
  have g1 : ∀ a, (G a).IsHomogeneous m := fun a => by
    rw [hG]
    refine IsHomogeneous.sum _ _ _ fun i hi => IsHomogeneous.C_mul ?_ _
    simpa only [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] using
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 (m - i))
  have g2 : ∀ {a : ℕ → K} {α : ℕ → w702044 K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) → ∀ c : w702044 K,
      aeval ![c, 1] (G a) = ∑ i ∈ Finset.range m, α i * c ^ i := fun e c => by
    rw [hG, map_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
  have w731638 : (-(X 0 ^ m + G b)).IsHomogeneous m := ((isHomogeneous_X_pow 0 m).add (g1 b)).neg
  have w969539 : ∀ c : w702044 K, aeval ![c, 1] (-(X 0 ^ m + G b)) = -(c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i) := fun c => by
    rw [map_neg, map_add, g2 hb]; simp
  refine ⟨m, ⟨![-(X 0 ^ m + G b), G a], Fin.forall_fin_two.2 ⟨w731638, g1 a⟩, fun y hy => ?_⟩, m0, m1, w066881, ?_,
    fun w c c' e e' => ?_⟩
  · have w253539 : aeval y (-(X 0 ^ m + G b)) = 0 := hy 0
    have w223984 : aeval y (G a) = 0 := hy 1
    have y2 : y 1 = 0 := by_contra fun n => by
      have e : (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] := funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩)
      refine w073250 ((y 1)⁻¹ * y 0) (neg_eq_zero.1 ?_) ?_
      · rw [← w969539, ← e, w399216 w731638, w253539, mul_zero]
      · rw [← g2 ha, ← e, w399216 (g1 a), w223984, mul_zero]
    rw [hG, map_neg, map_add, map_sum, Finset.sum_eq_zero fun i hi => by
      simp [y2, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]] at w253539
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [m0.ne'] using w253539, y2⟩)
  · have w120277 : ∀ {a : ℕ → K} {α : ℕ → w702044 K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) →
        aeval ![x, 1] (map (algebraMap K (w702044 K)) (G a)) = ∑ i ∈ Finset.range m, algebraMap _ _ (α i) * x ^ i := fun e => by
      rw [hG, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
    change aeval _ (map _ (-(X 0 ^ m + G b))) = aeval _ (map _ (G a)) * _
    rw [map_neg, map_neg, map_add, map_add, w120277 ha, w120277 hb, neg_eq_iff_add_eq_zero, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    exact Eq.trans (congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring)) rel
  have w450000 : ∀ A : v514832 K 1, algebraMap K (w702044 K) (eval ![c, 1] A) = aeval ![algebraMap K (w702044 K) c, 1] A := fun A =>
    (w440942 (Algebra.ofId K (w702044 K)) _ A).trans
      (congrArg (aeval · A) (funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)))
  have w456038 := (w774954 o.φ w _).2 e'
  rw [map_sub, o.φ.commutes] at w456038
  have w475049 := w877358.w871595 (v := w) (y := ![x, o.φ z]) (x := ![algebraMap K _ c, algebraMap K _ c'])
    (Fin.forall_fin_two.2 ⟨e, w456038⟩) (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i)
  rw [show aeval ![x, o.φ z] (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i) = 0 by
    simpa [Algebra.smul_def] using rel, zero_sub, ← map_neg, w.w209885, neg_eq_zero] at w475049
  have w303567 : eval ![c, 1] (-(X 0 ^ m + G b)) = eval ![c, 1] (G a) * c' := (algebraMap K (w702044 K)).injective (by
    rw [map_mul, w450000, w450000, w969539, g2 ha, neg_eq_iff_add_eq_zero, ← w475049, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
      map_add, map_sum]
    exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by simp; ring))
  have w824431 : eval ![c, 1] (G a) ≠ 0 := fun n => w073250 (algebraMap K _ c)
    (neg_eq_zero.1 (by rw [← w969539, ← w450000, w303567, n, zero_mul, map_zero])) (by rw [← g2 ha, ← w450000, n, map_zero])
  exact ⟨_, inv_ne_zero w824431, funext (Fin.forall_fin_two.2
    ⟨(congrArg (_ * ·) w303567).trans (inv_mul_cancel_left₀ w824431 c'), inv_mul_cancel₀ w824431⟩)⟩

end
end w901613.C
