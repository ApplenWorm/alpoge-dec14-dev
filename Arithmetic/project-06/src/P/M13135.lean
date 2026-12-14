module
public import P.M30148

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace w461327.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ} [Fact (1 < N)]

theorem w466947 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans Fact.out).ne'
theorem w517324 {z : ℂ} (h : z ∈ v752461.w012249 N) : z ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ h
  rintro _ rfl
  refine w103971 (n := N) (zero_lt_one.trans Fact.out).ne' ?_
  rw [← AddChar.map_nsmul_eq_pow]
  simp
theorem w048805 (h : (6 * N : ℂ)⁻¹ ∈ O) : (2 : ℂ)⁻¹ ∈ O ∧ (3 : ℂ)⁻¹ ∈ O ∧ (N : ℂ)⁻¹ ∈ O := by
  have := w466947 (N := N)
  refine ⟨?_, ?_, ?_⟩
  · convert mul_mem (natCast_mem O (3 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O (2 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O 6) h using 1; push_cast; field_simp
theorem w400711 (h : (6 * N : ℂ)⁻¹ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : Hom O N 1 (·.x N a) := by
  have := w466947 (N := N)
  have : (π : ℂ) ≠ 0 := by simp
  refine ⟨_, w687686 ((v752461.w712802 N a ha).v305283 ((2 * π) ^ 2)⁻¹) fun n => ?_, funext fun P => ?_⟩
  · convert neg_mem (mul_mem (mul_mem (w048805 h).1 h) (w517324 (v752461.w485018 N a ha n))) using 1
    simp only [PowerSeries.coeff_C_mul]; field_simp; ring
  · simp only [w196953.x, Pi.mul_apply, pow_one, v204373]; field_simp

theorem v718188 {β : Type} (Φ : SL(2, ℤ) → β) (h : ∀ g g', w227966 (N := N) g = w227966 g' → Φ g = Φ g')
    (T : SL(2, ℤ) → β → β) (e : ∀ g k, T k (Φ g) = Φ (g * k)) :
    ∃ s : Finset β, (∀ x, x ∈ s ↔ ∃ g, Φ g = x) ∧ ∀ k, Set.BijOn (T k) s s := by
  have f : (Set.range Φ).Finite := (Set.finite_range (Φ ∘ Function.invFun (w227966 (N := N)))).subset (by
    rintro _ ⟨g, rfl⟩; exact ⟨w227966 g, h _ _ (Function.invFun_eq ⟨g, rfl⟩)⟩)
  refine ⟨f.toFinset, fun x => f.mem_toFinset, fun k => ?_⟩
  rw [f.coe_toFinset]
  refine (f.surjOn_iff_bijOn_of_mapsTo (by rintro _ ⟨g, rfl⟩; exact ⟨_, (e g k).symm⟩)).1 ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g * k⁻¹, rfl⟩, by rw [e, inv_mul_cancel_right]⟩
theorem w336985 {ι : Type} (s : Finset ι) (F : ι → w196953 → ℂ) (P : w196953) (n : ℕ) :
    (∏ i ∈ s, (X + C (F i))).coeff n P = (∏ i ∈ s, (X + C (F i P))).coeff n := by
  have := coeff_map (p := ∏ i ∈ s, (X + C (F i))) (Pi.evalRingHom (fun _ => ℂ) P) n
  simpa [Polynomial.map_prod] using this.symm
theorem w440474 (Φ : SL(2, ℤ) → w196953 → ℂ) (h : ∀ g g', w227966 (N := N) g = w227966 g' → Φ g = Φ g')
    (e : ∀ g k P, Φ g (v089970 k P) = Φ (g * k) P) (m : ∀ g, Φ g ∈ w599573 O N) {P : w196953} (c : P.c₄ ∈ O) : Φ 1 P ∈ O := by
  obtain ⟨s, s1, s2⟩ := v718188 Φ h (fun k F => F ∘ v089970 k) fun g k => funext (e g k)
  refine neg_mem_iff.1 (w506504 (q := ∏ F ∈ s, (X + C (F P))) (monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _)
    (fun n => ?_) (by rw [eval_prod]; exact Finset.prod_eq_zero ((s1 _).2 ⟨1, rfl⟩) (by simp)))
  obtain ⟨H, hH⟩ := w943734 (Hom.w488423 (O := O) (N := N) (k := 0) (by
    simpa using Hom.coeff (k := 0) (s := s) (F := fun F => F) (fun F hF => ⟨F, by
      obtain ⟨g, rfl⟩ := (s1 F).1 hF; exact m g, by simp⟩) n)) fun k P => by
    rw [w336985, w336985]
    exact congrArg (coeff · n) (Finset.prod_nbij _ (s2 k).1 (s2 k).2.1 (s2 k).2.2 fun _ _ => rfl)
  rw [← w336985 s fun F => F, hH, w309507, show P.c₄ ^ 3 = algebraMap O ℂ (⟨_, c⟩ ^ 3) from rfl, aeval_algebraMap_apply]
  exact Subtype.prop _
theorem w381392 (h : (6 * N : ℂ)⁻¹ ∈ O) {P : w196953} (c : P.c₄ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : P.x N a ∈ O := by
  have := w440474 (N := N) (fun g P => P.x N (w227966 g a) ^ 6) (fun g g' e => by rw [e])
    (fun g k P => by rw [w657151, w516939]) (fun g => Hom.w488423 (k := 1) ((w400711 h (w117234 g ha)).pow 6)) c
  rw [w162224] at this
  exact w103971 (by norm_num) this
theorem w895774 (h : (6 * N : ℂ)⁻¹ ∈ O) {P : w196953} (c : P.c₄ ∈ O) {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a ≠ b) (h2 : a ≠ -b) : P.x N a - P.x N b ∉ O.nonunits := by
  have W := v752461.w902043 w144604 w793698.1 N
  have := w440474 (N := N) (fun g P => (P.x N (w227966 g a) - P.x N (w227966 g b))⁻¹ ^ 12) (fun g g' e => by rw [e])
    (fun g k P => by rw [w657151, w657151, w516939, w516939]) (fun g => by
      obtain ⟨-, m, A, β, β', w747348, -, w583709⟩ := W _ _ (w117234 g ha) (w117234 g hb) ((w107572 g).ne h1)
        fun e => h2 (w107572 g (e.trans (mulVec_neg _ _).symm))
      convert mul_mem (w094127 (pow_mem (w048805 h).2.2 m)) (w728477 w583709 fun n => w517324 (w747348 n).2) using 1
      funext P
      have := w466947 (N := N)
      simp only [Pi.mul_apply, w579167, w196953.x, ← P.w739387, ← sub_div, inv_div, div_pow, inv_pow, div_div_eq_mul_div]
      rw [← mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ this), ← pow_mul]) c
  simp only [w162224] at this
  rw [O.mem_nonunits_iff_or, not_or, not_not]
  exact ⟨by rw [w196953.x, w196953.x, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 ((W a b ha hb h1 h2).1 _)) (w714672 P),
    w103971 (by norm_num) this⟩

theorem v709014 : v405171 := fun O N P hN h c a ha => by
  have : Fact (1 < N) := ⟨hN⟩
  exact ⟨w381392 h c ha, fun b hb k => not_not.1 fun n => w895774 h c ha hb (not_or.1 n).1 (not_or.1 n).2 k⟩

def w161820 (P : w196953) : Prop := P.c₄ ≠ 0 ∧ P.c₆ ≠ 0
variable (O) in
def w682062 (θ : w196953 → ℂ) : Subring (w196953 → ℂ) := Subring.closure {F | (∃ c ∈ O, F = fun _ => c) ∨ F = w196953.c₄ ∨ F = w196953.c₆ ∨ F = θ}
variable {θ : w196953 → ℂ}
theorem w780066 {c : ℂ} (h : c ∈ O) : (fun _ => c) ∈ w682062 O θ := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
theorem w267518 : w196953.c₄ ∈ w682062 O θ := Subring.subset_closure (.inr (.inl rfl))
theorem w804636 : w196953.c₆ ∈ w682062 O θ := Subring.subset_closure (.inr (.inr (.inl rfl)))
theorem w129548 : θ ∈ w682062 O θ := Subring.subset_closure (.inr (.inr (.inr rfl)))
theorem w710808 : w682062 O 0 ≤ w682062 O θ := Subring.closure_le.2 (by
  rintro _ (⟨c, h, rfl⟩ | rfl | rfl | rfl); exacts [w780066 h, w267518, w804636, zero_mem _])
theorem w367693 {k : ℕ} {F : w196953 → ℂ} (h : Hom O N k F) (inv : ∀ g P, F (v089970 g P) = F P) :
    ∃ R ∈ w682062 O 0, ∀ P, w161820 P → F P = R P := by
  obtain ⟨a, a', b, b', n, e1, e2, e⟩ : ∃ a a' b b' n, a + a' = 2 ∧ b + b' = 1 ∧ k + 2 * (a + 1) + 3 * (b + 1) = 6 * n :=
    ⟨(k + 2) % 3, 2 - (k + 2) % 3, (k + 1) % 2, 1 - (k + 1) % 2,
      (k + 2 * ((k + 2) % 3 + 1) + 3 * ((k + 1) % 2 + 1)) / 6, by omega, by omega, by omega⟩
  obtain ⟨H, hH⟩ := w943734 (Hom.w488423 (e ▸ (h.mul (w869207.pow (a + 1))).mul (w293610.pow (b + 1))))
    fun g P => by simp only [Pi.mul_apply, Pi.pow_apply, inv, w208382, w473306]
  simp only [Pi.mul_apply, Pi.pow_apply] at hH
  have w022064 : ∀ (H : O[X]) (r : O), aeval (r : ℂ) H = 0 → X - C r ∣ H := fun H r e => dvd_iff_isRoot.2
    (Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r H).symm.trans e))
  have pt : ∀ z, ∃ P : w196953, w949631 P.τ = z := fun z =>
    let ⟨τ, h⟩ := w793698.1.1 z; let ⟨P, e⟩ := w121997 τ; ⟨P, e ▸ h⟩
  obtain ⟨H, rfl⟩ := w022064 H 0 (by
    obtain ⟨P, e⟩ := pt 0
    have := hH P
    rw [e, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((w309507 P).symm.trans e)] at this
    simpa using this.symm)
  obtain ⟨H, rfl⟩ := w022064 H 1728 (by
    obtain ⟨P, e⟩ := pt 1728
    have := hH P
    rw [e, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((w014286 P).symm.trans (sub_eq_zero.2 e))] at this
    change aeval (1728 : ℂ) H = 0
    simpa using this.symm)
  refine ⟨w196953.c₄ ^ a' * w196953.c₆ ^ b' * ∑ i ∈ Finset.range (H.natDegree + 1), (fun _ => (H.coeff i : ℂ)) * (w196953.c₄ ^ 3) ^ i,
    mul_mem (mul_mem (pow_mem w267518 _) (pow_mem w804636 _))
      (sum_mem fun i _ => mul_mem (w780066 (H.coeff i).2) (pow_mem (pow_mem w267518 _) _)), fun P g => ?_⟩
  have := hH P
  simp only [map_mul, map_sub, aeval_X, map_zero, sub_zero, map_ofNat] at this
  rw [w014286, w309507, aeval_eq_sum_range] at this
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (a + 1) g.1) (pow_ne_zero (b + 1) g.2)) ?_
  rw [← mul_assoc, this]
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
  rw [show P.c₆ ^ 2 = P.c₆ ^ b' * P.c₆ ^ (b + 1) by rw [← pow_add]; congr 1; omega]
  nth_rw 1 [show P.c₄ ^ 3 = P.c₄ ^ a' * P.c₄ ^ (a + 1) by rw [← pow_add]; congr 1; omega]
  simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply]
  ring

theorem v297793 {β : Type} [DecidableEq β] {s : Finset β} {T : SL(2, ℤ) → β → β} (hT : ∀ k, Set.BijOn (T k) s s) (t : β → w196953 → ℂ)
    (t1 : ∀ x ∈ s, Hom O N 1 (t x)) (t2 : ∀ k x P, t x (v089970 k P) = t (T k x) P) {x₀ : β} (h0 : x₀ ∈ s) :
    (∃ (n : ℕ) (R : ℕ → w196953 → ℂ), (∀ i, R i ∈ w682062 O 0) ∧ ∀ P, w161820 P → ∀ z,
      ∏ x ∈ s, (z + t x P) = ∑ i ∈ Finset.range n, R i P * z ^ i) ∧
    ∀ r : β → w196953 → ℂ, (∀ x ∈ s, r x ∈ w599573 O N) → (∀ k x P, r x (v089970 k P) = r (T k x) P) →
      ∃ S ∈ w682062 O (t x₀), ∀ P, w161820 P → S P = r x₀ P * ∏ x ∈ s.erase x₀, (-t x₀ P + t x P) := by
  have key : ∀ q : (w196953 → ℂ)[X], (∀ i, ∃ R ∈ w682062 O 0, ∀ P, w161820 P → q.coeff i P = R P) →
      ∃ (n : ℕ) (R : ℕ → w196953 → ℂ), (∀ i, R i ∈ w682062 O 0) ∧ ∀ P, w161820 P → ∀ z,
        (q.map (Pi.evalRingHom (fun _ => ℂ) P)).eval z = ∑ i ∈ Finset.range n, R i P * z ^ i := fun q h => by
    choose R a b using h
    exact ⟨_, R, a, fun P g z => by
      rw [eval_map, eval₂_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [← b i P g]; rfl⟩
  constructor
  · simpa [Polynomial.map_prod, eval_prod] using key _ fun i => w367693 (Hom.coeff t1 i) fun k P => by
      rw [w336985, w336985]
      exact congrArg (coeff · i) (Finset.prod_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun _ _ => by rw [t2])
  intro r r1 r2
  obtain ⟨n, R, a, b⟩ := key (∑ x ∈ s, C (r x) * ∏ y ∈ s.erase x, (X + C (t y))) fun i => by
    simp only [finsetSum_coeff, coeff_C_mul]
    refine w367693 (k := 0 + 1 * (s.card - 1 - i)) (Hom.v078602 fun x hx => Hom.mul ⟨_, r1 x hx, by simp⟩
      (Finset.card_erase_of_mem hx ▸ Hom.coeff (fun y hy => t1 y (Finset.mem_of_mem_erase hy)) i)) fun k P => ?_
    simp only [Finset.sum_apply, Pi.mul_apply, w336985, r2, t2]
    refine Finset.sum_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun x hx => ?_
    rw [← Finset.prod_image (f := fun y => X + C (t y P)) ((hT k).2.1.mono (Finset.erase_subset x s))]
    congr 4
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_erase, Finset.coe_erase,
      (hT k).2.1.image_sdiff_subset (Set.singleton_subset_iff.2 hx), (hT k).image_eq, Set.image_singleton]
  refine ⟨∑ i ∈ Finset.range n, R i * (-t x₀) ^ i, sum_mem fun i _ => mul_mem (w710808 (a i))
    (pow_mem (neg_mem w129548) _), fun P g => ?_⟩
  have := b P g (-t x₀ P)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, map_X, map_C,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C, Pi.evalRingHom_apply] at this
  rw [Finset.sum_eq_single_of_mem x₀ h0 fun x _ ne => mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, h0⟩) (neg_add_cancel _))] at this
  simpa using this.symm
end
end w461327.A
