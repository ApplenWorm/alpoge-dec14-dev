import P.M54443
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {ρ : K → K} {s : List (Fin n)}
variable (O ϖ ρ) in
def w765278 (r : ℕ) : Type := {z : K // ρ z = z ∧ ϖ.1 ^ r * z ∈ O.toSubring}
theorem w506784 (d : v886995 O ϖ) (σ : w380327 O.toSubring ρ) (r : ℕ) : Nat.card (w765278 O ϖ ρ r) = Nat.card (ResidueField O) ^ r := by
  obtain ⟨w962180, h, e⟩ := d
  haveI : IsPrincipalIdealRing O := ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  have p0 := pow_ne_zero r ϖ.ne_zero
  have ne : maximalIdeal O ≠ ⊥ := by
    rw [e, Ne, Ideal.span_singleton_eq_bot]; exact fun z => ϖ.ne_zero (congrArg Subtype.val z)
  refine (Nat.card_eq_of_bijective (fun z : w765278 O ϖ ρ r => Ideal.Quotient.mk (maximalIdeal O ^ r) ⟨_, z.2.2⟩)
    ⟨fun z z' f => ?_, fun ξ => ?_⟩).trans (cardQuot_pow_of_prime ne)
  · have f := Ideal.Quotient.eq.1 f
    rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at f
    obtain ⟨c, hc⟩ := f
    have hc : ϖ.1 ^ r * z.1 - ϖ.1 ^ r * z'.1 = ϖ.1 ^ r * c.1 := congrArg Subtype.val hc
    rw [← mul_sub, mul_right_inj' p0] at hc
    exact Subtype.ext (z.2.1.symm.trans ((σ.eq _ _ (hc ▸ c.2)).trans z'.2.1))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    have k : ϖ.1 ^ r * ρ (b.1 / ϖ.1 ^ r) - b.1 = ϖ.1 ^ r * (ρ (b.1 / ϖ.1 ^ r) - b.1 / ϖ.1 ^ r) := by rw [mul_sub, mul_div_cancel₀ _ p0]
    refine ⟨⟨ρ (b.1 / ϖ.1 ^ r), σ.eq _ _ (σ.sub _), ?_⟩, Ideal.Quotient.eq.2 ?_⟩
    · rw [eq_add_of_sub_eq k]; exact add_mem (mul_mem (pow_mem h _) (σ.sub _)) b.2
    · rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨⟨_, σ.sub _⟩, Subtype.ext k⟩
theorem w931262.v885041 (φ : w931262 O ϖ) {r : ℤ} (h : 0 < r) {z : O.toSubring} {b} (hb : b ∈ O.toSubring) (e : z.1 = (ϖ ^ r).1 * b) : ¬IsUnit z := fun u => by
  obtain ⟨t, t1, t2⟩ := w684264 u
  have : (ϖ ^ (-r)).1 ∈ O.toSubring := by
    rw [_root_.zpow_neg, Units.inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, t2] : (ϖ ^ r).1 * (b * t) = 1)]
    exact mul_mem hb t1
  have := (φ.pow _).1 this
  omega
theorem w931262.v964276 (φ : w931262 O ϖ) {z : O.toSubring} (h : ¬IsUnit z) : (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ O.toSubring := by
  by_cases z0 : z.1 = 0
  · rw [z0, mul_zero]; exact zero_mem _
  obtain ⟨a, e⟩ := isUnit_iff_ne_zero.2 z0
  obtain ⟨r, ε, p, rfl⟩ := φ.fac a
  rw [← e, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  refine mul_mem ((φ.pow _).2 (by_contra fun f => h (IsUnit.of_mul_eq_one ⟨_, mul_mem ((φ.pow (-r)).2 (by omega)) p.2⟩
    (Subtype.ext ?_)))) p.1
  show z.1 * ((ϖ ^ (-r)).1 * ε⁻¹.1) = 1
  rw [← e, ← Units.val_mul, ← Units.val_mul, _root_.zpow_neg, ← mul_inv, mul_inv_cancel, Units.val_one]
theorem v748150 {M M' : w427199 n A} (h : A.subtype.mapMatrix M = A.subtype.mapMatrix M') : M = M' :=
  Matrix.ext fun a b => Subtype.ext (w536605 h a b)
theorem w692628 (σ : w380327 O.toSubring ρ) {r} (h : r = 0) (z : w765278 O ϖ ρ r) : z.1 = 0 := by
  subst h
  obtain ⟨z, p, q⟩ := z
  exact p.symm.trans ((σ.eq z 0 (by simpa using q)).trans σ.zero)
theorem w112899.v022429 [IsLocalRing A] (γ' : w112899 H A) {ϖ : Rˣ} {ρ : R → R} (hϖ : ϖ.1 ∈ A)
    (nu : ∀ {r : ℤ}, 0 < r → ∀ {z : A} {b}, b ∈ A → z.1 = (ϖ ^ r).1 * b → ¬IsUnit z)
    (w269440 : ∀ {z : A}, ¬IsUnit z → (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ A) (w641148 : w213321 H A Λ) (σ : w380327 A ρ)
    (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ v836415 Λ ν 0) {u y : w427199 n A} (hu : u ∈ U H ⊤ {v | v ∈ v836415 Λ μ 0 ∧ 0 < v ⬝ᵥ ν})
    (hy : y ∈ w682678 H _ Λ ν) : ∃ a : w295602 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧
      (∀ i, (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧ (∀ i, H.wt i ⬝ᵥ μ ≤ 0 → (ϖ ^ (-1 + H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧
      w007812 H Λ A (A.subtype.mapMatrix (u * y) * H.w857491 ν ϖ) (H.w857491 ν ϖ * F H s a) := by
  have γ := (γ'.map A.subtype).tow161820
  obtain ⟨v, v1, v0, m, m1, v', v2, rfl⟩ := γ'.w163597 w641148 hy
  have u1 := w459426 γ'.two (mul_mem (w466153 hu fun i _ q => ⟨q.1.1, q.2⟩) v1)
  have w066881 := w498036 γ'.two m1
  have h1 := (((w927146 hϖ (w459426 γ'.two v2) fun i _ p => ⟨p.1, by have := p.2; rw [dotProduct_neg] at this; omega⟩).mul _).trans
    ⟨_, w359530 inf_le_left w066881, w396951 w066881 (fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (w844146.1 p).2)) ϖ⟩).mul
      (A.subtype.mapMatrix (u * v))
  have pi := w082909 (H := H) ν ϖ
  obtain ⟨W, w247127, w187560⟩ := w793776 (w821735 (-ν) ϖ) (w087733 u1)
  have w850106 : H.w857491 ν ϖ * W = A.subtype.mapMatrix (u * v) * H.w857491 ν ϖ := by
    rw [← mul_one W, ← mul_eq_one_comm.1 pi, ← mul_assoc W, ← w187560, ← mul_assoc, ← mul_assoc, pi, one_mul]
  obtain ⟨a, a1, a2, z, w617143, w020316⟩ := w249322 γ nd hs σ w247127
  obtain ⟨M, p1, p2⟩ := w378753 (P := fun z => ∃ M : w427199 n A, (residue A).mapMatrix M = 1 ∧
    H.w857491 ν ϖ * z = A.subtype.mapMatrix M * H.w857491 ν ϖ) ⟨1, map_one _, by rw [map_one, one_mul, mul_one]⟩
    (fun i _ q b r => ⟨x H i ⟨_, mul_mem (w910959 hϖ q.2.le) r⟩, by
      rw [w124579 _ γ'.two, (residue_eq_zero_iff _).2 (nu q.2 r rfl), v757584], by rw [w124579 _ γ'.two, w382173]; rfl⟩)
    (fun _ _ ⟨M, p, q⟩ ⟨M', p', q'⟩ => ⟨M * M', by rw [map_mul, p, p', one_mul], by
      rw [← mul_assoc, q, mul_assoc, q', map_mul, mul_assoc]⟩) w617143
  have e1 : F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) = A.subtype.mapMatrix (u * v * M) := by
    rw [← mul_one (F H s _), ← pi, ← mul_assoc, ← w770310, w020316, ← mul_assoc, w850106, mul_assoc _ _ z, p2, map_mul _ _ M, mul_assoc, mul_assoc, pi,
      mul_one]
  have a3 := w545267 γ γ'.tow161820 nd hs (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) (fun i q => by simp only [a1 i q, mul_zero])
    fun i j => by rw [e1]; exact ((u * v * M) i j).2
  have e2 : F H s (fun i => (⟨_, a3 i⟩ : A)) = u * v * M := v748150 (by rw [w945853 _ γ'.two]; exact e1)
  have w694113 := congrArg (residue A).mapMatrix e2
  rw [w945853 _ γ'.two, map_mul, map_mul, v0, p1, mul_one, mul_one] at w694113
  refine ⟨a, a1, a2, a3, fun i q => ?_, (w007812.v712382 (by simp only [map_mul, mul_assoc])).trans (h1.trans (w007812.symm ⟨z, w828747 w617143, ?_⟩ γ))⟩
  · have := w269440 ((residue_eq_zero_iff _).1 (w580256 (γ'.map (residue A)).tow161820 nd hs (fun j r => by
      rw [show (⟨_, a3 j⟩ : A) = 0 from Subtype.ext (by simp [a1 j r]), map_zero])
      (w694113 ▸ w466153 (w785547 _ γ'.two hu) fun _ _ c => c.1) q))
    rwa [_root_.zpow_add, Units.val_mul, mul_assoc]
  · rw [w020316, ← mul_assoc, w850106]
theorem w156161 (γ : w161820 H R) : (g * ·) '' (G H Λ A : Set (w427199 n R)) = (g' * ·) '' G H Λ A ↔ w007812 H Λ A g g' :=
  ⟨fun h => let ⟨k, p, q⟩ := h.le ⟨1, one_mem _, mul_one g⟩; ⟨k, p, q.symm⟩, fun h => Set.ext fun _ =>
    ⟨fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := w007812.trans ⟨k, p, q.symm⟩ h; ⟨k', p', q'.symm⟩,
      fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := w007812.trans ⟨k, p, q.symm⟩ (h.symm γ); ⟨k', p', q'.symm⟩⟩⟩

def w744272 : Prop := v783589 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), v886995 O ϖ → v364617 c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (w427199 _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.w857491 ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ q * m ≤ (q + c) * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
theorem w646694 (w641148 : w710439) : w744272 := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := w948242 w641148 σ
  refine ⟨c + n ^ n * n + 1, by omega, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.v791575
  have γ := (γ'.map O.toSubring.subtype).tow161820
  obtain ⟨ρ, τ⟩ := v762676 O.toSubring
  obtain ⟨s, nd, -, hs⟩ := w566256 (H := H) (v836415 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.v302180 (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, w302158⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [w302158]
  have w321856 : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let w720778 : (Fin n → ℕ) → Type := fun e => ∀ i, w765278 O ϖ ρ (e i)
  have w010438 : ∀ e, Nat.card (w720778 e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [w506784 d τ, hq]
  haveI w953869 : ∀ e, Finite (w720778 e) := fun e => Nat.finite_of_card_ne_zero (by rw [w010438]; positivity)
  let cs : w427199 n K → Set (w427199 n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let w652736 : w720778 e → Set (w427199 n K) := fun ξ => cs (H.w857491 ν ϖ * F H s fun i => (ξ i).1)
  let ψ : w720778 e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, w720778 (e - Pi.single p.2.1 1)) → Set (w427199 n K) := Sum.elim w652736 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.w857491 ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (w427199 n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.w857491 ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := w036939 γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.v382616 r1 r2 ν p
    obtain ⟨a, a1, a2, a3, w560602, w531508⟩ := γ'.v022429 (w145921 d).mem (w145921 d).v885041 (w145921 d).v964276 (b Λ) τ nd hs hu hy
    have w142267 : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← w321856 (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, w674330, w399631, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, w142267 i⟩, trivial, ((w156161 γ).2 w531508).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 w674330⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((w156161 γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← w321856 (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 w674330); have := w674330.2; omega)]
        exact w560602 i w399631
      · rw [Pi.single_eq_of_ne z]; exact w142267 j
    · rw [map_mul, mul_assoc]; exact w531508.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : w720778 e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => w692628 τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← w010438, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn w652736 (fun ξ _ => hS ▸ ⟨_, w255173 (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      w808477 (w123341 ((hs i).1 p)) ((hs i).1 p).1 (by rw [w321856 (e1 i p)]; exact (ξ i).2.2), congrArg cs (w770310 _ _ _ _)⟩) (fun ξ _ w005195 _ f => ?_) fin
    have := ((w156161 γ).1 f).mul (H.w857491 (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (w082909 ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (w779880 γ nd hs τ γ'.tow161820 (z0 w005195) (z0 ξ) (fun i => (w005195 i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, w010438] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (w720778 (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [w010438, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem w203253 (h : w744272) : w008321 := fun n l H σ => by
  obtain ⟨c, -, h⟩ := h n l H σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ q d ⟨b, w747348, w583709⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, w042049⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem w747348 (natCast_mem _ _), by
    rw [← w583709, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (w042049.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end w581521.w476069.v011509
