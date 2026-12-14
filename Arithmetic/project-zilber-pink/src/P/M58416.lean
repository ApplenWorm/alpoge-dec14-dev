import P.M30953
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509 IsLocalRing Polynomial
open w692049 (w555103)
open w380013 (w193074)
variable {n l : ℕ} {H : w555103 n l} {Λ : v574918 l} {ν : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : w193074 p ε K F)
variable (H) in
def w396367 (m : ℕ → Fin l → ℤ) (a : Fin n) : F[X] := ∏ i ∈ Finset.range ε, (X - C (w476996 E i).1) ^ (1 + H.wt a ⬝ᵥ m i).toNat
theorem w047497 (P : E.W[X]) : P.eval₂ (w990987 E) E.v ∈ E.O.toSubring := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((E.int _).2 (P.coeff i).2) (pow_mem (w145921 E.w630540.2.1).mem i)
variable {k ϱ w457498 : w427199 n F} {w : w189449 l} {m : ℕ → Fin l → ℤ} (e : ϱ * w457498 = 1) (hw : v174850 H w (w457498 * ϱ.map E.τ))
  (γ : w207723 H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (w041845 : ϱ = H.w857491 ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (w066881 : m ε = m 0) (w894543 : ∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1)
  (w258653 : ∀ a, H.wt a ∈ Λ → H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i = 0) (hp : 2 * ε < p)
include e hw γ hν hk w041845 m1 w066881 w894543 w258653 hp
theorem w646014 : ϱ.map C * diagonal (w396367 H E m) * w457498.map C ∈ w794519 (mapRingHom (w990987 E)).range := by
  have w881442 : ∀ i a, H.wt a ⬝ᵥ m i = -1 ∨ H.wt a ⬝ᵥ m i = 0 ∨ H.wt a ⬝ᵥ m i = 1 := fun i a => by
    have := abs_le.1 (w894543 i a)
    omega
  have cs : ∀ c ∈ (w990987 E).range, ∀ y, w391106 e y ∈ w794519 (w990987 E).range → w391106 e (c • y) ∈ w794519 (w990987 E).range := fun c a y b => by
    convert w003185 a b using 1
    show ϱ * _ * w457498 = c • (ϱ * _ * w457498)
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
  have N := w589173 ((w794519 (w990987 E).range).comap (w391106 e))
    (fun (s : Fin ε × Fin 2) a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (w476996 E s.1).1 else 0) (fun j => by
      convert (add_mem (cs _ (w282817 E (a := ∑ i ∈ Finset.range ε, (w476996 E i).1 ^ (j + 1)) (r := 0) (by
        simp only [map_sum, map_pow, w760074]
        exact w441310 (fun i => (w476996 E i).1 ^ (j + 1)) (by rw [w210747])) (by
          rw [zpow_zero, Units.val_one, mul_one]
          exact sum_mem fun i _ => pow_mem (mul_mem (pow_mem (w207709 E) i).1 (w145921 E.w630540.2.1).mem) _) (v994369 E)) 1
        (map_one (w391106 e) ▸ one_mem _)) (w135551 E e hw γ hν hk w041845 m1 w066881 j) : _ + _ ∈ (w794519 (w990987 E).range).comap (w391106 e)) using 1
      funext a
      simp only [Finset.sum_apply, Pi.pow_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_range, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rcases w881442 i a with h | h | h <;> simp [h]) fun N w314287 w966260 y h => by
    obtain ⟨c, hc⟩ := (w073250 E (N := N) (Nat.coprime_of_lt_prime w314287.ne' (by
      simp only [Fintype.card_prod, Fintype.card_fin] at w966260; omega) E.w630540.2.2.2.2.1).symm).exists_left_inv
    have := cs _ ⟨c, rfl⟩ _ h
    rwa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← map_natCast (w990987 E), ← map_mul,
      show (c * N : E.W) = 1 from hc, map_one, one_smul] at this
  obtain ⟨δ, d1, d2⟩ : ∃ δ : Fin n → ℕ, (∀ a, (δ a : ℤ) = ε - H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i) ∧ ∀ a j,
      (∏ s : Fin ε × Fin 2, (X - C fun a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (w476996 E s.1).1 else 0)).coeff (j + δ a) a =
        (w396367 H E m a).coeff j := by
    refine ⟨fun a => ∑ i ∈ Finset.range ε, (1 - H.wt a ⬝ᵥ m i).toNat, fun a => ?_, fun a j => ?_⟩
    · rw [Nat.cast_sum, dotProduct_sum, Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w894543 i a)).2)]
      simp
    refine (coeff_map (Pi.evalRingHom (fun _ => F) a) _).symm.trans (Eq.trans (congrArg (coeff · _) ?_) (coeff_X_pow_mul _ _ _))
    rw [w396367, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Polynomial.map_prod, Fintype.prod_prod_type,
      Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by rcases w881442 i a with h | h | h <;> simp [h, sq, mul_comm]
  refine w436783.2 fun a b => (lifts_iff_coeff_lifts _).2 fun j => ?_
  convert w436783.1 (N (j + δ a)) a b using 1
  show _ ↔ (ϱ * _ * w457498) a b ∈ Set.range (w990987 E)
  rw [Matrix.mul_apply, Matrix.mul_apply, finset_sum_coeff]
  refine iff_of_eq (congrArg (· ∈ _) (Finset.sum_congr rfl fun c _ => ?_))
  rw [mul_diagonal, mul_diagonal, map_apply, map_apply, coeff_mul_C, coeff_C_mul]
  obtain z | z := eq_or_ne (ϱ a c) 0
  · simp only [z, zero_mul]
  rw [← d2, show δ a = δ c from Int.natCast_inj.1 (by
    rw [d1, d1, sub_right_inj, ← sub_eq_zero, ← sub_dotProduct]
    exact (w844146.1 (by_contra fun f => z (w433694 (w041845 ▸ mul_mem (v011509.w202949 (w821735 _ _))
      (w515524 le_top (w393722 hk fun i a => w844146.2 ⟨a, w258653 i a⟩))) a c f))).2)]
theorem o097893 : ∃ t ∈ G H Λ (⊤ : Subring K), t.map E.ι = ϱ * w150603 H (v594492 E m) * w457498 ∧ ∃ k₀ ∈ G H Λ E.W.toSubring,
    t * k₀ * H.w857491 (-m 0) E.ϖ ∈ G H Λ E.W.toSubring ∧ ∃ y ∈ G H Λ E.O.toSubring, w775528 E.O.toSubring E.v y (k₀.map E.ι) ∧
      w457498 * y ∈ w681938 H F (w915899 (m 0)) := by
  have w561207 := (w983202 E γ).d.tow161820
  have w183223 : w207723 H E.W := γ
  have two := (w183223.map C).d.two
  have r1 : ϱ ∈ G H Λ ⊤ := w041845 ▸ mul_mem (v011509.w202949 (w821735 _ _)) (w515524 le_top hk)
  have r2 : w457498 ∈ G H Λ ⊤ := (w086024 w561207 r1).elim fun _ h => left_inv_eq_right_inv (mul_eq_one_comm.1 h.2) e ▸ h.1
  obtain ⟨t, ht⟩ := w807418 E (w553129 E e hw (f := fun v => (v157470 (v594492 E m) v).1) fun v => by
    rw [w434506, w434506, ← shift (fun i => (-w476996 E i) ^ (w v ⬝ᵥ m i)) (by rw [w066881, w210747])]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg, w760074, m1])
  replace ht : t.map E.ι = ϱ * w150603 H (v594492 E m) * w457498 := ht
  have t1 := w541907 (w763547 E γ) E.ι (ht ▸ mul_mem (mul_mem r1 (v011509.w202949 (w954821 _))) r2)
  obtain ⟨y, w223984, y2⟩ : ∃ y ∈ U H E.O.toSubring Λ, w457498 * y ∈ w681938 H F (w915899 (m 0)) := by
    obtain ⟨ρ, a, b, -⟩ := γ.d.w739279.refine (m 0)
    obtain ⟨u, u1, s, s1, k, w456038, rfl⟩ := (w443908 E γ).d.w451289 (fun i c _ => a i c) r2
    obtain ⟨k', w475049, w303567⟩ := w086024 w561207 w456038
    obtain ⟨y, w223984, s', s2, rfl⟩ := w274314 w475049
    obtain ⟨s'', w624511, w886459⟩ := v011509.w296321 s2
    refine ⟨y, w223984, ?_⟩
    rw [← mul_one y, ← w886459, ← mul_assoc y, mul_assoc, ← mul_assoc k, w303567, one_mul]
    exact (mul_mem (mul_mem (w561207.w387128 (fun i _ c => b i c.2) u1) (w424003 _ s1)) (w424003 _ w624511)).2
  obtain ⟨κ, w456038, rfl⟩ := w185369 (M := (U H ⊤ Λ).map ((eval₂RingHom (w990987 E) E.v.1).mapMatrix : w427199 n E.W[X] →+* w427199 n F))
    (fun i a b c d => by
      obtain ⟨P, rfl⟩ := ((E.iso c).2.2 d).2.2
      exact ⟨_, v011509.w676317 a b trivial, w124579 _ two i P⟩) w223984
  have w450000 := w147120 (E.W.subtype.comp (evalRingHom 0)) two (A' := E.W.toSubring) (fun a _ => (eval 0 a).2) (w599672 w456038)
  refine ⟨t, t1, ht, _, w450000, γ.d.int (mul_mem (mul_mem t1 (w515524 le_top w450000)) (v011509.w202949 (w821735 _ _))) fun a b => ?_, _, w599672 w223984,
    w436783.2 fun a b => ?_, y2⟩
  swap
  · convert w047497 E (κ a b).divX using 1
    have := congrArg (eval₂ (w990987 E) E.v.1) (X_mul_divX_add (κ a b))
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coeff_zero_eq_eval_zero] at this
    exact (Units.inv_mul_eq_iff_eq_mul _).2 (eq_sub_of_add_eq this).symm
  have ev : ∀ (c : F) (M : w427199 n F), (M.map C).map (evalRingHom c) = M := fun c M => Matrix.ext fun _ _ => eval_C
  have w269440 := w579066 ((w983202 E γ).map C).d.tow161820 (mul_mem (w147120 C w561207.two (fun _ _ => trivial) r2)
    (w599672 (w600969 (mapRingHom (w990987 E)) two w456038))) (w894543 0) (v := E.v.1) fun i j f => dvd_iff_isRoot.2 (by
      refine Eq.trans ?_ (y2 i j fun z => f.not_ge (by rw [← sub_nonneg, ← sub_dotProduct]; exact z))
      refine (w536605 (Matrix.map_mul (f := evalRingHom E.v.1)) i j).trans (w536605 (congrArg₂ _ (ev _ _) ?_) i j)
      exact Matrix.ext fun _ _ => eval_map _ _)
  obtain ⟨P, hP⟩ := w436783.1 (mul_mem (w646014 E e hw γ hν hk w041845 m1 w066881 w894543 w258653 hp)
    (w436783 (M := κ.map (mapRingHom (w990987 E))).2 fun i j => ⟨_, rfl⟩)) a b
  obtain ⟨c, hc⟩ := w833742 E (P := P) (j := (1 + H.wt b ⬝ᵥ m 0).toNat) (by
    rw [show P.map _ = _ from hP, mul_assoc, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => ?_
    rw [mul_diagonal, mul_assoc]
    refine Dvd.dvd.mul_left (dvd_trans ?_ (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 E.w630540.2.2.2.2.2)) (w269440 c b))) _
    rw [w061144, ← pow_add]
    exact pow_dvd_pow _ (by omega))
  have p0 : ∏ i ∈ Finset.range ε, -(w476996 E i).1 = -p := by
    simpa [eval_prod, E.w630540.2.2.2.2.2.ne'] using congrArg (eval 0) (w356599 E).symm
  have f : E.ι (P.eval 0).1 = -p * E.ι ((t * κ.map (E.W.subtype.comp (evalRingHom 0))) a b) := by
    refine (eval_zero_map (w990987 E) P).symm.trans ((congrArg (eval 0) hP).trans (w536605 (g := Matrix.map _ (evalRingHom 0))
      (g' := -(p : F) • Matrix.map _ E.ι) ?_ a b))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ev, ev, ht, diagonal_map (map_zero _), w150603,
      ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine congrArg₂ (fun d M => ϱ * diagonal d * w457498 * M) (funext fun i => ?_) (Matrix.ext fun _ _ => eval_zero_map _ _)
    rw [Pi.smul_apply, ← p0, w434506, w396367, map_prod, Units.coe_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, coe_evalRingHom, eval_sub, eval_X, eval_C, zero_sub, ← zpow_natCast,
      Int.toNat_of_nonneg (by have := abs_le.1 (w894543 j i); omega), Units.val_zpow_eq_zpow_val, Units.val_neg,
      zpow_one_add₀ (neg_ne_zero.2 (w476996 E j).ne_zero)]
  rw [← map_natCast E.ι, ← map_neg, ← map_mul, E.ι.injective.eq_iff, hc] at f
  replace f : (p : K) ^ (1 + H.wt b ⬝ᵥ m 0).toNat * c.1 = -(p : K) * _ := f
  rw [← E.w630540.2.2.1, ← zpow_natCast, Int.toNat_of_nonneg (by have := abs_le.1 (w894543 0 b); omega), zpow_one_add₀ E.ϖ.ne_zero, mul_assoc,
    neg_mul_comm, mul_right_inj' E.ϖ.ne_zero, ← neg_eq_iff_eq_neg] at f
  rw [w555103.w857491, mul_diagonal, ← f, dotProduct_neg, Units.val_zpow_eq_zpow_val, _root_.zpow_neg, neg_mul, mul_right_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ E.ϖ.ne_zero), one_mul]
  exact neg_mem c.2
end w581521.w476069.w413174
