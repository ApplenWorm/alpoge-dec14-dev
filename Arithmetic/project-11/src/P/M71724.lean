import P.M93603
import Q.M43683
import P.M22150

noncomputable section

namespace w403962.w759676

open MvPolynomial w548559 w357961.w560388.w846893

section Helpers

variable {p : ℕ} [Fact p.Prime]

private theorem w160744 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ}
    (x₀ : A) (y : Fin m → A) :
    WittVector.map g (w058437 p x₀ y) = w058437 p (g x₀) (fun j => g (y j)) := by
  ext (_ | j)
  · simp [w058437]
  · simp only [WittVector.map_coeff, w058437, WittVector.coeff_mk]
    split_ifs <;> simp

private theorem w948458 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1))) h

private theorem w753606 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A)
    (w : WittVector p A) (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff (j + 1)) :
    WittVector.truncate (m + 1) (w058437 p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun ⟨k, hk⟩ => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with _ | k
  · simp [w058437, h0]
  · simp [w058437, show k < m by omega, hy]

variable (p)

private theorem w666615 (m : ℕ) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have w527694 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ w527694.ne'),
      Int.isCoprime_iff_gcd_eq_one, Nat.cast_pow, Int.gcd_emod, ← Int.isCoprime_iff_gcd_eq_one]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.2 he).pow_left.symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul, Nat.cast_one]

variable (L : Type) [CommRing L] {s m : ℕ}

private def w435449 (i : Fin s) : WittVector p (MvPolynomial (w979338 s m) L) :=
  w058437 p 1 fun j : Fin m =>
    X (Sum.inr i) ^ p ^ (j + 1 : ℕ) * X (Sum.inl (some i, j.succ))

private def w989288 : WittVector p (MvPolynomial (w979338 s m) L) :=
  w058437 p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

private def w252018 (i₀ : Fin s) (e' : ℕ) (w368920 : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (w979338 s m) L :=
  if v.1 = i₀ then (w989288 p L * w435449 p L i₀ ^ e').coeff (v.2 + 1)
  else
    (w435449 p L v.1 * (w435449 p L i₀ ^ e') ^ (p ^ m - w368920 v.1)).coeff (v.2 + 1)

end Helpers

section Weights


variable {σ R : Type} [CommRing R]

private def w489379 (w : σ → ℕ) : w560912 (MvPolynomial σ R) where
  F r := w603586 w (2 * r)
  one := by
    rw [mul_zero]
    exact (w075054 (R := R) w).one
  mul {x y _ _} ha hb := by
    change _ ∈ w603586 w (2 * (x + y))
    rw [mul_add]
    exact (w075054 (R := R) w).mul ha hb

private theorem w133171 (w : σ → ℕ) :
    Monotone (w489379 (R := R) w).F := fun _ _ h =>
  w577907 (R := R) w (by omega)

private theorem w759052 {L : Type} [CommRing L] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ w603586 w x) : map g P ∈ w603586 w x :=
  (w168565 w).2 fun b hb => (w168565 w).1 h b (support_map_subset g P hb)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

omit [Fact p.Prime] in
private theorem w831249 (i : Fin s) :
    w790130 (w489379 (R := L) (w112940 p (s := s) (m := m))) 0 m
      (w435449 p L i) := by
  rintro (_ | j) hj
  · simp only [w435449, w058437, WittVector.coeff_mk]
    exact (w075054 (R := L) _).one
  · simp only [w435449, w058437, WittVector.coeff_mk, show j < m by omega,
      dite_true]
    refine w577907 _ ?_ ((w075054 _).mul
      (w403962.w797579 (w075054 _) (w035019 _ (Sum.inr i)) _) (w035019 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [w112940, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

omit [Fact p.Prime] in
private theorem w885986 :
    w265716 (w075054 (R := L) (w112940 p (s := s) (m := m))) 1 m (w989288 p L) := by
  rintro (_ | j) hj <;>
  · simp only [w989288, w058437, WittVector.coeff_mk]
    try simp only [show j < m by omega, dite_true]
    exact w577907 _ (le_of_eq (by simp [w112940])) (w035019 _ _)

private theorem w697558 [CharP (MvPolynomial (w979338 s m) L) p] (i₀ : Fin s) (e' : ℕ)
    (w368920 : Fin s → ℕ) (v : Fin s × Fin m) :
    w252018 p L i₀ e' w368920 v ∈
      w603586 (w112940 p (s := s) (m := m)) (3 * w087422 p v : ℕ) := by
  have hmono := w133171 (R := L) (w112940 p (s := s) (m := m))
  have hε := w790130.pow hmono (w831249 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have w573381 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold w252018
  split_ifs
  · have w360091 : w265716 (w075054 (R := L) (w112940 p (s := s) (m := m))) (2 * ((v.2 : ℕ) + 1))
        ((v.2 : ℕ) + 1) (w435449 p L i₀ ^ e') := fun j hj => by
      have h1 := w790130.toI hmono (fun j' hj' => hε j' (hj'.trans hk) :
        w790130 (w489379 (R := L) (w112940 p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1)
          _) j hj
      exact w577907 _ (le_of_eq (by push_cast; ring)) h1
    refine w577907 _ ?_ (w265716.mul
        (fun j hj => w885986 p L j (hj.trans hk)) w360091
      ((v.2 : ℕ) + 1) le_rfl)
    simp only [w087422]
    push_cast
    nlinarith [mul_nonneg w573381 hq]
  · have h1 := w790130.mul hmono (w831249 p L v.1)
      (w790130.pow hmono hε (p ^ m - w368920 v.1)) ((v.2 : ℕ) + 1) hk
    refine w577907 _ ?_ h1
    simp only [w087422]
    push_cast
    nlinarith [mul_nonneg w573381 hq]

end Weights

theorem w726493 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w729504 p K := by
  intro p _ K _ _ w003307 w725063 R _ _ s m W V q hqV hqW e i₀ N he w419551
  have w003287 := w506519.w145213 p K s m R e i₀ q
  have w082384 : w821299 (w087422 p) W (w193775 p R m e i₀ q) := w003287.1 W hqW
  have w160540 : ∀ b, (w193775 p R m e i₀ q).coeff b ∈ V := w003287.2.1 V hqV
  have w776453 : w821299 (w272743 p i₀) (min N W) (w193775 p R m e i₀ q) := fun b hb => by
    refine le_min (w419551 b hb) (le_trans ?_ (w082384 b hb))
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
    unfold w272743 w087422
    split_ifs
    exacts [Nat.le_mul_of_pos_left _ (Nat.succ_pos _), Nat.zero_le _]
  set w368920 : Fin s → ℕ := fun i => (e i % (p : ℤ) ^ m).toNat with het
  obtain ⟨e', w681963⟩ := w666615 p m he
  have : CharP (MvPolynomial (w979338 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  set G : Fin s × Fin m → MvPolynomial (w979338 s m) R :=
    fun v => map (algebraMap K R) (w252018 p K i₀ e' w368920 v) with hG
  refine ⟨∑ b ∈ (w193775 p R m e i₀ q).support, C ((w193775 p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : w979338 s m) ^ (min N W - Finsupp.weight (w272743 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, fun a => ?_, ?_, ?_⟩
  ·
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have w220495 : C ((w193775 p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : w979338 s m) ^ (min N W - Finsupp.weight (w272743 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((w193775 p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0)) ^ (min N W - Finsupp.weight (w272743 p i₀) b) *
            ∏ v ∈ b.support, w252018 p K i₀ e' w368920 v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [w220495, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (w160540 b)
  ·
    rw [← w200735]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have w728137 := w410214 (fun v => 3 * w087422 p v) (w112940 p) G
      (fun v => w759052 _ _ (w697558 p K i₀ e' w368920 v)) b
    have hX := w403962.w797579 (w075054 (R := R) (w112940 p))
      (w035019 (R := R) (w112940 p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (w272743 p i₀) b)
    refine w577907 _ ?_ ((w075054 _).mul ((w075054 _).mul
      (w582920 _ ((w193775 p R m e i₀ q).coeff b)) hX) w728137)
    have h2 := w082384 b hb
    have h3 : min N W - Finsupp.weight (w272743 p i₀) b ≤ W :=
      (Nat.sub_le _ _).trans (min_le_right _ _)
    have hw : Finsupp.weight (fun v => 3 * w087422 p v) b =
        3 * Finsupp.weight (w087422 p) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hw, show w112940 p (Sum.inl (none, 0) : w979338 s m) = 1 by simp [w112940]]
    push_cast
    omega
  ·
    intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have w038255 : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have w527694 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, w368920 i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) w527694
      have h2 := Int.emod_nonneg (e i) w527694.ne'
      zify [h2]
      simpa [het, Int.toNat_of_nonneg h2] using h1
    set φ : MvPolynomial (w979338 s m) K →+* A :=
      eval₂Hom (f.toRingHom.comp (algebraMap K R)) (w398704 p u u' t) with hφ
    set n : Fin s → WittVector p A := fun i => WittVector.teichmuller p (t i) * u' i with hn
    have w143865 : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, w704070, pow_zero, pow_one, w038255]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [w867448.w114204, w143865, one_pow]
    have w416294 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [w704070, pow_zero, pow_one, mul_comm, ha]
    have w333658 : w398704 p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [w398704]
    have w000959 : WittVector.truncate (m + 1) (WittVector.map φ (w989288 p K)) =
        WittVector.truncate (m + 1) u := by
      simp only [w989288, w160744]
      exact w753606 _ _ u (by simp [hφ, w398704]) fun j => by
        simp [hφ, w398704]
    have w536135 : ∀ i, WittVector.truncate (m + 1)
        (WittVector.map φ (w435449 p K i)) = WittVector.truncate (m + 1) (n i) :=
      fun i => by
      simp only [w435449, w160744]
      refine w753606 _ _ (n i) (by rw [w143865, map_one]) fun j => ?_
      rw [hn, w704070]
      simp [hφ, w398704]
    have w477122 : ∀ v : Fin s × Fin m, φ (w252018 p K i₀ e' w368920 v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff (v.2 + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - w368920 v.1)).coeff (v.2 + 1) := fun v => by
      unfold w252018
      split_ifs <;>
      · rw [← WittVector.map_coeff]
        refine w948458 ?_ v.2.isLt
        simp only [map_mul, map_pow, w000959, w536135]
    set y : Fin s × Fin m → A := fun v =>
      if v.1 = i₀ then a ^ p ^ (v.2 + 1 : ℕ) * φ (w252018 p K i₀ e' w368920 v)
      else φ (w252018 p K i₀ e' w368920 v) with hy
    have w312585 : ∀ v, w398704 p (m := m) u u' t (Sum.inl (none, 0)) ^ w272743 p i₀ v * y v =
        eval₂ f.toRingHom (w398704 p u u' t) (G v) := fun v => by
      simp only [hG, hy, w333658, eval₂_map]
      by_cases h : v.1 = i₀
      · simp only [h, ↓reduceIte, w272743, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
        rfl
      · simp only [h, ↓reduceIte, w272743, pow_zero, one_mul]
        rfl
    have hH := w725063 R A (Fin s × Fin m) (w979338 s m) f.toRingHom (w272743 p i₀) (min N W)
      (w193775 p R m e i₀ q) y G (w398704 p u u' t) (Sum.inl (none, 0)) w776453 w312585
    rw [w333658] at hH
    have w497350 : eval₂ f.toRingHom y (w193775 p R m e i₀ q) = _ :=
      w003287.2.2 A f.toRingHom y
    rw [← hH, w497350]
    congr 2
    funext ⟨i, j⟩
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (w058437 p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine w753606 _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, w416294, hε0, one_mul]
      · simp only [hy, w477122, ↓reduceIte, mul_assoc, w704070]
    have w021286 : ∀ i' ≠ i₀,
        WittVector.truncate (m + 1) (w058437 p 1 fun j' => y (i', j')) =
          WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - w368920 i')) := fun i' hi' => by
      refine w753606 _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, w143865, w867448.w114204, hε0, one_pow, one_mul]
      · simp only [hy, w477122, hi', ↓reduceIte]
    have hT : WittVector.truncate (m + 1) ((w058437 p 1 fun j' => y (i₀, j')) ^ w368920 i *
          (if i = i₀ then 1 else w058437 p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ w368920 i * n i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one]
        rw [map_pow, hV0, ← map_pow, mul_pow, ← pow_mul, map_mul,
          map_mul, w867448.w282287 (w143865 i) (e' * w368920 i), w681963,
          ← w867448.w282287 (w143865 i) 1, pow_one]
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, hV0, w021286 i hi, ← map_pow, ← map_mul]
        calc WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ w368920 i *
              (n i * (n i₀ ^ e') ^ (p ^ m - w368920 i)))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ w368920 i * n i *
                (n i₀ ^ e') ^ p ^ m) := by
              conv_rhs => rw [← Nat.add_sub_cancel' (hlt i).le, pow_add]
              ring
          _ = _ := by rw [map_mul _ (_ * n i), w189424 hε0, mul_one]
    have hN := w003307 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [w704070, WittVector.mul_coeff_zero, w704070, w867448.w114204, w416294]
        at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
        rw [← h0, mul_comm, hx i]
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * w038255 i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [w704070, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ w368920 i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN _ hk, hct]
      _ = _ := (w948458 hT hk).symm

end w403962.w759676
