import P.M80580
import P.M19514
import Q.M43683

section

noncomputable section
namespace w439130.w966260.w738162.w442344
open MvPolynomial w548559 w439130.w966260.v052606 w439130.w966260.v052606.w008858

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def w996479 (i : Fin s) : WittVector p (MvPolynomial (w650207 s m) L) :=
  v821038 p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def w895692 : WittVector p (MvPolynomial (w650207 s m) L) :=
  v821038 p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def w617463 (i₀ : Fin s) (e' : ℕ) (w368920 : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (w650207 s m) L :=
  if v.1 = i₀ then (w895692 p L * w996479 p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (w996479 p L v.1 * (w996479 p L i₀ ^ e') ^ (p ^ m - w368920 v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def w245619 (w : σ → ℕ) : w560912 (MvPolynomial σ R) where
  F r := w384247 w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ w384247 w (2 * 0)
    rw [mul_zero]
    exact (w883223 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ w384247 w (2 * (x + y))
    rw [mul_add]
    exact (w883223 (R := R) w).mul ha hb

theorem w480562 (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (w245619 (R := R) w).F r ↔ P ∈ w384247 w (2 * r) := Iff.rfl

theorem w550736 (w : σ → ℕ) : Monotone (w245619 (R := R) w).F := fun _ _ h =>
  w767254 (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem w853733 (i : Fin s) :
    w790130 (w245619 (R := L) (w112940 p (s := s) (m := m))) 0 m (w996479 p L i) := by
  intro j hj
  rw [w480562]
  rcases j with _ | j
  · simp only [w996479, v821038, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one,
        mul_zero]
    exact (w883223 (R := L) _).one
  · simp only [w996479, v821038, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine w767254 _ ?_ ((w883223 _).mul
      (w797579 (w883223 _) (w816979 _ (Sum.inr i)) _) (w816979 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [w112940, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem w763250 : w265716 (w883223 (R := L) (w112940 p (s := s) (m := m))) 1 m (w895692 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [w895692, v821038, WittVector.coeff_mk]
    refine w767254 _ (le_of_eq ?_) (w816979 _ _)
    simp [w112940]
  · simp only [w895692, v821038, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine w767254 _ (le_of_eq ?_) (w816979 _ _)
    simp [w112940]

theorem w751131 [CharP (MvPolynomial (w650207 s m) L) p] (i₀ : Fin s) (e' : ℕ) (w368920 : Fin s → ℕ)
    (v : Fin s × Fin m) :
    w617463 p L i₀ e' w368920 v ∈ w384247 (w112940 p (s := s) (m := m)) ((3 * w944057 p v : ℕ) : ℤ) := by
  have w304552 := w550736 (R := L) (w112940 p (s := s) (m := m))
  have hε : w790130 (w245619 (R := L) (w112940 p (s := s) (m := m))) 0 m (w996479 p L i₀ ^ e') :=
    w790130.pow w304552 (w853733 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have w573381 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold w617463
  split_ifs with h
  · have w360091 : w265716 (w883223 (R := L) (w112940 p (s := s) (m := m)))
        ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (w996479 p L i₀ ^ e') := by
      intro j hj
      have h1 := w790130.toI w304552 (fun j' hj' => hε j' (hj'.trans hk) :
        w790130 (w245619 (R := L) (w112940 p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [w480562] at h1
      refine w767254 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : w265716 (w883223 (R := L) (w112940 p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1)
        (w895692 p L) :=
      fun j hj => w763250 p L j (hj.trans hk)
    refine w767254 _ ?_ (w265716.mul hu w360091 ((v.2 : ℕ) + 1) le_rfl)
    simp only [w944057]
    push_cast
    nlinarith [mul_nonneg w573381 hq]
  · have h1 := w790130.mul w304552 (w853733 p L v.1) (w790130.pow w304552 hε (p ^ m - w368920 v.1))
        ((v.2 : ℕ) + 1) hk
    rw [w480562] at h1
    refine w767254 _ ?_ h1
    simp only [w944057]
    push_cast
    nlinarith [mul_nonneg w573381 hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem w963829 (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have w527694 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ w527694.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem w454411 {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (w125640 p i₀) b ≤ Finsupp.weight (w944057 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold w125640 w944057
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem w229487 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * w944057 p v) b = 3 * Finsupp.weight (w944057 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem w759052 {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ w384247 w x) : map g P ∈ w384247 w x :=
  (w367075 w).2 fun b hb => (w367075 w).1 h b (support_map_subset g P hb)

theorem w584637 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem w322721 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (v821038 p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [v821038, h0]
  · simp only [v821038, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end w439130.w966260.w738162.w442344

open MvPolynomial w548559 w439130.w966260.v052606 w439130.w966260.v052606.w008858 w439130.w966260.w738162.w442344 in
theorem w439130.w966260.w738162.w726493 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w439130.w966260.w738162.w729504 p K := by
  intro p _ K _ _
  unfold w439130.w966260.w738162.w729504 w439130.w966260.w738162.w442344 w439130.w966260.w738162.w735239
  intro w003307 w725063 R _ _ s m W V q hqV hqW e i₀ N he w419551
  obtain ⟨hc1, w009678, hc3⟩ := w439130.w966260.v052606.w193775 p K s m R e i₀ q
  have w082384 : w821299 (w944057 p) W (w537215 p R m e i₀ q) := hc1 W hqW
  have w776453 : w821299 (w125640 p i₀) (min N W) (w537215 p R m e i₀ q) := fun b hb =>
    le_min (w419551 b hb) ((w454411 p i₀ b).trans (w082384 b hb))
  obtain ⟨w368920, het⟩ : ∃ w368920 : Fin s → ℕ, ∀ i, w368920 i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', w681963⟩ := w963829 p m (e i₀) he
  rw [← het] at w681963
  haveI : CharP (MvPolynomial (w650207 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (w650207 s m) R,
      ∀ v, G v = map (algebraMap K R) (w617463 p K i₀ e' w368920 v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (w537215 p R m e i₀ q).support, C ((w537215 p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : w650207 s m) ^ (min N W - Finsupp.weight (w125640 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have w220495 : C ((w537215 p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : w650207 s m) ^ (min N W - Finsupp.weight (w125640 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((w537215 p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : w650207 s m) ^ (min N W - Finsupp.weight (w125640 p i₀) b) *
            ∏ v ∈ b.support, w617463 p K i₀ e' w368920 v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [w220495, coeff_C_mul, coeff_map, mul_comm ((w537215 p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (w009678 V hqV b)
  · rw [← w134677]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have w723505 : ∀ v, G v ∈ w384247 (w112940 p (s := s) (m := m)) ((3 * w944057 p v : ℕ) : ℤ) :=
        fun v => by
      rw [hG]
      exact w759052 (algebraMap K R) _ (w751131 p K i₀ e' w368920 v)
    have w728137 := w756350 (fun v => 3 * w944057 p v) (w112940 p (s := s) (m := m)) G w723505 b
    have hX := w797579 (w883223 (R := R) (w112940 p (s := s) (m := m)))
      (w816979 (R := R) (w112940 p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (w125640 p i₀) b)
    have h := (w883223 (R := R) _).mul ((w883223 (R := R) _).mul
      (w734590 (w112940 p (s := s) (m := m)) ((w537215 p R m e i₀ q).coeff b)) hX) w728137
    refine w767254 _ ?_ h
    have h2 := w082384 b hb
    have h3 : min N W - Finsupp.weight (w125640 p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : w112940 p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [w112940]
    rw [w229487 p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have w038255 : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have w527694 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, w368920 i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) w527694
      have h2 := Int.emod_nonneg (e i) w527694.ne'
      have h3 : ((w368920 i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (w650207 s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (w617962 p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have w143865 : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, w704070, pow_zero, pow_one, w038255]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [w867448.w114204, w143865, one_pow]
    have w416294 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [w704070, pow_zero, pow_one, mul_comm, ha]
    have w333658 : w617962 p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [w617962]
    have w000959 : WittVector.truncate (m + 1) (WittVector.map φ (w895692 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [w895692, w345637]
      refine w322721 p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [w617962]
      · rw [hφ]; simp [w617962]
    have w536135 : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (w996479 p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [w996479, w345637]
      refine w322721 p _ _ (n i) ?_ fun j => ?_
      · rw [w143865, map_one]
      · rw [hn, w704070, hφ]; simp [w617962]
    have w477122 : ∀ v : Fin s × Fin m, φ (w617463 p K i₀ e' w368920 v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - w368920 v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold w617463
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine w584637 p ?_ hk
        simp only [map_mul, map_pow, w000959, w536135]
      · rw [← WittVector.map_coeff]
        refine w584637 p ?_ hk
        simp only [map_mul, map_pow, w536135]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (w617463 p K i₀ e' w368920 v)
        else φ (w617463 p K i₀ e' w368920 v) := ⟨_, fun _ => rfl⟩
    have w405861 : ∀ v, eval₂ f.toRingHom (w617962 p u u' t) (G v) = φ (w617463 p K i₀ e' w368920 v) :=
        fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have w312585 : ∀ v, w617962 p (m := m) u u' t (Sum.inl (none, 0)) ^ w125640 p i₀ v * y v =
        eval₂ f.toRingHom (w617962 p u u' t) (G v) := fun v => by
      rw [w405861, w333658, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, w125640, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, w125640, if_neg h, pow_zero, one_mul]
    have hH := w725063 R A (Fin s × Fin m) (w650207 s m) f.toRingHom (w125640 p i₀) (min N W)
      (w537215 p R m e i₀ q) y G (w617962 p u u' t) (Sum.inl (none, 0)) w776453 w312585
    rw [w333658] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c)
        (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (v821038 p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine w322721 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, w416294, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, w477122, if_pos rfl, mul_assoc, w704070]
    have w021286 : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (v821038 p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - w368920 i')) := fun i' hi' => by
      refine w322721 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, w143865, w867448.w114204, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', w477122, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((v821038 p 1 fun j' => y (i₀, j')) ^ w368920 i *
          (if i = i₀ then 1 else v821038 p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ w368920 i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((v821038 p 1 fun j' => y (i₀, j')) ^ w368920 i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ w368920 i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * w368920 i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul,
                  map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ w368920 i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [w867448.w282287 (w143865 i₀) (e' * w368920 i₀), w681963,
                  ← w867448.w282287 (w143865 i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = w368920 i + (p ^ m - w368920 i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1)
              ((v821038 p 1 fun j' => y (i₀, j')) ^ w368920 i * v821038 p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ w368920 i *
                (n i * (n i₀ ^ e') ^ (p ^ m - w368920 i))) := by
              simp only [map_mul, map_pow, hV0, w021286 i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ w368920 i * n i *
                (n i₀ ^ e') ^ (w368920 i + (p ^ m - w368920 i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1))
                  ((WittVector.teichmuller p a * u) ^ w368920 i * n i),
                w189424 hε0, mul_one]
    have hN := w003307 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [w704070, WittVector.mul_coeff_zero, w704070, w867448.w114204,
          w416294] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * w038255 i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [w704070, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ w368920 i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (w584637 p hT hk).symm
