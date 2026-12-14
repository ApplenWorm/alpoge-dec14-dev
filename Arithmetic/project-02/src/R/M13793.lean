import Mathlib

namespace w947660

open IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

noncomputable def w770989 (I : Ideal R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ n})

theorem w620079 (I : Ideal R) (n : ℕ) :
    (n : ℕ∞) ≤ w770989 I ↔ I ≤ IsLocalRing.maximalIdeal R ^ n := by
  have w799057 : w770989 I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hI
    rw [w799057] at h
    have hn : n ≠ 0 := by
      rintro rfl
      apply hI
      rw [pow_zero, Ideal.one_eq_top]
      exact le_top
    have hsup : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k})
        ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro x ⟨k, hk, rfl⟩
      have hk' : I ≤ IsLocalRing.maximalIdeal R ^ k := hk
      have w999132 : k < n := by
        by_contra w999132
        push Not at w999132
        exact hI (le_trans hk' (Ideal.pow_le_pow_right w999132))
      have w053627 : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast w053627
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [w799057]
    exact le_sSup ⟨n, h, rfl⟩

theorem w193777 (I : Ideal R) :
    w770989 I = ⊤ ↔ ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n := by
  constructor
  · intro h n
    rw [← w620079, h]
    exact le_top
  · intro h
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    exact (w620079 I n).mpr (h n)

theorem w452168 (I : Ideal R) :
    1 ≤ w770989 I ↔ I ≤ IsLocalRing.maximalIdeal R := by
  have h := w620079 I 1
  rw [Nat.cast_one, pow_one] at h
  exact h

theorem w813520 (I : Ideal R) :
    1 ≤ w770989 I ↔ I ≠ ⊤ := by
  rw [w452168]
  constructor
  · intro h hI
    rw [hI] at h
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp h)
  · intro h
    exact IsLocalRing.le_maximalIdeal h

theorem w350524 (I : Ideal R) :
    w770989 I = 0 ↔ ¬ I ≤ IsLocalRing.maximalIdeal R := by
  rw [← w452168, not_le, Order.lt_one_iff]

theorem w358977 : w770989 (⊤ : Ideal R) = 0 := by
  by_contra h
  have h1 : (1 : ℕ∞) ≤ w770989 (⊤ : Ideal R) := by
    rw [Order.one_le_iff_ne_zero]
    exact h
  rw [w813520] at h1
  exact h1 rfl

theorem w501521 : w770989 (⊥ : Ideal R) = ⊤ := by
  rw [w193777]
  intro n
  exact bot_le

theorem w188538 [IsNoetherianRing R] (I : Ideal R) :
    w770989 I = ⊤ ↔ I = ⊥ := by
  rw [w193777]
  constructor
  · intro h
    have hle : I ≤ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n := le_iInf h
    have hbot : (⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    rw [hbot] at hle
    exact le_bot_iff.mp hle
  · rintro rfl n
    exact bot_le

theorem w982853 [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    w770989 I ≠ ⊤ := by
  intro h
  rw [w193777] at h
  have key : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (I := IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hle : I ≤ ⊥ := by
    rw [← key]
    exact le_iInf h
  exact hI (le_bot_iff.mp hle)

theorem w286493 [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, w770989 I = (n : ℕ∞) := by
  have hbot : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ := by
    apply Ideal.iInf_pow_eq_bot_of_isLocalRing
    exact (maximalIdeal.isMaximal R).ne_top
  have w713276 : w770989 I ≠ ⊤ := by
    intro htop
    rw [w193777] at htop
    have hle : I ≤ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := le_iInf htop
    rw [hbot, le_bot_iff] at hle
    exact hI hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp w713276
  exact ⟨n, hn.symm⟩

theorem w094938 {I J : Ideal R} (h : I ≤ J) : w770989 J ≤ w770989 I := by
  have hI : w770989 I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  have w513829 : w770989 J
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | J ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  rw [hI, w513829]
  apply sSup_le
  rintro x ⟨n, hn, rfl⟩
  have hn' : I ≤ IsLocalRing.maximalIdeal R ^ n := le_trans h hn
  exact le_sSup ⟨n, hn', rfl⟩

theorem w532082 : Antitone (fun I : Ideal R => w770989 I) := by
  intro I J h
  exact w094938 h

theorem w542774 (I J : Ideal R) :
    w770989 (I ⊔ J) = min (w770989 I) (w770989 J) := by
  apply le_antisymm
  · exact le_min (w094938 (le_sup_left : I ≤ I ⊔ J))
      (w094938 (le_sup_right : J ≤ I ⊔ J))
  · apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    rw [le_min_iff] at hn
    rw [w620079]
    exact sup_le ((w620079 I n).mp hn.1) ((w620079 J n).mp hn.2)

private theorem w081003 {a b c : ℕ∞}
    (h : ∀ m n : ℕ, (m : ℕ∞) ≤ a → (n : ℕ∞) ≤ b → ((m + n : ℕ) : ℕ∞) ≤ c) : a + b ≤ c := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hc : c = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      have hn := h n 0 le_top (by simp)
      simpa using hn
    rw [hc]
    exact le_top
  rcases eq_or_ne b ⊤ with rfl | hb
  · have hc : c = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      have hn := h 0 n (by simp) le_top
      simpa using hn
    rw [hc]
    exact le_top
  lift a to ℕ using ha
  lift b to ℕ using hb
  have hab := h a b le_rfl le_rfl
  simpa using hab

theorem w639834 (I J : Ideal R) :
    w770989 I + w770989 J ≤ w770989 (I * J) := by
  refine w081003 (fun m n hm hn => ?_)
  rw [w620079] at hm hn ⊢
  rw [pow_add]
  exact Ideal.mul_mono hm hn

theorem w834417 (I : Ideal R) (c : ℕ) :
    (c : ℕ∞) * w770989 I ≤ w770989 (I ^ c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.cast_zero, zero_mul]
    exact zero_le
  · have hc1 : 1 ≤ c := hc
    rcases eq_or_ne (w770989 I) ⊤ with hI | hI
    · have w293986 : ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n :=
        (w193777 I).mp hI
      have htop : w770989 (I ^ c) = ⊤ := by
        rw [w193777]
        intro n
        have h1 : I ^ c ≤ I ^ 1 := Ideal.pow_le_pow_right hc1
        rw [pow_one] at h1
        exact le_trans h1 (w293986 n)
      rw [htop]
      exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hI
      have w379928 : I ≤ IsLocalRing.maximalIdeal R ^ k := (w620079 I k).mp hk.le
      rw [← hk, ← Nat.cast_mul, w620079]
      calc I ^ c ≤ (IsLocalRing.maximalIdeal R ^ k) ^ c :=
            Ideal.pow_right_mono w379928 c
        _ = IsLocalRing.maximalIdeal R ^ (c * k) := by rw [← pow_mul, mul_comm k c]

private theorem w556099 (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (n : ℕ) :
    ((IsLocalRing.maximalIdeal R) ^ n).map f ≤ (IsLocalRing.maximalIdeal S) ^ n := by
  induction n with
  | zero =>
      have hS : (IsLocalRing.maximalIdeal S) ^ 0 = (⊤ : Ideal S) := by
        rw [pow_zero, Ideal.one_eq_top]
      rw [hS]
      exact le_top
  | succ n ih =>
      rw [pow_succ, pow_succ, Ideal.map_mul]
      exact Ideal.mul_mono ih hf

theorem w695341 (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (I : Ideal R) :
    w770989 I ≤ w770989 (I.map f) := by
  refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
  rw [w620079] at hn ⊢
  exact le_trans (Ideal.map_mono hn) (w556099 f hf n)

noncomputable def w095171 (x : R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ n})

theorem w322495 (x : R) (n : ℕ) :
    (n : ℕ∞) ≤ w095171 x ↔ x ∈ IsLocalRing.maximalIdeal R ^ n := by
  have w799057 : w095171 x
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hx
    rw [w799057] at h
    have hn : n ≠ 0 := by
      rintro rfl
      apply hx
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hsup : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k})
        ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro y ⟨k, hk, rfl⟩
      have hk' : x ∈ IsLocalRing.maximalIdeal R ^ k := hk
      have w999132 : k < n := by
        by_contra w999132
        push Not at w999132
        exact hx ((Ideal.pow_le_pow_right w999132) hk')
      have w053627 : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast w053627
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [w799057]
    exact le_sSup ⟨n, h, rfl⟩

theorem w792660 : w095171 (0 : R) = ⊤ := by
  have w799057 : w095171 (0 : R)
      = sSup ((fun n : ℕ => (n : ℕ∞)) ''
        {n : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ n}) := rfl
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  have hmem : n ∈ {k : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ k} := by
    simp only [Set.mem_ofPred_eq]
    exact Submodule.zero_mem _
  rw [w799057]
  exact le_sSup ⟨n, hmem, rfl⟩

theorem w980082 : w095171 (1 : R) = 0 := by
  have h := w322495 (1 : R) 1
  rw [Nat.cast_one, pow_one] at h
  have hx : (1 : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one (IsLocalRing.maximalIdeal R)).mpr hmem)
  have hnot : ¬ ((1 : ℕ∞) ≤ w095171 (1 : R)) := fun hle => hx (h.mp hle)
  exact Order.lt_one_iff.mp (not_le.mp hnot)

theorem w114913 (I : Ideal R) :
    w770989 I = ⨅ x : I, w095171 (x : R) := by
  apply le_antisymm
  · refine le_iInf (fun x => ?_)
    refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [w620079] at hn
    rw [w322495]
    exact hn x.2
  · refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [w620079]
    intro y hy
    have h : (n : ℕ∞) ≤ w095171 ((⟨y, hy⟩ : I) : R) :=
      hn.trans (iInf_le (fun x : I => w095171 (x : R)) ⟨y, hy⟩)
    exact (w322495 y n).mp h

end w947660
