module

public import P.M78254

@[expose] public section

namespace w387988

open WeierstrassCurve

private theorem w502158 {G M : Type} [AddCommGroup G] [CommMonoid M] (f : G → M)
    {p k : ℕ} (hp : p.Prime) (s : Finset G) (hs : ∀ T, T ∈ s ↔ addOrderOf T = p) (hk : 0 < k)
    (hkp : k < p) : ∏ T ∈ s, f (k • T) = ∏ T ∈ s, f T := by
  have hcop : k.Coprime p := (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hk hkp)).symm
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have w455383 : m.Coprime p := Nat.coprime_of_mul_modEq_one k
    (by rw [Nat.ModEq, mul_comm, hm, Nat.mod_eq_of_lt hp.one_lt])
  have hmem : ∀ n : ℕ, n.Coprime p → ∀ T ∈ s, n • T ∈ s := fun n hn T hT => by
    rw [hs] at hT ⊢
    rw [(hT ▸ hn.symm : (addOrderOf T).Coprime n).addOrderOf_nsmul, hT]
  have hinv : ∀ a b : ℕ, a * b % p = 1 → ∀ T ∈ s, a • b • T = T := fun a b hab T hT => by
    rw [smul_smul, ← mod_addOrderOf_nsmul, (hs T).1 hT, hab, one_smul]
  refine Finset.prod_nbij' (k • ·) (m • ·) (hmem k hcop) (hmem m w455383) ?_ ?_ fun _ _ => rfl
  · exact hinv m k (by rw [mul_comm]; exact hm)
  · exact hinv k m hm

theorem w489599 : w669465 := by
  classical
  rintro ⟨C, hC⟩ w537724
  refine ⟨C, fun W p hΔ hp hp3 => ⟨fun T hT => hC W p T hΔ hp hp3 hT, ?_⟩⟩
  obtain ⟨s, hs, hcard, w728137⟩ := w537724 W p hΔ hp hp3
  refine ⟨s, hs, hcard, ?_⟩
  rw [Finset.prod_pow] at w728137
  set P := ∏ T ∈ s, w526547 W (T.xRep 0)
  have hmul : ∏ T ∈ s, ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0) = P ^ (p - 1) := by
    rw [Finset.prod_comm, Finset.prod_congr rfl fun k hk => w502158
      (fun T => w526547 W (T.xRep 0)) hp s hs (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2,
      Finset.prod_const, Nat.card_Ico]
  simp only [w546650]
  rw [Finset.prod_div_distrib, Finset.prod_pow, hmul, Finset.prod_const, hcard, ← mul_div_assoc,
    div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hΔ)), ← pow_mul W.Δ,
    mul_comm (p - 1), pow_mul W.Δ, ← w728137]
  ring

end w387988
