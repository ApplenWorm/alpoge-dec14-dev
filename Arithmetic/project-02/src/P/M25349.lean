module
public import P.M46474

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w464983

theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w922060 {σ τ S : Type} [CommRing S] [Algebra k S] (f : τ → S) (g : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) : aeval f (aeval g p) = aeval (fun i => aeval f (g i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem w641975 {σ : Type} (J : Ideal (MvPolynomial (Fin (r + 1)) k)) (f : σ → MvPolynomial (Fin (r + 1)) k)
    (p : MvPolynomial σ k) : Ideal.Quotient.mk J (aeval f p) = aeval (fun i => Ideal.Quotient.mk J (f i)) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, comp_aeval]

theorem w935297 {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : ∀ j, aeval x (ρ j) = 0) {p q : MvPolynomial (Fin (r + 1)) k} (h : p - q ∈ Ideal.span (Set.range ρ)) :
    aeval x p = aeval x q := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.2 (hx j)
  have := RingHom.mem_ker.1 (hle h)
  rwa [map_sub, sub_eq_zero] at this

theorem w624408 {σ : Type} {p : MvPolynomial σ k} {m n : ℕ} (h : p.IsHomogeneous m) (e : m = n) :
    p.IsHomogeneous n :=
  e ▸ h

variable (F : w464983 ρ)

theorem w736960 (d : Fin (F.r₁ + 1)) : (F.Φ d).IsHomogeneous F.D := by
  rw [F.eq_mul d]
  exact w624408 ((isHomogeneous_X k (F.w667821 d)).mul (F.w042146 d))
    (by have := F.pos; omega)

theorem w754999 (b l : Fin (r + 1)) :
    (X l * X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (1 * F.D) := by
  exact w624408 ((isHomogeneous_X k l).mul
    (show (X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (F.D - 1) from isHomogeneous_X_pow _ _))
    (by have := F.pos; omega)

def v957874 (b l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.w331377 1 (F.w754999 b l)).choose

theorem w233837 (b l : Fin (r + 1)) : (F.v957874 b l).IsHomogeneous 1 :=
  (F.w331377 1 (F.w754999 b l)).choose_spec.1

theorem w124107 (b l : Fin (r + 1)) :
    aeval F.Φ (F.v957874 b l) - X l * X b ^ (F.D - 1) ∈ Ideal.span (Set.range ρ) :=
  (F.w331377 1 (F.w754999 b l)).choose_spec.2

def v668546 (c : Fin (F.r₁ + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.w331377 (F.D - 1) ((F.w042146 c).pow F.D)).choose

theorem w216076 (c : Fin (F.r₁ + 1)) : (F.v668546 c).IsHomogeneous (F.D - 1) :=
  (F.w331377 (F.D - 1) ((F.w042146 c).pow F.D)).choose_spec.1

theorem w241704 (c : Fin (F.r₁ + 1)) :
    aeval F.Φ (F.v668546 c) - F.w810337 c ^ F.D ∈ Ideal.span (Set.range ρ) :=
  (F.w331377 (F.D - 1) ((F.w042146 c).pow F.D)).choose_spec.2

def v724479 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.v957874 (F.w667821 c) l * F.v668546 c

theorem w727500 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : (F.v724479 c l).IsHomogeneous F.D := by
  exact w624408 ((F.w233837 (F.w667821 c) l).mul (F.w216076 c))
    (by have := F.pos; omega)

theorem w804287 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.v724479 c l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * (X (F.w667821 c) ^ (F.D - 1) * F.w810337 c ^ F.D)) := by
  rw [v724479, map_mul, map_mul, Ideal.Quotient.eq.2 (F.w124107 _ l), Ideal.Quotient.eq.2 (F.w241704 c),
    ← map_mul, mul_assoc]

theorem w841920 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    aeval F.Φ (F.v724479 c l) - X l * (X (F.w667821 c) ^ (F.D - 1) * F.w810337 c ^ F.D) ∈ Ideal.span (Set.range ρ) :=
  Ideal.Quotient.eq.1 (F.w804287 c l)

abbrev w516889 : Type := Fin (F.r₁ + 1) ⊕ (Fin (F.r₁ + 1) × Fin F.n₀) ⊕ (Fin (F.r₁ + 1) × Fin (F.r₁ + 1))

def v748800 : F.w516889 → MvPolynomial (Fin (F.r₁ + 1)) k
  | .inl c => F.v957874 (F.w667821 c) (F.w667821 c) * F.v668546 c - X c ^ F.D
  | .inr (.inl (c, j)) => aeval (F.v724479 c) (ρ (F.eqn j))
  | .inr (.inr (c, d)) => X d * X c ^ (F.D * F.D) - F.v957874 (F.w667821 c) (F.w667821 c) * aeval (F.v724479 c) (F.Φ d)

def w074898 : ℕ := Fintype.card F.w516889

def v919740 (i : Fin F.w074898) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.v748800 ((Fintype.equivFin F.w516889).symm i)

theorem w898880 (hρ : v178736 ρ) (i : F.w516889) : ∃ e, (F.v748800 i).IsHomogeneous e := by
  have hD := F.pos
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · have h1 : (F.v957874 (F.w667821 c) (F.w667821 c) * F.v668546 c).IsHomogeneous F.D := by
      convert (F.w233837 _ _).mul (F.w216076 c) using 1
      omega
    exact ⟨F.D, h1.sub (isHomogeneous_X_pow _ _)⟩
  · obtain ⟨e, he⟩ := hρ (F.eqn j)
    exact ⟨F.D * e, he.aeval _ (F.w727500 c)⟩
  · exact ⟨1 + F.D * F.D, ((isHomogeneous_X k d).mul (isHomogeneous_X_pow _ _)).sub
      ((F.w233837 _ _).mul ((F.w736960 d).aeval _ (F.w727500 c)))⟩

theorem w638796 (hρ : v178736 ρ) : v178736 F.v919740 :=
  fun i => F.w898880 hρ _

theorem w713162 (hρ : v178736 ρ) (i : F.w516889) :
    aeval F.Φ (F.v748800 i) ∈ Ideal.span (Set.range ρ) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hl : ∀ b l, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.v957874 b l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * X b ^ (F.D - 1)) := fun b l => Ideal.Quotient.eq.2 (F.w124107 b l)
  have hΦ : ∀ d, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.Φ d) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.w667821 d)) * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.w810337 d) := fun d => by
    rw [F.eq_mul, map_mul]
  have hsub : ∀ (e : ℕ) (p : MvPolynomial (Fin (r + 1)) k), p.IsHomogeneous e → ∀ c,
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (aeval (F.v724479 c) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.w667821 c) ^ (F.D - 1) * F.w810337 c ^ F.D) ^ e * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) p := by
    intro e p hp c
    rw [w922060, w641975]
    have : (fun l => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.v724479 c l))) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.w667821 c) ^ (F.D - 1) * F.w810337 c ^ F.D) •
          fun l : Fin (r + 1) => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l : MvPolynomial (Fin (r + 1)) k) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [F.w804287, map_mul, mul_comm]
    rw [this, w465852 hp, ← w641975, aeval_X_left_apply]
  obtain ⟨D', hD⟩ : ∃ D' : ℕ, F.D = D' + 1 := ⟨F.D - 1, by have := F.pos; omega⟩
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · simp only [v748800, map_sub, map_mul, map_pow, aeval_X, hl, hΦ,
      Ideal.Quotient.eq.2 (F.w241704 c)]
    rw [hD, Nat.add_sub_cancel]
    ring
  · simp only [v748800]
    obtain ⟨e, he⟩ := hρ (F.eqn j)
    rw [hsub e _ he, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self (F.eqn j))), mul_zero]
  · simp only [v748800, map_sub, map_mul, map_pow, aeval_X]
    rw [hsub _ _ (F.w736960 d) c]
    simp only [map_mul, map_pow, hl, hΦ]
    rw [hD, Nat.add_sub_cancel]
    ring

def w588642 (T : w424533 ρ) {R : Type} [CommRing R] [Algebra k R] (P : T.w300491 R) (c : Fin (F.r₁ + 1))
    (z : Fin (F.r₁ + 1) → R) : Prop :=
  z c = 1 ∧ ∃ x u, T.w588642 P (F.w667821 c) x ∧ ∀ d, z d = u * aeval x (F.Φ d)

theorem w875175 (hρ : v178736 ρ) {T : w424533 ρ} {R : Type} [CommRing R] [Algebra k R]
    {P : T.w300491 R} {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (h : F.w588642 T P c z) (i : Fin F.w074898) :
    aeval z (F.v919740 i) = 0 := by
  obtain ⟨-, x, u, hx, hz⟩ := h
  obtain ⟨-, w992962⟩ := T.w400288 hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  obtain ⟨e, he⟩ := F.w898880 hρ ((Fintype.equivFin F.w516889).symm i)
  change aeval z (F.v748800 _) = 0
  rw [hz', w465852 he, ← w922060,
    w935297 w992962 (q := 0) (by rw [sub_zero]; exact F.w713162 hρ _), map_zero, mul_zero]

theorem w360555 {T : w424533 ρ} (hT : ∀ j, T.w449565 j) {R : Type} [CommRing R] [Algebra k R]
    {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (hc : z c = 1) (hz : ∀ i, aeval z (F.v919740 i) = 0) :
    ∃ P, F.w588642 T P c z := by
  have hrel : ∀ i, aeval z (F.v748800 i) = 0 := fun i => by
    have := hz (Fintype.equivFin F.w516889 i)
    change aeval z (F.v748800 ((Fintype.equivFin F.w516889).symm (Fintype.equivFin F.w516889 i))) = 0 at this
    rwa [Equiv.symm_apply_apply] at this
  have hxb : aeval z (F.v724479 c (F.w667821 c)) = 1 := by
    have := hrel (.inl c)
    simp only [v748800, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, sub_eq_zero] at this
    rw [v724479, map_mul, this]
  have hx0 : ∀ i, aeval (fun l => aeval z (F.v724479 c l)) (ρ (F.eqn i)) = 0 := fun i => by
    have := hrel (.inr (.inl (c, i)))
    rwa [v748800, w922060] at this
  have hx : ∀ j, aeval (fun l => aeval z (F.v724479 c l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range fun i => ρ (F.eqn i)) ≤
        RingHom.ker (aeval (fun l => aeval z (F.v724479 c l)) : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.2 (hx0 i)
    exact RingHom.mem_ker.1 (hle (F.mem_span j))
  obtain ⟨P, hP⟩ := T.w360555 (hT (F.w667821 c)) hxb hx
  refine ⟨P, hc, _, aeval z (F.v957874 (F.w667821 c) (F.w667821 c)), hP, fun d => ?_⟩
  have := hrel (.inr (.inr (c, d)))
  simp only [v748800, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, mul_one, sub_eq_zero] at this
  rw [this, w922060]

theorem w766599 {T : w424533 ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.w300491 R} {c : Fin (F.r₁ + 1)}
    {z : Fin (F.r₁ + 1) → R} {x : Fin (r + 1) → R} {u : R} (hx : T.w588642 P (F.w667821 c) x) (hc : z c = 1)
    (hz : ∀ d, z d = u * aeval x (F.Φ d)) : x = fun l => aeval z (F.v724479 c l) := by
  obtain ⟨hxb, w992962⟩ := T.w400288 hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  have hu : u * aeval x (F.w810337 c) = 1 := by
    have := hz c
    rw [hc, F.eq_mul, map_mul, aeval_X, hxb, one_mul] at this
    exact this.symm
  funext l
  rw [hz', w465852 (F.w727500 c l), ← w922060,
    w935297 w992962 (F.w841920 c l)]
  simp only [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul]
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

end w464983
end w387988.w430892
