import P.M55800

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix w260135 Polynomial
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}
  {c c₁ c₂ c₃ : w773707 y U ρ i}

theorem w172957 (l1 : w810138.v804937) (w079641 : w810138.v972529) (red : w810138.w883958) (s1 : w810138.v532899) (w624511 : w810138.w831177) (w886459 : w810138.w005260) (w407511 : w810138.w672972) (base : w810138.w006228)
    (a1 : w810138.w496287) (w271599 : w810138.w645496.w514288) (c2 : w230523.w817818) (f1 : w230523.w459039) (w412269 : w818452) (r1 : w590087) (w780697 : w035661) (w733344 : w983492) (gp : v508713) (is : w007594)
    (bp : w380002) (S : w911996) (w391106 : w563263 S) : w309577 S := fun D g => by
  classical
  obtain ⟨m, w733344⟩ := w733344 D g
  dsimp only at w733344
  generalize 4 * Fintype.card (w613553 g) = G at w733344
  obtain ⟨a, gp⟩ := gp D G
  obtain ⟨b, is⟩ := is D G
  obtain ⟨c, bp⟩ := bp D G
  obtain ⟨d, w391106⟩ := w391106 D G
  obtain ⟨e, w130284⟩ := v655071 l1 w079641 red s1 w624511 w886459 w407511 G
  obtain ⟨f, fl⟩ := w322376 l1 w079641 base a1 w271599 c2 f1 G
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), fun y k U N ρ τ i r hk un cr w807418 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := w733344 y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) w807418.1
  obtain ⟨ρ, τ, i, h, w056044⟩ := w733344 y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, w456038, w475049, w303567, w391106⟩ := w391106 y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, w087246, w105579⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk w105579
  obtain ⟨T, t1, t2⟩ := w361913 (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : w810138.w467740 G, w810138.v089970 γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (w130284 _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, w345149⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨w507647 c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, w345149, fun T w407476 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h w807418 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 w087246) T w407476
          refine ⟨φ, p.1, w774806 fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((w780697 D G).choose_spec y U ρ τ i h.un r (w056044 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) w407476 p) fun v => ?_, fun ψ v => p.2 _ (w109292.v201174 z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h w807418 c₁ c₂ l v T w407476
          have o : w109292 c₁ c₂ (φ - φ') := (w507647 c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (w897329 ((w614893 ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (w404164 l1 c₁.re.2.1 c₂.re.2.1 (w345149 _ o)) (by
              rw [← w762776, ← map_mul, w012431, mul_sub, trace_sub, p.2 _ (o.v201174 z), p'.2 _ (o.v201174 z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), w556455, Rat.cast_natCast]
          exact w451333 (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', w630743, w367541, w030712, w437510⟩ := fl k₁ τ T w475049 fun σ s => by
    obtain ⟨x, v, w⟩ := w391106 σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, w456038.trans w630743, w367541, w030712.trans ?_, fun x p => ?_,
    fun σ u s w => (w437510 σ s).imp fun v p => ⟨p.1, p.2, w412269 S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (w774806 fun l _ => ?_).ex
    rw [w556455, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact w451333 (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [w684624, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (w356792 ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' w807418.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

end w581521.w418758
