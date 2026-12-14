import P.M35865
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix NumberField
open E (w870640 w767836)
open w209888 (w914793 v261831 v033979 w420888 w599269 w346320)
open W (v699051)
theorem w977537 [w399838.T.Sc] [w399838.T.v686540 w063846] [w094225] (w035304 : w581521.w608183.T.w316072) (w778103 : w210422) (hF : w541723) : w581521.w608183.T.w034446 := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := w035304 D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
  have w271721 := w399838.T.w588642.w309973 hT'.le
  refine ⟨2 * c * C + 8 * c ^ 2 * T', fun i q s => ?_⟩
  classical
  beta_reduce
  have hq : 0 < q := s.w022064.1.pt.2.1
  have hN : IsLeast {N | w599269 i.ψ (i.p * i.p') N} i.N := s.hy.2.2.2.2.2.2.2.2
  have w595136 : i.N ≠ 0 := hN.1.1.ne'
  have w620509 : FiniteDimensional ℚ s.L := s.w022064.1.pt.2.2.1
  have w565390 : FiniteDimensional ℚ s.L' := s.w022064.2.1.pt.2.2.1
  have w795580 : Module.finrank ℚ ↥(s.L ⊔ s.L') ≤ c := s.w022064.2.2
  have w226897 : ∀ a b, i.ψ a b ∈ s.L := fun a b => (inf_le_left : s.L ⊓ i.F ≤ s.L) (s.fl.2.2.2.2.1 a b)
  obtain ⟨w307834, -, w807694, w421773, -⟩ := s.w451517.1.mu
  let w524132 : Finset w682678 := (i.N.primeFactors.subtype Nat.Prime).filter
    (fun l => 2 * c * C * q.factorization l < i.N.factorization l)
  have key : ∀ l : w682678, ∃ (v : v921748 l) (h x E F hw : w295602 D.n ℂ) (B : Prop) (r : ℝ) (a : ℕ), l ∈ w524132 →
      (w825663 D.L ℂ).det ≠ 0 ∧ w418446 s.R (v015092 i.w123008) c i.e s.μ h x E F hw B ∧
      (¬ l.1 ∣ i.p * i.p' ∧ 0 < a ∧ l.1 ^ a ∣ i.N ∧ 0 < r ∧ r * l.1 ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l.1 ^ a ≤ 1 ∧
        w588642 D.L v.toVal (v015092 i.𝔱) c i.e i.ψ h hw r) ∧
      i.N.factorization l ≤ 2 * c * C * q.factorization l + 8 * c ^ 2 * a := by
    intro l
    by_cases hl : l ∈ w524132
    swap
    · exact ⟨(w778103 l).1.some, 0, 0, 0, 0, 0, True, 0, 0, fun h => absurd h hl⟩
    obtain ⟨w239942, w667311⟩ := Finset.mem_filter.1 hl
    have w160814 : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 w239942)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => w010014 hN l.2 h w160814
    obtain ⟨m, j, k, hm, hint, w603886⟩ := w181662 hN l.2 hcop hA
    have hz : ((m : ℂ) * i.ψ j k) ∈ s.L := mul_mem (natCast_mem _ _) (w226897 j k)
    obtain ⟨v, w573381⟩ := (w778103 l).2.2 c (i.N.factorization l - 1) _ (w108877 w620509 w565390 w795580 hz) hint w603886
    rw [map_mul, w680707 v hm, one_mul, Nat.sub_add_cancel hA] at w573381
    have hpd := s.pd v.toVal (by have := w680707 v hcop; simpa using this)
    have hb : (v.toVal.ν (q : ℂ))⁻¹ = (l.1 : ℝ) ^ q.factorization l := w474910 v hq.ne'
    have w557112 : (w825663 D.L ℂ).det ≠ 0 := fun h0 => by
      have := hpd.ok.1.2
      rw [h0, mul_zero, map_zero, mul_zero] at this
      linarith
    have l1 : (1 : ℝ) < l.1 := by exact_mod_cast l.2.one_lt
    have w847432 : 0 ≤ v.ν (i.ψ j k) := AbsoluteValue.nonneg _ _
    have w694113 : (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) = (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have w619423 : ((v.toVal.ν (q : ℂ))⁻¹) ^ C < v.toVal.ν (i.ψ j k) := by
      rw [hb]
      by_contra hh
      have h1 : v.ν (i.ψ j k) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ w847432 (not_lt.1 hh) _
      rw [w694113] at h1
      have h2 : (l.1 : ℝ) ^ (2 * c * C * q.factorization l) < (l.1 : ℝ) ^ i.N.factorization l := pow_lt_pow_right₀ l1 w667311
      linarith
    have hP := hC D.L D'.L ℂ (v015092 i.𝔱) (v015092 i.w123008) s.R s.R' v.toVal _ i.e i.e' i.ψ hpd
    beta_reduce at hP
    obtain ⟨h, x, E, F, hw, B, r, htp, hr0, hr, hat⟩ := hP s.μ w307834 w807694 w421773 j k w619423
    rw [hb] at hr
    have hK : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) ≤ 1 := by
      have w367731 : 0 ≤ r ^ (2 * c ^ 2) := by positivity
      have hpos : 0 < (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by positivity
      have w033666 : (l.1 : ℝ) ^ i.N.factorization l = (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        rw [← pow_add]; congr 1; omega
      have e1 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0.le _) w847432) hr _
      have e2 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) = r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      have w911673 : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) ≤ 1 * (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        calc _ = r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ i.N.factorization l := by rw [w033666, mul_assoc]
          _ ≤ r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := mul_le_mul_of_nonneg_left w573381 w367731
          _ = (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) := e2.symm
          _ ≤ _ := e1
          _ = _ := by rw [w694113, one_mul]
      exact le_of_mul_le_mul_right w911673 hpos
    obtain ⟨c1, w915672, a0, w075445, w488808⟩ := w460191 l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨w557112, htp, ⟨hcop, a0, ?_, hr0, c1, w915672, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (w075445.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
    · have a1 : 4 * c ^ 2 * 1 ≤ 4 * c ^ 2 * max 1 ((i.N.factorization l - 2 * c * C * q.factorization l) / (4 * c ^ 2)) :=
        Nat.mul_le_mul_left _ a0
      have hsub : i.N.factorization l - 2 * c * C * q.factorization l + 2 * c * C * q.factorization l =
          i.N.factorization l := by omega
      nlinarith
  choose v h x E F hw B r a hs using key
  let ty : w682678 → w295602 D.n ℂ × w295602 D.n ℂ × w295602 D.n ℂ × w295602 D.n ℂ × w295602 D.n ℂ × Prop :=
    fun l => (h l, x l, E l, F l, hw l, B l)
  have w700477 : i.N ≤ q ^ (2 * c * C) * (∏ l ∈ w524132, l.1 ^ a l) ^ (8 * c ^ 2) := by
    refine w494326 w595136 hq.ne' w524132 a (fun l hl => ?_) (fun l hl hnot => ?_) (fun l hl => (hs l hl).2.2.2)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 (Finset.mem_filter.1 hl).1)
    · have w239942 : l ∈ i.N.primeFactors.subtype Nat.Prime := Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨l.2, hl, w595136⟩)
      by_contra hh
      exact hnot (Finset.mem_filter.2 ⟨w239942, not_le.1 hh⟩)
  rcases w524132.eq_empty_or_nonempty with hB | hB
  · left
    rw [hB, Finset.prod_empty, one_pow, mul_one] at w700477
    exact w700477.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
  right
  obtain ⟨t, ht, w467251⟩ := w853152 w524132 ty (fun l => l.1 ^ a l) hB
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 ht
  have w557112 := (hs l₀ hl₀).1
  have hsub : w524132.image ty ⊆ w524132.image h ×ˢ (w524132.image x ×ˢ (w524132.image E ×ˢ (w524132.image F ×ˢ
      (w524132.image hw ×ˢ w524132.image B)))) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl,
      Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
  have w023467 : (w524132.image h).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(w524132.image h)) w557112 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.ty.w084346.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.w648953 _ (hs l hl).2.1.mem.1).1 _ (hs l' hl').2.1.mem.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have w644548 : (w524132.image x).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(w524132.image x)) w557112 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨w882409 c2 (hs l hl).2.1.ty.w084346.2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.w648953 _ (hs l hl).2.1.mem.2.1).1 _ (hs l' hl').2.1.mem.2.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have w168374 : (w524132.image hw).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(w524132.image hw)) w557112 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.w.2.2.2, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R'.w648953 _ (hs l hl).2.1.w.1).1 _ (hs l' hl').2.1.w.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have w907243 : (Finset.univ.image s.R.z).card ≤ D.n :=
    Finset.card_image_le.trans (by simpa using w386258 s.R)
  have hFE : (w524132.image E).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans w907243
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have w653367 : (w524132.image F).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans w907243
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (w524132.image ty).card ≤ T' := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    rw [hT']
    exact Nat.mul_le_mul w023467 (Nat.mul_le_mul w644548 (Nat.mul_le_mul hFE (Nat.mul_le_mul w653367
      (Nat.mul_le_mul w168374 (w512253 _)))))
  have hmem : ∀ l ∈ w524132.filter (fun l => ty l = ty l₀), l ∈ w524132 ∧ h l = h l₀ ∧ hw l = hw l₀ := fun l hl => by
    obtain ⟨w239942, w667311⟩ := Finset.mem_filter.1 hl
    simp only [ty, Prod.mk.injEq] at w667311
    exact ⟨w239942, w667311.1, w667311.2.2.2.2.1⟩
  let τ : w445784 s := ⟨h l₀, x l₀, E l₀, F l₀, hw l₀, B l₀, w524132.filter (fun l => ty l = ty l₀), a, v, r,
    (hs l₀ hl₀).2.1, fun l hl => by
      obtain ⟨w894817, hh, w376021⟩ := hmem l hl
      obtain ⟨-, -, ⟨p1, p2, w042049, w182631, w682313, w734003, w868376⟩, -⟩ := hs l w894817
      refine ⟨p1, p2, w042049, w182631, w682313, w734003, ?_⟩
      rw [← hh, ← w376021]
      exact w868376⟩
  refine ⟨τ, ?_⟩
  have hG : 0 < ∏ l ∈ w524132.filter (fun l => ty l = ty l₀), l.1 ^ a l :=
    Finset.prod_pos fun l _ => pow_pos l.2.pos _
  show i.N ≤ (q * ∏ l ∈ w524132.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ (2 * c * C + 8 * c ^ 2 * T')
  calc i.N ≤ q ^ (2 * c * C) * (∏ l ∈ w524132, l.1 ^ a l) ^ (8 * c ^ 2) := w700477
    _ ≤ q ^ (2 * c * C) * ((∏ l ∈ w524132.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ T') ^ (8 * c ^ 2) := by
        gcongr
        exact w467251.trans (Nat.pow_le_pow_right hG hcard)
    _ ≤ _ := by
        rw [← pow_mul, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right hG (by rw [Nat.mul_comm T']; exact Nat.le_add_left _ _))
end w581521.w608183
