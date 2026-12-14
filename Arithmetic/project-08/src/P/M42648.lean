module

public import P.M53530

@[expose] public section

namespace w387988.w844452

open Finset Real

lemma w764942 {α β γ : Type*} [DecidableEq γ] (S : Finset α) (T : Finset β)
    (f : α → γ) (g : β → γ) (R : Finset γ) (hR : ∀ x ∈ S, f x ∈ R) :
    #{z ∈ S ×ˢ T | f z.1 = g z.2} = ∑ r ∈ R, #{x ∈ S | f x = r} * #{y ∈ T | g y = r} := by
  rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := R)]
  · refine sum_congr rfl fun r _ => ?_
    rw [← card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, h⟩, rfl⟩
      exact ⟨⟨hx, rfl⟩, hy, h.symm⟩
    · rintro ⟨⟨hx, rfl⟩, hy, h⟩
      exact ⟨⟨⟨hx, hy⟩, h.symm⟩, rfl⟩
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz
    exact hR _ hz.1.1

lemma w223553 {α β γ : Type*} [DecidableEq γ] (S : Finset α) (T : Finset β)
    (f : α → γ) (g : β → γ) :
    2 * #{z ∈ S ×ˢ T | f z.1 = g z.2} ≤
      #{z ∈ S ×ˢ S | f z.1 = f z.2} + #{z ∈ T ×ˢ T | g z.1 = g z.2} := by
  have hS : ∀ x ∈ S, f x ∈ S.image f ∪ T.image g :=
    fun x hx => mem_union_left _ (mem_image_of_mem f hx)
  have hT : ∀ y ∈ T, g y ∈ S.image f ∪ T.image g :=
    fun y hy => mem_union_right _ (mem_image_of_mem g hy)
  rw [w764942 S T f g _ hS, w764942 S S f f _ hS,
    w764942 T T g g _ hT, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  have := two_mul_le_add_sq (#{x ∈ S | f x = r}) (#{y ∈ T | g y = r})
  nlinarith [this]

lemma w190470 {p : ℕ} {x : ℤ} (hx : x ≠ 0) (hxp : |x| < p) :
    (x : ZMod p) ≠ 0 := fun h =>
  hx (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h) hxp)

lemma w400077 (X : Finset ℤ) (L m : ℤ) (hm : 0 < m) (hL : 0 ≤ L)
    (hX : ∀ x ∈ X, |x| ≤ L) (hd : ∀ x ∈ X, ∀ y ∈ X, m ∣ x - y) :
    (#X : ℝ) ≤ 2 * L / m + 1 := by
  have hinj : Set.InjOn (fun x => (x + L) / m) X := by
    intro x hx y hy hxy
    have h1 := Int.mul_ediv_add_emod (x + L) m
    have h2 := Int.mul_ediv_add_emod (y + L) m
    have h3 : (x + L) % m = (y + L) % m := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
      rw [show x + L - (y + L) = x - y by ring]; exact Int.emod_eq_zero_of_dvd (hd x hx y hy))
    simp only at hxy
    rw [hxy, h3] at h1
    linarith
  have hmaps : Set.MapsTo (fun x => (x + L) / m) X (Icc 0 ((2 * L) / m)) := by
    intro x hx
    have := abs_le.mp (hX x hx)
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨Int.ediv_nonneg (by linarith) hm.le, Int.ediv_le_ediv hm (by linarith)⟩
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hcard
  have hq : 2 * L / m * m ≤ 2 * L := Int.ediv_mul_le _ hm.ne'
  have w190203 : 0 ≤ 2 * L / m := Int.ediv_nonneg (by linarith) hm.le
  have w944736 : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : ((2 * L / m : ℤ) : ℝ) ≤ 2 * L / m := by
    rw [le_div_iff₀ w944736]; exact_mod_cast hq
  generalize 2 * L / m = q at hcard w190203 hle
  have : (#X : ℤ) ≤ q + 1 := by omega
  have : (#X : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast this
  linarith

lemma w826765 (a b n : ℤ) (M : ℕ) (ha : a ≠ 0) :
    (#{z ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M | b * z.1 - a * z.2 = n} : ℝ) ≤
      2 * M * (Int.gcd a b : ℝ) / |(a : ℝ)| + 1 := by
  set F := {z ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M | b * z.1 - a * z.2 = n}
  have hg : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  have hcop := Int.gcd_div_gcd_div_gcd hg
  set g : ℤ := ((Int.gcd a b : ℕ) : ℤ) with w799495
  set a0 := a / g
  set w277002 := b / g
  have ha0 : g * a0 = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have w055743 : g * w277002 = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hg0 : (0 : ℤ) < g := Int.natCast_pos.mpr hg
  have w868368 : a0 ≠ 0 := by rintro h; rw [h, mul_zero] at ha0; exact ha ha0.symm
  have hinj : Set.InjOn Prod.fst (F : Set (ℤ × ℤ)) := by
    rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy (hxy : x = y)
    simp only [F, coe_filter, Set.mem_ofPred_eq] at hx hy
    subst hxy
    have : a * (x' - y') = 0 := by linarith [hx.2, hy.2]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha
    · rw [sub_eq_zero] at h; rw [h]
  rw [← card_image_of_injOn hinj]
  have hbound := w400077 (F.image Prod.fst) M |a0| (abs_pos.mpr w868368)
    (by positivity) (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      simp only [F, mem_filter, mem_product, mem_Icc] at hz
      exact abs_le.mpr hz.1.1) (by
      intro x hx y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      simp only [F, mem_filter] at hz hw
      have h1 : g * (w277002 * (z.1 - w.1)) = g * (a0 * (z.2 - w.2)) := by
        rw [← mul_assoc, ← mul_assoc, w055743, ha0]; linarith [hz.2, hw.2]
      have h2 := mul_left_cancel₀ hg0.ne' h1
      have h3 : a0 ∣ w277002 * (z.1 - w.1) := ⟨z.2 - w.2, h2⟩
      exact (abs_dvd _ _).mpr (Int.dvd_of_dvd_mul_right_of_gcd_one h3 hcop))
  have w939040 : (0 : ℝ) < (Int.gcd a b : ℝ) := by exact_mod_cast hg
  have habs : |(a : ℝ)| = (Int.gcd a b : ℝ) * |(a0 : ℝ)| := by
    have h : ((g * a0 : ℤ) : ℝ) = (a : ℝ) := by rw [ha0]
    push_cast [w799495] at h
    rw [← h, abs_mul, abs_of_pos w939040]
  have w978082 : (0 : ℝ) < |(a0 : ℝ)| := abs_pos.mpr (by exact_mod_cast w868368)
  calc (#(F.image Prod.fst) : ℝ) ≤ 2 * (M : ℤ) / (|a0| : ℤ) + 1 := hbound
    _ = 2 * M * (Int.gcd a b : ℝ) / |(a : ℝ)| + 1 := by
      rw [habs]; push_cast; field_simp

lemma w074026 (p : ℕ) [Fact p.Prime] (a b : ℤ) (N M : ℕ) (ha : a ≠ 0)
    (haN : |a| ≤ N) (w369194 : |b| ≤ N) :
    (#{z ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M | ((b * z.1 - a * z.2 : ℤ) : ZMod p) = 0} : ℝ) ≤
      (4 * N * M / p + 1) * (2 * M * (Int.gcd a b : ℝ) / |(a : ℝ)| + 1) := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set K : ℤ := 2 * (N : ℤ) * M / p
  have hK0 : 0 ≤ K := Int.ediv_nonneg (by positivity) hp.le
  have hsub : {z ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M | ((b * z.1 - a * z.2 : ℤ) : ZMod p) = 0} ⊆
      (Icc (-K) K).biUnion fun k =>
        {z ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M | b * z.1 - a * z.2 = k * p} := by
    intro z hz
    simp only [mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h5
    have hy1 : |z.1| ≤ M := abs_le.mpr ⟨h1, h2⟩
    have hy2 : |z.2| ≤ M := abs_le.mpr ⟨h3, h4⟩
    have e1 : |b * z.1| ≤ N * M := by
      rw [abs_mul]; exact mul_le_mul w369194 hy1 (abs_nonneg _) (by positivity)
    have e2 : |a * z.2| ≤ N * M := by
      rw [abs_mul]; exact mul_le_mul haN hy2 (abs_nonneg _) (by positivity)
    have w694113 : |b * z.1 - a * z.2| ≤ 2 * N * M := by
      have := abs_sub (b * z.1) (a * z.2); linarith
    rw [hk] at w694113
    have w033666 := abs_le.mp w694113
    simp only [mem_biUnion, mem_Icc, mem_filter, mem_product]
    refine ⟨k, ⟨?_, ?_⟩, ⟨⟨h1, h2⟩, h3, h4⟩, by rw [hk]; ring⟩
    · have : (-k) * p ≤ 2 * N * M := by linarith [w033666.1]
      have := Int.le_ediv_of_mul_le hp this
      linarith
    · exact Int.le_ediv_of_mul_le hp (by linarith [w033666.2])
  have w718960 : (0 : ℝ) < p := by exact_mod_cast hp
  have w205450 : (K : ℝ) ≤ 2 * N * M / p := by
    rw [le_div_iff₀ w718960]
    have : K * p ≤ 2 * (N : ℤ) * M := Int.ediv_mul_le _ hp.ne'
    exact_mod_cast this
  have w601450 : ((#(Icc (-K) K) : ℕ) : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : (K + 1 - -K).toNat = ((2 * K + 1 : ℤ)).toNat := by ring_nf
    rw [this]
    have h' : ((2 * K + 1 : ℤ).toNat : ℤ) = 2 * K + 1 := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast h'
  calc (#{z ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M | ((b * z.1 - a * z.2 : ℤ) : ZMod p) = 0} : ℝ)
      ≤ #((Icc (-K) K).biUnion fun k =>
        {z ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M | b * z.1 - a * z.2 = k * p}) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ k ∈ Icc (-K) K,
        (#{z ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M | b * z.1 - a * z.2 = k * p} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _k ∈ Icc (-K) K, (2 * M * (Int.gcd a b : ℝ) / |(a : ℝ)| + 1) :=
        sum_le_sum fun k _ => w826765 a b (k * p) M ha
    _ = (2 * K + 1) * (2 * M * (Int.gcd a b : ℝ) / |(a : ℝ)| + 1) := by
        rw [sum_const, nsmul_eq_mul, w601450]
    _ ≤ (4 * N * M / p + 1) * (2 * M * (Int.gcd a b : ℝ) / |(a : ℝ)| + 1) := by
        have : (4 * N * M / p : ℝ) = 2 * (2 * N * M / p) := by ring
        gcongr
        linarith

lemma w538528 (N : ℕ) (F : ℤ → ℝ) :
    ∑ a ∈ {a ∈ Icc (-(N : ℤ)) N | a ≠ 0}, F a = ∑ n ∈ Icc 1 N, (F n + F (-n)) := by
  have w181343 : {a ∈ Icc (-(N : ℤ)) N | a ≠ 0} =
      (Icc 1 N).image (fun n : ℕ => (n : ℤ)) ∪ (Icc 1 N).image (fun n : ℕ => -(n : ℤ)) := by
    ext a
    simp only [mem_filter, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_or_gt_of_ne h3 with h | h
      · exact Or.inr ⟨(-a).toNat, by omega, by omega⟩
      · exact Or.inl ⟨a.toNat, by omega, by omega⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
  rw [w181343, sum_union, sum_image, sum_image, ← sum_add_distrib]
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · rw [disjoint_left]
    intro a ha hb
    simp only [mem_image, mem_Icc] at ha hb
    obtain ⟨n, hn, rfl⟩ := ha
    obtain ⟨m, hm, h⟩ := hb
    omega

lemma w639800 (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, (Nat.gcd n m : ℝ) / n ≤ N * (1 + log N) ^ 2 := by
  have hH : ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    exact this
  have w463900 : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  have w586911 : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, (Nat.gcd n m : ℝ) / n ≤
      ∑ d ∈ Icc 1 N, ((if d ∣ n then (d : ℝ) / n else 0) * (if d ∣ m then 1 else 0)) := by
    intro n hn m hm
    simp only [mem_Icc] at hn hm
    have hg1 : 1 ≤ Nat.gcd n m := Nat.gcd_pos_of_pos_left m (by omega)
    have w469849 : Nat.gcd n m ≤ N := (Nat.gcd_le_left m (by omega)).trans hn.2
    have := single_le_sum (f := fun d => ((if d ∣ n then (d : ℝ) / n else 0) *
      (if d ∣ m then 1 else 0))) (fun d _ => by split_ifs <;> positivity)
      (mem_Icc.mpr ⟨hg1, w469849⟩)
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using this
  have w157548 : ∀ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (if d ∣ n then (d : ℝ) / n else 0) ≤ 1 + log N := by
    intro d hd
    simp only [mem_Icc] at hd
    rw [← sum_filter]
    have hinj : Set.InjOn (fun n => n / d) ({n ∈ Icc 1 N | d ∣ n} : Finset ℕ) := by
      intro x hx y hy hxy
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      rw [← Nat.div_mul_cancel hx.2, ← Nat.div_mul_cancel hy.2, hxy]
    calc ∑ n ∈ {n ∈ Icc 1 N | d ∣ n}, (d : ℝ) / n
        = ∑ n ∈ {n ∈ Icc 1 N | d ∣ n}, (((n / d : ℕ) : ℝ))⁻¹ := by
          refine sum_congr rfl fun n hn => ?_
          simp only [mem_filter] at hn
          rw [Nat.cast_div hn.2 (by exact_mod_cast (show d ≠ 0 by omega)), inv_div]
      _ = ∑ k ∈ {n ∈ Icc 1 N | d ∣ n}.image (fun n => n / d), (k : ℝ)⁻¹ :=
          (sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          simp only [mem_image, mem_filter, mem_Icc] at hk ⊢
          obtain ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hk
          have := Nat.le_of_dvd (by omega) h3
          exact ⟨(Nat.one_le_div_iff (by omega)).mpr this, (Nat.div_le_self n d).trans h2⟩
      _ ≤ 1 + log N := hH
  have w098827 : ∀ d ∈ Icc 1 N, ∑ m ∈ Icc 1 N, (if d ∣ m then (1 : ℝ) else 0) ≤ N / d := by
    intro d _
    rw [sum_boole]
    have : Icc 1 N = Ioc 0 N := by ext; simp; omega
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
    exact Nat.cast_div_le
  calc ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, (Nat.gcd n m : ℝ) / n
      ≤ ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
          ((if d ∣ n then (d : ℝ) / n else 0) * (if d ∣ m then 1 else 0)) :=
        sum_le_sum fun n hn => sum_le_sum fun m hm => w586911 n hn m hm
    _ = ∑ d ∈ Icc 1 N, (∑ n ∈ Icc 1 N, (if d ∣ n then (d : ℝ) / n else 0)) *
          (∑ m ∈ Icc 1 N, (if d ∣ m then (1 : ℝ) else 0)) := by
        exact (sum_congr rfl fun n _ => sum_comm).trans
          (sum_comm.trans (sum_congr rfl fun d _ => by rw [sum_mul_sum]))
    _ ≤ ∑ d ∈ Icc 1 N, (1 + log N) * ((N : ℝ) / d) := by
        refine sum_le_sum fun d hd => ?_
        exact mul_le_mul (w157548 d hd) (w098827 d hd)
          (sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
    _ = (1 + log N) * N * ∑ d ∈ Icc 1 N, (d : ℝ)⁻¹ := by
        rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
    _ ≤ (1 + log N) * N * (1 + log N) := by gcongr
    _ = N * (1 + log N) ^ 2 := by ring

lemma w774867 (N : ℕ) :
    ∑ a ∈ {a ∈ Icc (-(N : ℤ)) N | a ≠ 0}, ∑ b ∈ {a ∈ Icc (-(N : ℤ)) N | a ≠ 0},
      (Int.gcd a b : ℝ) / |(a : ℝ)| ≤ 4 * (N * (1 + log N) ^ 2) := by
  rw [w538528 N]
  have key : ∀ n ∈ Icc 1 N,
      (∑ b ∈ {a ∈ Icc (-(N : ℤ)) N | a ≠ 0}, (Int.gcd (n : ℤ) b : ℝ) / |((n : ℤ) : ℝ)|) +
      (∑ b ∈ {a ∈ Icc (-(N : ℤ)) N | a ≠ 0}, (Int.gcd (-(n : ℤ)) b : ℝ) / |((-(n : ℤ) : ℤ) : ℝ)|)
        = 4 * ∑ m ∈ Icc 1 N, (Nat.gcd n m : ℝ) / n := by
    intro n _
    rw [w538528 N, w538528 N, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [Int.neg_gcd, Int.gcd_neg, Int.gcd_natCast_natCast, Int.cast_neg, abs_neg,
      Int.cast_natCast, Nat.abs_cast]
    ring
  rw [sum_congr rfl key, ← mul_sum]
  gcongr
  exact w639800 N

lemma w440419 (p : ℕ) [Fact p.Prime] (N M : ℕ) (w291740 : N < p) :
    (#{z ∈ ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} : ℝ) ≤
      (4 * N * M / p + 1) * (8 * (N * M * (1 + log N) ^ 2) + (2 * N + 1) ^ 2) := by
  set X := {a ∈ Icc (-(N : ℤ)) N | a ≠ 0}
  set Y := Icc (-(M : ℤ)) M
  have w080721 : ∀ a ∈ X, a ≠ 0 ∧ |a| ≤ N := by
    intro a ha
    simp only [X, mem_filter, mem_Icc] at ha
    exact ⟨ha.2, abs_le.mpr ha.1⟩
  have hcast : ∀ a ∈ X, (a : ZMod p) ≠ 0 := fun a ha =>
    w190470 (w080721 a ha).1 (by have := (w080721 a ha).2; omega)
  have hsub : {z ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Y) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} ⊆
      (X ×ˢ X).biUnion fun w085426 =>
        ({w580876 ∈ Y ×ˢ Y | ((w085426.2 * w580876.1 - w085426.1 * w580876.2 : ℤ) : ZMod p) = 0}).image
          fun w580876 => ((w085426.1, w580876.1), (w085426.2, w580876.2)) := by
    rintro ⟨⟨a, y⟩, ⟨b, y'⟩⟩ hz
    simp only [mem_filter, mem_product] at hz
    obtain ⟨⟨⟨ha, hy⟩, hb, hy'⟩, h⟩ := hz
    rw [div_eq_div_iff (hcast a ha) (hcast b hb)] at h
    simp only [mem_biUnion, mem_product, mem_image, mem_filter, Prod.mk.injEq]
    refine ⟨(a, b), ⟨ha, hb⟩, (y, y'), ⟨⟨hy, hy'⟩, ?_⟩, by simp⟩
    push_cast
    linear_combination h
  have w715609 : (#X : ℝ) ≤ 2 * N + 1 := by
    have : #X ≤ 2 * N + 1 := (card_filter_le _ _).trans (by rw [Int.card_Icc]; omega)
    exact_mod_cast this
  have hC : (0 : ℝ) ≤ 4 * N * M / p + 1 := by positivity
  calc (#{z ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Y) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} : ℝ)
      ≤ #((X ×ˢ X).biUnion fun w085426 =>
        ({w580876 ∈ Y ×ˢ Y | ((w085426.2 * w580876.1 - w085426.1 * w580876.2 : ℤ) : ZMod p) = 0}).image
          fun w580876 => ((w085426.1, w580876.1), (w085426.2, w580876.2))) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ w085426 ∈ X ×ˢ X,
        (#({w580876 ∈ Y ×ˢ Y | ((w085426.2 * w580876.1 - w085426.1 * w580876.2 : ℤ) : ZMod p) = 0}) : ℝ) := by
        refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
        push_cast
        exact sum_le_sum fun w085426 _ => by exact_mod_cast card_image_le
    _ ≤ ∑ w085426 ∈ X ×ˢ X,
        (4 * N * M / p + 1) * (2 * M * (Int.gcd w085426.1 w085426.2 : ℝ) / |(w085426.1 : ℝ)| + 1) := by
        refine sum_le_sum fun w085426 hab => ?_
        rw [mem_product] at hab
        exact w074026 p w085426.1 w085426.2 N M (w080721 _ hab.1).1 (w080721 _ hab.1).2
          (w080721 _ hab.2).2
    _ = (4 * N * M / p + 1) * (2 * M * ∑ a ∈ X, ∑ b ∈ X, (Int.gcd a b : ℝ) / |(a : ℝ)|) +
        (4 * N * M / p + 1) * (#X * #X) := by
        rw [sum_product]
        simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum,
          mul_div_assoc]
        ring
    _ ≤ (4 * N * M / p + 1) * (2 * M * (4 * (N * (1 + log N) ^ 2))) +
        (4 * N * M / p + 1) * ((2 * N + 1) * (2 * N + 1)) := by
        gcongr
        exact w774867 N
    _ = (4 * N * M / p + 1) * (8 * (N * M * (1 + log N) ^ 2) + (2 * N + 1) ^ 2) := by ring

end w387988.w844452
