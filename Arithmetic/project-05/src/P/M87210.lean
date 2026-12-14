module
public import P.M47958

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w954995

def w282258 (f : ℤ[X]) (l : ℕ) : Finset ℕ :=
  {c ∈ Finset.range (l ^ 2) | c.Coprime (l ^ 2) ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((c : ℕ) : ℤ)}

theorem w432194 (z : ℕ) :
    primorial (z + 1) = primorial z * if (z + 1).Prime then z + 1 else 1 := by
  show ∏ p ∈ Finset.range (z + 1 + 1) with p.Prime, p = (∏ p ∈ Finset.range (z + 1) with p.Prime, p) * _
  rw [Finset.prod_filter, Finset.prod_range_succ, ← Finset.prod_filter]

theorem w606404 (f : ℤ[X]) {n k a : ℕ} (h : k ≡ a [MOD n]) {d : ℤ} (hd : d ∣ (n : ℤ)) :
    d ∣ f.eval (k : ℤ) ↔ d ∣ f.eval (a : ℤ) := by
  have h1 : d ∣ (a : ℤ) - k := hd.trans (Nat.modEq_iff_dvd.1 h)
  have h2 : d ∣ f.eval (a : ℤ) - f.eval (k : ℤ) := h1.trans (sub_dvd_eval_sub _ _ f)
  constructor
  · intro hk
    simpa using dvd_add hk h2
  · intro ha
    simpa using dvd_sub ha h2

theorem w181404 {z l : ℕ} (hl : l.Prime) (hz : z < l) : (primorial z).Coprime l := by
  refine ((Nat.Prime.coprime_iff_not_dvd hl).2 ?_).symm
  intro h
  change l ∣ ∏ p ∈ Finset.range (z + 1) with p.Prime, p at h
  obtain ⟨p, hp, w159769⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun p => p)).1 h
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have := Nat.le_of_dvd hp.2.pos w159769
  omega

theorem w618798 {z : ℕ} (hz : ¬ (z + 1).Prime) : w920495 (z + 1) = w920495 z := by
  simp [w920495, w432194, hz]

theorem w717602 {z : ℕ} (hz : (z + 1).Prime) :
    w920495 (z + 1) = w920495 z * (z + 1) ^ 2 := by
  simp [w920495, w432194, hz, mul_pow]

theorem w651904 (f : ℤ[X]) {z : ℕ} (hz : ¬ (z + 1).Prime) :
    v124596 f (z + 1) = v124596 f z := by
  ext a
  simp only [v124596, w618798 hz, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ha, hc, hl⟩
    exact ⟨ha, hc, fun l hl' hp => hl l (by omega) hp⟩
  · rintro ⟨ha, hc, hl⟩
    refine ⟨ha, hc, fun l hl' hp => hl l ?_ hp⟩
    by_contra hlt
    have w475613 : l = z + 1 := by omega
    exact hz (w475613 ▸ hp)

theorem w178198 (f : ℤ[X]) {z : ℕ} (hz : (z + 1).Prime) :
    (v124596 f z).card * (w282258 f (z + 1)).card ≤ (v124596 f (z + 1)).card := by
  have co : (w920495 z).Coprime ((z + 1) ^ 2) :=
    Nat.Coprime.pow 2 2 (w181404 hz (Nat.lt_succ_self z))
  have hQ : w920495 z ≠ 0 := pow_ne_zero _ (primorial_pos z).ne'
  have hm : (z + 1) ^ 2 ≠ 0 := by positivity
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => (Nat.chineseRemainder co p.1 p.2 : ℕ)) ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab
    obtain ⟨ha, hb⟩ := hab
    simp only [v124596, w282258, Finset.mem_filter, Finset.mem_range] at ha hb
    have hka := (Nat.chineseRemainder co a b).2.1
    have w777486 := (Nat.chineseRemainder co a b).2.2
    simp only [Finset.mem_coe, v124596, Finset.mem_filter, Finset.mem_range, w717602 hz]
    refine ⟨Nat.chineseRemainder_lt_mul co a b hQ hm, ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · exact (Nat.ModEq.gcd_eq hka).trans ha.2.1
      · exact (Nat.ModEq.gcd_eq w777486).trans hb.2.1
    · intro l hl hp
      rcases (show l < z + 1 ∨ l = z + 1 by omega) with hlt | rfl
      · have hdvd : (l : ℤ) ^ 2 ∣ ((w920495 z : ℕ) : ℤ) := by
          have hl' : l ∣ primorial z :=
            Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hp⟩)
          exact_mod_cast pow_dvd_pow_of_dvd hl' 2
        rw [w606404 f hka hdvd]
        exact ha.2.2 l hlt hp
      · rw [w606404 f w777486 (by push_cast; rfl)]
        exact hb.2.2
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, v124596, w282258,
      Finset.mem_filter, Finset.mem_range] at hab hab' h
    have e1 : a ≡ a' [MOD w920495 z] :=
      (Nat.chineseRemainder co a b).2.1.symm.trans (by rw [h]; exact (Nat.chineseRemainder co a' b').2.1)
    have e2 : b ≡ b' [MOD (z + 1) ^ 2] :=
      (Nat.chineseRemainder co a b).2.2.symm.trans (by rw [h]; exact (Nat.chineseRemainder co a' b').2.2)
    rw [e1.eq_of_lt_of_lt hab.1.1 hab'.1.1, e2.eq_of_lt_of_lt hab.2.1 hab'.2.1]

theorem w773270 {f : ℤ[X]} (hf : w669161 f) {l : ℕ} (hl : l.Prime) :
    1 ≤ (w282258 f l).card := by
  obtain ⟨a, hla, w741467⟩ := hf l hl
  have hpos : (0 : ℤ) < (l : ℤ) ^ 2 := by have := hl.pos; positivity
  have hc : (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) = a % ((l : ℤ) ^ 2) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have w245098 : (l : ℤ) ^ 2 ∣ a - (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := by
    rw [hc]; exact (Int.mod_modEq a _).dvd
  refine Finset.card_pos.2 ⟨(a % ((l : ℤ) ^ 2)).toNat, ?_⟩
  simp only [w282258, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, ?_, ?_⟩
  · have : (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) < (l : ℤ) ^ 2 := by
      rw [hc]; exact Int.emod_lt_of_pos _ hpos
    exact_mod_cast this
  · refine Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hl).2 ?_).symm
    intro hdvd
    apply hla
    have h1 : (l : ℤ) ∣ (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := by exact_mod_cast hdvd
    have h2 : (l : ℤ) ∣ a - (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := (dvd_pow_self _ two_ne_zero).trans w245098
    simpa using dvd_add h1 h2
  · intro hdvd
    apply w741467
    have h2 := w245098.trans (sub_dvd_eval_sub a _ f)
    simpa using dvd_add hdvd h2

theorem w250331 (f : ℤ[X]) (l : ℕ) :
    (l ^ 2).totient ≤ (w282258 f l).card + w576438 f (l ^ 2) := by
  rw [Nat.totient_eq_card_coprime,
    ← Finset.card_filter_add_card_filter_not (s := {a ∈ Finset.range (l ^ 2) | (l ^ 2).Coprime a})
      (fun c => ¬ (l : ℤ) ^ 2 ∣ f.eval ((c : ℕ) : ℤ))]
  refine Nat.add_le_add (Finset.card_le_card ?_) ?_
  · intro c
    simp only [w282258, Finset.mem_filter]
    rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2.symm, h3⟩
  · unfold w576438
    refine Finset.card_le_card ?_
    intro c
    simp only [Finset.mem_filter, not_not]
    rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, by push_cast; exact h3⟩

theorem w666948 {f : ℤ[X]} {C : ℕ}
    (hC : ∀ d : ℕ, Squarefree d → w576438 f (d ^ 2) ≤ C * f.natDegree ^ d.primeFactors.card) {l : ℕ}
    (hl : l.Prime) : w576438 f (l ^ 2) ≤ C * f.natDegree := by
  simpa [hl.primeFactors] using hC l hl.prime.squarefree

theorem w808752 {Φ φ g A A' K h h' : ℝ} (hΦ : 0 ≤ Φ) (hg : 0 ≤ g) (hK : 0 ≤ K) (ih : Φ * h ≤ K * A)
    (hcard : A * g ≤ A') (w424931 : φ * h' ≤ h * g) : Φ * φ * h' ≤ K * A' :=
  calc Φ * φ * h' = Φ * (φ * h') := by ring
    _ ≤ Φ * (h * g) := mul_le_mul_of_nonneg_left w424931 hΦ
    _ = (Φ * h) * g := by ring
    _ ≤ (K * A) * g := mul_le_mul_of_nonneg_right ih hg
    _ = K * (A * g) := by ring
    _ ≤ K * A' := mul_le_mul_of_nonneg_left hcard hK

theorem w739454 (f : ℤ[X]) (hf : w669161 f) (L : ℕ) :
    ∀ z, z ≤ L → (w920495 z).totient ≤ L ^ (2 * z) * (v124596 f z).card := by
  intro z
  induction z with
  | zero =>
    intro _
    have h0 : w920495 0 = 1 := rfl
    have : 1 ≤ (v124596 f 0).card := Finset.card_pos.2 ⟨0, by simp [v124596, h0, Nat.not_prime_zero]⟩
    simpa [h0] using this
  | succ z ih =>
    intro hz
    have ih := ih (by omega)
    by_cases hp : (z + 1).Prime
    · have co : (w920495 z).Coprime ((z + 1) ^ 2) :=
        Nat.Coprime.pow 2 2 (w181404 hp (Nat.lt_succ_self z))
      have hcard := w178198 f hp
      have hg := w773270 hf hp
      have w446516 : ((z + 1) ^ 2).totient ≤ L ^ 2 := (Nat.totient_le _).trans (Nat.pow_le_pow_left hz 2)
      rw [w717602 hp, Nat.totient_mul co]
      calc (w920495 z).totient * ((z + 1) ^ 2).totient
          ≤ (L ^ (2 * z) * (v124596 f z).card) * L ^ 2 := Nat.mul_le_mul ih w446516
        _ = L ^ (2 * (z + 1)) * ((v124596 f z).card * 1) := by ring
        _ ≤ L ^ (2 * (z + 1)) * ((v124596 f z).card * (w282258 f (z + 1)).card) := by gcongr
        _ ≤ L ^ (2 * (z + 1)) * (v124596 f (z + 1)).card := by gcongr
    · rw [w618798 hp, w651904 f hp]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem w437737 (f : ℤ[X]) (B L : ℕ) (w482950 : B ≤ L) (hL : 1 ≤ L)
    (hgB : ∀ l, l.Prime → (l ^ 2).totient ≤ (w282258 f l).card + B)
    (hbase : (w920495 L).totient ≤ L ^ (2 * L) * (v124596 f L).card) :
    ∀ z, L ≤ z → ((w920495 z).totient : ℝ) * (1 - B / L + B / z) ≤
      (L : ℝ) ^ (2 * L) * (v124596 f z).card := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base =>
    have : (1 - (B : ℝ) / L + B / L) = 1 := by ring
    rw [this, mul_one]
    exact_mod_cast hbase
  | succ z hz ih =>
    have w445726 : (0 : ℝ) < L := by exact_mod_cast hL
    have hzpos : (0 : ℝ) < z := by
      have : (1 : ℝ) ≤ z := by exact_mod_cast hL.trans hz
      linarith
    have hB0 : (0 : ℝ) ≤ B := B.cast_nonneg
    have w670538 : (B : ℝ) / z ≤ B / L := div_le_div_of_nonneg_left hB0 w445726 (by exact_mod_cast hz)
    have w110086 : (B : ℝ) / L ≤ 1 := (div_le_one w445726).2 (by exact_mod_cast w482950)
    have w706945 : 0 ≤ (B : ℝ) / z := div_nonneg hB0 hzpos.le
    have hK : (0 : ℝ) ≤ (L : ℝ) ^ (2 * L) := by positivity
    by_cases hp : (z + 1).Prime
    · have co : (w920495 z).Coprime ((z + 1) ^ 2) :=
        Nat.Coprime.pow 2 2 (w181404 hp (Nat.lt_succ_self z))
      have hcard : ((v124596 f z).card : ℝ) * (w282258 f (z + 1)).card ≤ (v124596 f (z + 1)).card := by
        exact_mod_cast w178198 f hp
      have w446516 : ((((z + 1) ^ 2).totient : ℕ) : ℝ) = ((z : ℝ) + 1) * z := by
        rw [Nat.totient_prime_pow_succ hp 1]
        simp
      have hg : ((z : ℝ) + 1) * z ≤ (w282258 f (z + 1)).card + B := by
        rw [← w446516]; exact_mod_cast hgB _ hp
      have key : ((z : ℝ) + 1) * z * (1 - B / L + B / ((z + 1 : ℕ) : ℝ)) =
          ((z : ℝ) + 1) * z * (1 - B / L + B / z) - B := by
        push_cast
        field_simp
        ring
      have hΦ : (0 : ℝ) ≤ (w920495 z).totient := Nat.cast_nonneg _
      have w783857 : (0 : ℝ) ≤ (w282258 f (z + 1)).card := Nat.cast_nonneg _
      have w424931 : ((z : ℝ) + 1) * z * (1 - B / L + B / z) - B ≤
          (1 - B / L + B / z) * (w282258 f (z + 1)).card := by
        nlinarith [mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ 1 - B / L + B / z by linarith)]
      have w916524 : ((((z + 1) ^ 2).totient : ℕ) : ℝ) * (1 - B / L + B / ((z + 1 : ℕ) : ℝ)) ≤
          (1 - B / L + B / z) * (w282258 f (z + 1)).card := by
        rw [w446516, key]; exact w424931
      rw [w717602 hp, Nat.totient_mul co, Nat.cast_mul]
      exact w808752 hΦ w783857 hK ih hcard w916524
    · rw [w618798 hp, w651904 f hp]
      refine le_trans ?_ ih
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have : (B : ℝ) / ((z + 1 : ℕ) : ℝ) ≤ B / z :=
        div_le_div_of_nonneg_left hB0 hzpos (by push_cast; linarith)
      linarith

end w954995

open w954995 in
theorem w710722 (hR : w469114) : w954995 := by
  intro f hsep w795580 hf
  obtain ⟨C, hC⟩ := hR f 2 hsep w795580 (by norm_num)
  have hgB : ∀ l, l.Prime → (l ^ 2).totient ≤ (w282258 f l).card + C * f.natDegree := fun l hl =>
    (w250331 f l).trans (Nat.add_le_add_left (w666948 hC hl) _)
  have hL : 1 ≤ 2 * (C * f.natDegree) + 1 := by omega
  have h1 := w739454 f hf (2 * (C * f.natDegree) + 1)
  have h2 := w437737 f (C * f.natDegree) (2 * (C * f.natDegree) + 1) (by omega) hL hgB
    (h1 _ le_rfl)
  set B := C * f.natDegree with hB
  set L := 2 * B + 1 with w842274
  have hK : (0 : ℝ) < (L : ℝ) ^ (2 * L) := by positivity
  refine ⟨1 / (2 * (L : ℝ) ^ (2 * L)), by positivity, fun z => ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hA : (0 : ℝ) ≤ (v124596 f z).card := Nat.cast_nonneg _
  rcases le_total z L with hz | hz
  · have h4 : ((w920495 z).totient : ℝ) ≤ (L : ℝ) ^ (2 * z) * (v124596 f z).card := by
      exact_mod_cast h1 z hz
    have h3 : (L : ℝ) ^ (2 * z) ≤ (L : ℝ) ^ (2 * L) :=
      pow_le_pow_right₀ (by exact_mod_cast hL) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h3 hA]
  · have h5 := h2 z hz
    have w445726 : (0 : ℝ) < L := by exact_mod_cast hL
    have w482950 : (B : ℝ) / L ≤ 1 / 2 := by
      rw [div_le_iff₀ w445726]
      have : (L : ℝ) = 2 * B + 1 := by rw [w842274]; push_cast; ring
      linarith
    have w670538 : 0 ≤ (B : ℝ) / z := by positivity
    have hφ : (0 : ℝ) ≤ (w920495 z).totient := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - B / L + B / z by linarith) hφ]

end w439130.w859866
