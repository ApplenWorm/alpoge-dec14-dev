import P.M12801
import P.M89857
import P.M23272
import P.M33132
import P.M79257
import P.M91705
import P.M42678
import P.M22837
import P.M49165
import P.M32990
import P.M34490
import P.M99769
import P.M26124

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

namespace w356390

theorem w546004 (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : v174850 fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, w731930 p I l := by
  simp only [index, w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring

theorem v027533 (w727006 : v748001.w800262) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ w714333 p K n x a) : ∀ N : ℕ, y ^ N ∈ w714333 p K n x (N * a)
  | 0 => by simpa using (w727006 p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (w727006 p K n η S x).2.2.1 _ _ _ _ (v027533 w727006 p K n x a y hy N) hy
    convert this using 2
    push_cast; ring

theorem w332148 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, w332148 a n, pow_succ]

end w356390

open w356390

theorem w148382 : w356390 := by
  intro w727006 dom G w400053 m D
  obtain ⟨e, he, w890221⟩ := w400053 m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk w800715
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.w147500
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := w890221 p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.w113122.1 hc.w113122.2.1 fun I
      hI => by
    refine w800715 I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, w731930 p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have w527694 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (w444973 m D (s + r)) I
        ≤ w444973 m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (w546004 p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (w096844 m D (s + r) + 1) * p ^ m := by
          rw [w096844, ← mul_assoc, add_mul, one_mul]; omega
  have lw := w727006 p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.w117456.2 f
    have le := w727006 p K (m + 1) _ S (P.v493246 z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [w332148, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.w849280.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have w239111 : w130144 p K (m + 1) (P.v493246 z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, w332148]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ w714333 p K (m + 1) (P.v493246 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ w714333 p K (m + 1) (P.v493246 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (v027533 w727006 p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : w714333 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ w714333 p K (m + 1) (P.v493246 z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => w239111).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : w714333 p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤
          w714333 p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [w332148, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
          ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', w660186⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := v027533 w727006 p K (m + 1) w _ _ (w660186 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
          (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans
          (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144 w800262)
open w439130.w078010.w485582

namespace w412773

theorem w954386 {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) :
    x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)

theorem w645475 {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + w444973 m D n + w096844 m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold w096844 w444973
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm)
        (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤
      (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega

theorem w648878 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith

theorem w417895 {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (w096844 m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold w096844 w444973
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith

theorem w514586 (m D n : ℕ) : 2 * m + 2 ≤ w444973 m D n := by
  unfold w444973
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega

theorem w015707 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith

theorem w443700 {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith

theorem w209567 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤
    (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 :=
      Nat.pow_le_pow_left (by have := w648878 hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have w859713 : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith

theorem w348539 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (w648878 hw) 11
  rwa [← pow_mul] at h

def v220501 (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none

def v343273 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : w308973 s r φ) (z : v295377 s r φ (WittVector p S))
        (Q : w007973 K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then w174628 p m Γ T (a / L) (s - a % L) P z Q else
      {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}

theorem w337086 {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type}
    [Field K]
    [CommRing S] [Algebra K S] {P : w308973 s r φ} {z : v295377 s r φ (WittVector p S)}
    {Q : w007973 K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (w005394 : s < j + L) (ha : θ' * L + (s - j) < a) :
    w174628 p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, v343273 p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have w157548 : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have w245098 : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold v343273
  simp only [hc, ↓reduceIte, w157548, w245098, Nat.sub_sub_self hjs]
  exact hy

section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]

omit [CharP K p] in
theorem w311405 (w253493 : w768940) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : v295377 s r φ (WittVector p S))
    (h : k ≤ k') :
    w573508 p m k ρ z ≤ w573508 p m k' ρ z := by
  unfold w573508
  exact w253493 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (v064536 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h

theorem w405602 (hL : w800262) (w253493 : w768940) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : v295377 s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k)
    (hk : k' ≤ k) :
    Submodule.span K {b} * w714333 p K (m + 1) y c ⊔ (𝔄 ⊔ w573508 p m k' ρ z) * w714333 p K
        (m + 1) w c ≤
      Submodule.span K {b} * w714333 p K (m + 1) y k ⊔ (𝔄 ⊔ w573508 p m k ρ z) * w714333 p K
          (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (w251555 hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (w311405 w253493 ρ z hk) _)
        (w251555 hL w (by exact_mod_cast hc)))

theorem w060513 (hL : w800262) {n w319233 c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S)
    (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : w319233 + c₄ ≤ k) :
    Submodule.span K {b} * w714333 p K n y c₄ ⊔ 𝔄 * w714333 p K n w w319233 * w714333 p K n w c₄ ≤
      Submodule.span K {b} * w714333 p K n y k ⊔ (𝔄 ⊔ 𝓡) * w714333 p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (w251555 hL _
      (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact w251555 hL w (show (w319233 : ℝ) + c₄ ≤ k by exact_mod_cast hc)
      (w346921 hL w hy hy')

end Spaces

end w412773

theorem w929710 : w412773 := by
  intro w696288 hL w285079 w001722 w253493 _ w878374 w099327 G w825991 m D
  obtain ⟨e, he, hE⟩ := w825991 m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN w432260 hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := w444973 m D (s + r)
  set Θ := w096844 m D (s + r)
  set L := s + 1 - P.j₁
  have w262360 : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, w412773.w417895 (by omega) (by omega),
      w412773.v220501 s L Θ, ?_, ?_⟩
  · intro a j h
    unfold w412773.v220501 at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a w262360
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ w570170 w184002 w124500 w222996 w472908 w758730 w808322 k hk
  have hC : P.w618325 p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, w432260, hB, by omega, hp, hρ, w570170, w184002, w124500, w222996, w472908, w758730, w808322⟩
  have w169809 : ∀ l, w130144 p K (m + 1) w g (z.x l) ∧ ∀ w219224,
      w130144 p K (m + 1) w g (z.ν l w219224) := w808322.1
  obtain ⟨-, w795580, -⟩ := w570170
  set kw := m + Γ + Θ + (g + 1) ^ 3 with w368782
  have w784211 : kw ≤ (g + 2) ^ 6 := w412773.w645475 (by omega) (by omega) (by omega)
  have w575166 : 2 * m + 2 ≤ Γ := w412773.w514586 m D (s + r)
  set gen := w412773.v343273 p m Γ T Θ L e P z Q with hgen
  set w314734 := w714333 p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have w285542 : ∀ a w930615, w930615 ≤ Θ → w930615 * L + (s - P.j₁) < a →
      w135607 p m Γ (w930615 + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * w314734) := fun a w930615 hθ hlt =>
    w099327 p m D W T θ B e t g Γ w930615 kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (w412773.w337086 hθ hjs (by omega) hlt)
  have w313712 : (1 : S) ∈ w714333 p K (m + 1) w k :=
    w251555 hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := w285079 p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, w731930 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => w795580 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l w219224, w130144 p K (m + 1) w (2 * g : ℕ) (P.w046266 z j l w219224) := by
    intro j l w219224
    have hf : w130144 p K (m + 1) w g (P.v761929 z j l w219224) := by
      unfold w308973.v761929
      split_ifs
      · exact (w169809 l).2 _
      · exact w486175 hL w g
      · exact w390933 hL w g
    rw [two_mul]
    exact w385127 hL w (w169809 l).1 hf
  have w684376 : ∀ θ' j, w174628 p m Γ T θ' j P z Q ⊆ (w714333 p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, w130144 p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      w796526 hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (w169809 l).1
    refine w251555 hL w ?_ (w001722 p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x
        (P.w046266 z j) w Q I hQ hx
      fun l w219224 => hcols j l w219224)
    exact_mod_cast w412773.w954386
        (w412773.w015707 (by omega) (by omega)) (by norm_num) hk
  have w462571 : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ w714333 p K (m + 1) w k := by
    have h0 := w115614 hL w ((w169809 P.l₁).1 0 (by omega)) (e * p ^ m)
    refine w251555 hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
        ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast w412773.w954386 (w412773.w443700 (by omega))
        (by norm_num) hk
  have w984489 : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    w412773.w954386 (w412773.w209567 w784211) (by norm_num) hk
  refine w696288 K S φ (w714333 p K (m + 1) w k) (w573508 p m k ρ z) _ _ gen w313712 ?_ ?_
  · intro a ha y hy
    by_cases w073567 : a < (Θ + 1) * L
    · have hy' : y ∈ w174628 p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, w412773.v343273, w073567, ↓reduceIte] using hy
      refine ⟨w684376 _ _ hy', fun f => ?_⟩
      have w245098 := Nat.mod_lt a w262360
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at w073567))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have w887369 : w412773.v220501 s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [w412773.v220501, w073567]
      have w791765 : w135607 p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * w314734) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact w285542 a q (by omega) (by omega)
      have hst := w878374 p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC w575166
        (by rw [w368782]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) w791765
        (by simp only; omega)
        (fun j' hj' w533990 => by
          simp only at hj'
          exact w412773.w337086 hθ w533990 (by omega) (by omega)) hy'
      have w718094 : (2 * g + kw + 2) ^ 11 ≤ k :=
        w412773.w954386 (w412773.w348539 w784211) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (w412773.v220501 s L Θ a) f).coeff 0 ^ p ^ m} *
          w714333 p K (m + 1) (P.v493246 z (w412773.v220501 s L Θ a) f) k ⊔ _
      rw [w887369]
      exact w412773.w405602 hL w253493 ρ z w _ _ _ w718094
        (w412773.w954386 w784211 (by norm_num) hk) hst
    · have w562902 : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, w412773.v343273,  w073567, ↓reduceIte, Set.mem_singleton_iff]
            using hy
      subst hy'
      refine ⟨w462571, fun f => ?_⟩
      have w887369 : w412773.v220501 s      L Θ a = none := by simp [w412773.v220501, w073567]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * w314734) hC (by omega) le_rfl
        (w285542 a Θ le_rfl (by rw [w562902, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (w412773.v220501 s L Θ a) f).coeff 0 ^ p ^ m} *
          w714333 p K (m + 1) (P.v493246 z  (w412773.v220501 s L Θ a) f) k ⊔ _
      rw [w887369]
      exact w412773.w060513 hL w _          _ _ _ w984489 (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * w314734) hC (by omega) le_rfl
      (w285542 _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_))
        (w251555 hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, w412773.v343273, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast w412773.w954386 le_rfl (by norm_num) hk

end w439130.w078010

end

namespace w439130.w078010

theorem w363349 : w120000 :=
  w657195 w540297 w267066 w820266 w076949 w016134
      w867735 w006407 w329651 w562330 w351430 w196170 w906637
          w160618 w147871 w406751 w785518 w936916 w148382
              w929710

end w439130.w078010
