module

public import P.M07105

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D'']
  {hyp : w441728 → w049791 → ℕ → Prop}

lemma w418758.mono {𝒜 c nR N K w370372 s w974855 Φ c' w972062 N' K' w631926 w328840 Φ'}
    (h : w418758 𝒜 c D nR N K w370372 s w974855 Φ) (hc : c ≤ c') (hR : nR ≤ w972062) (hN : N ≤ N') (hK : K ≤ K')
    (hY : w370372 ≤ w631926) (hX : w974855 ≤ w328840) (hΦ : Φ ≤ Φ') :
    w418758 𝒜 c' D w972062 N' K' w631926 s w328840 Φ' := by
  obtain ⟨X, _, hn, π, Ψ, h1, ⟨Y, _, eq, hY', hs⟩, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1.trans hX, ⟨Y, _, eq, hY'.trans hY, hs⟩, h3.mono hc hR hN hK le_rfl,
    h4.trans hΦ⟩

lemma w418758.w900288 {𝒜 c nR N K w370372 s w974855 Φ} (h : w418758 𝒜 c D nR N K w370372 s w974855 Φ) : 0 ≤ w974855 := by
  obtain ⟨X, _, _, π, Ψ, h1, -⟩ := h
  exact (Nat.cast_nonneg _).trans h1

lemma w418758.up {𝒜 c q nR N K w370372 s w974855 Φ} (h : w418758 𝒜 c D nR N K w370372 s w974855 Φ) (hK : K < 𝒜.z)
    (hq : 2 * c + 412 ≤ q) :
    w418758 (𝒜.up q) 0 D nR N K w370372 s w974855 Φ := by
  obtain ⟨X, _, hn, π, Ψ, h1, h2, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1, h2, h3.up hK hq, h4⟩

lemma w892357.w221122 (𝒜 : w892357) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp [add_assoc]

structure w286937 (𝒜 : w892357) (c nR K w370372 s B : ℕ) (w974855 : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  w457248 : c * w370372 < 2 ^ s
  nodes : w974855 ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.v115716 c ≤ 𝒜.nb
  w797592 : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ w974855

def w359270 (hyp : w441728 → w049791 → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : w892357) nR N K w370372 s (B : ℕ) (w974855 Φ : ℝ), 𝒜.v364617 → 𝒜.v724991 hyp → 𝒜.k + e ≤ 𝒜.km →
    w286937 𝒜 c' nR K w370372 s B w974855 → Φ ≤ B ^ 2 → w418758 𝒜 c D nR N K w370372 (s + f) w974855 Φ →
    w418758 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * w370372) s (w * w974855)
      (l * Φ + c' * w974855 ^ 2)

lemma w058090 {e l w} : w737117 hyp D D' e l w ↔ ∀ c, ∃ c' f, w359270 hyp D D' e l w c c' f := by
  constructor <;> intro h c <;> obtain ⟨c', f, h⟩ := h c <;>
    refine ⟨c', f, fun 𝒜 nR N K w370372 s B w974855 Φ h1 h2 h3 => ?_⟩
  · exact fun sd hΦ => h 𝒜 nR N K w370372 s B w974855 Φ h1 h2 h3 sd.1 sd.2 sd.3 hΦ sd.4 sd.5 sd.6
  · exact fun w087246 w105579 w358612 hΦ w862949 w343697 w330112 => h 𝒜 nR N K w370372 s B w974855 Φ h1 h2 h3 ⟨w087246, w105579, w358612, w862949, w343697, w330112⟩ hΦ

namespace w286937
variable {𝒜 : w892357} {t c nR K w370372 s s' B : ℕ} {w974855 : ℝ}

lemma w476815 (h : w286937 𝒜 t nR K w370372 s B w974855) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma w232403 (h : w286937 𝒜 t nR K w370372 s B w974855) (hc : c ≤ t) : c * w370372 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.w457248

lemma w299399 (h : w286937 𝒜 t nR K w370372 s B w974855) : nR ≤ 𝒜.nb :=
  (Nat.le_add_right _ _).trans h.index

lemma w952150 (h : w286937 𝒜 t nR K w370372 s B w974855) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.v115716 c ≤ 𝒜.nb :=
  (Nat.mul_le_mul hn (w881320 hc)).trans h.size

lemma w339642 (h : w286937 𝒜 t nR K w370372 s B w974855) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ w974855 :=
  le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hc) h.w797592

lemma w633090 (h : w286937 𝒜 t nR K w370372 s B w974855) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ w974855 :=
  le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (𝒜.z * 𝒜.σ₁) ht) h.w797592

lemma mono (h : w286937 𝒜 t nR K w370372 s B w974855) (hc : c ≤ t) (hs : s ≤ s') :
    w286937 𝒜 c nR K w370372 s' B w974855 :=
  ⟨h.w476815 hc, (h.w232403 hc).trans_le (Nat.pow_le_pow_right two_pos hs), h.nodes,
    le_trans (by gcongr) h.index,
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (w881320 hc)).trans h.size,
    h.w339642 hc⟩

end w286937

structure w749923 (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  w319290 : l + a ≤ m
  w464261 : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  w250974 : a * m + b ≤ t
  w797592 : b ≤ w * t

lemma w971731 {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, w749923 l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  obtain ⟨t, ht⟩ : ∃ t, t = a * b + b + (a + b * m) + (a * m + b) + u := ⟨_, rfl⟩
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hut : (u : ℝ) ≤ t := by exact_mod_cast (by omega : u ≤ t)
  rw [div_le_iff₀ hw] at hu
  exact ⟨m, t, by exact_mod_cast (by linarith : (1 : ℝ) ≤ m), by linarith, by linarith, by omega,
    by omega, by omega, by nlinarith⟩

namespace w749923
variable {l l' w : ℝ} {a b m t : ℕ} (h : w749923 l l' w a b m t)
include h

lemma w289836 (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) h.load, Nat.zero_le (b * K)]

lemma w839777 (w370372 : ℕ) : b * (a * w370372) ≤ t * w370372 := by
  calc b * (a * w370372) = (a * b) * w370372 := by ring
    _ ≤ t * w370372 := Nat.mul_le_mul_right _ (by   have := h.load; omega)

lemma v708517 (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  calc a * B + b * (m * B) = (a + b * m) * B := by ring
    _ ≤ t * B := Nat.mul_le_mul_right _ h.count

lemma w299399 (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  calc nR + a * B * z + b * (m * B) * z = nR + (a * B + b * (m * B)) * z := by ring
    _ ≤ nR + t * B * z := Nat.add_le_add_left (Nat.mul_le_mul_right z (h.v708517 B)) nR

lemma v992182 {𝒜 : w892357} {nR K w370372 s B : ℕ} {w974855 : ℝ} (sd : w286937 𝒜 t nR K w370372 s B w974855) (e : ℕ)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ w974855) :
    w286937 (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * w370372) s (m * B) (w * w974855) := by
  refine ⟨(h.w289836 K).trans_lt sd.load, (h.w839777 w370372).trans_lt sd.w457248,
    (mul_le_of_le_one_left hX hw).trans
      (sd.nodes.trans (by exact_mod_cast Nat.le_mul_of_pos_left B h.one_le)),
    (h.w299399 nR B 𝒜.z).trans sd.index,
    sd.w952150 (by have := h.v708517 B; omega) (by have := h.load; omega), ?_⟩
  show ((b * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ w * w974855
  have h1 := mul_le_mul_of_nonneg_left sd.w797592 hw0
  have h2 := mul_le_mul_of_nonneg_right h.w797592 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
  push_cast at h1 ⊢
  linarith

lemma w157361 {B : ℕ} {w974855 Φ : ℝ} (hl : 0 ≤ l) (w966046 : 0 ≤ w974855) (hX : w974855 ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * w974855 ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  push_cast
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  linarith [mul_le_mul_of_nonneg_left hΦ hl,
    mul_le_mul_of_nonneg_right h.w319290 (sq_nonneg (B : ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w966046 hX 2) a.cast_nonneg,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hm two_ne_zero) (sq_nonneg (B : ℝ))]

lemma w201443 {w974855 Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ w974855) :
    l' * (l * Φ + a * w974855 ^ 2) + b * (w * w974855) ^ 2 ≤ l' * l * Φ + t * w974855 ^ 2 := by
  have w694113 : ((a * m + b : ℕ) : ℝ) ≤ t := by exact_mod_cast h.w250974
  push_cast at w694113
  linarith [mul_le_mul_of_nonneg_right h.w464261 (by positivity : (0 : ℝ) ≤ a * w974855 ^ 2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0 hX) (mul_le_of_le_one_left hX hw) 2)
      b.cast_nonneg, mul_le_mul_of_nonneg_right w694113 (sq_nonneg w974855)]

end w749923

lemma w359270.v419109 (c : ℕ) : w359270 hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K w370372 s B w974855 Φ _ _ _ _ _ hP
  exact hP.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (one_mul w974855).ge
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))

lemma w359270.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : w359270 hyp D D' e l w c a f)
    (h' : w359270 hyp D' D'' e' l' w' a b g) (hc : w749923 l l' w a b m t) (hl : 0 ≤ l)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) : w359270 hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K w370372 s B w974855 Φ hO hH hk sd hΦ hP
  have w966046 := hP.w900288
  have h1 := h 𝒜 nR N K w370372 (s + g) B w974855 Φ hO hH (by omega) (sd.mono (by have := hc.count; omega)
    (Nat.le_add_right s g)) hΦ (by rwa [add_assoc])
  have h2 := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ hO hH (by show 𝒜.k + e + e' ≤ 𝒜.km; omega)
    (hc.v992182 sd e hw0 hw w966046) (hc.w157361 hl w966046 sd.nodes hΦ) h1
  rw [← w892357.w221122]
  exact h2.mono (by have := hc.load; omega) (hc.w299399 nR B 𝒜.z)
    (by have := hc.v708517 B; omega) (hc.w289836 K) (hc.w839777 w370372) (mul_assoc _ _ _).symm.le
    (hc.w201443 hw0 hw w966046)

end
end w357961.v810778.v900361
