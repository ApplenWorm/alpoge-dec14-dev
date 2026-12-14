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

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : w441728 → w049791 → ℕ → Prop}

lemma w418758.mono {𝒜 c nR N K w370372 s w974855 Φ c' w972062 N' K' w631926 w328840 Φ'} (h : w418758 𝒜 c D nR N K w370372 s w974855 Φ) (hc : c ≤ c')
    (hR : nR ≤ w972062) (hN : N ≤ N') (hK : K ≤ K') (hY : w370372 ≤ w631926) (hX : w974855 ≤ w328840) (hΦ : Φ ≤ Φ') :
    w418758 𝒜 c' D w972062 N' K' w631926 s w328840 Φ' := by
  obtain ⟨X, _, _, π, Ψ, w273347, ⟨Y, _, e, w604643, comm⟩, state, w250974⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, w273347.trans hX, ⟨Y, _, e, w604643.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    w250974.trans hΦ⟩

lemma w418758.w900288 {𝒜 c nR N K w370372 s w974855 Φ} (h : w418758 𝒜 c D nR N K w370372 s w974855 Φ) : 0 ≤ w974855 := by
  obtain ⟨X, _, _, _, _, w273347, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) w273347

lemma w418758.up {𝒜 c q nR N K w370372 s w974855 Φ} (h : w418758 𝒜 c D nR N K w370372 s w974855 Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    w418758 (𝒜.up q) 0 D nR N K w370372 s w974855 Φ := by
  obtain ⟨X, _, _, π, Ψ, w273347, sym, state, w250974⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, w273347, sym, state.up hK hq, w250974⟩

lemma w892357.w221122 (𝒜 : w892357) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [w892357.next, Nat.add_assoc]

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
    w418758 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * w370372) s (w * w974855) (l * Φ + c' * w974855 ^ 2)

lemma w058090 {e l w} : w737117 hyp D D' e l w ↔ ∀ c, ∃ c' f, w359270 hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K w370372 s B w974855 Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K w370372 s B w974855 Φ ok hy hk sd.load sd.w457248 sd.nodes hΦ sd.index sd.size sd.w797592
  · intro 𝒜 nR N K w370372 s B w974855 Φ ok hy hk h1 h2 h3 hΦ h4 h5 w911673
    exact h 𝒜 nR N K w370372 s B w974855 Φ ok hy hk ⟨h1, h2, h3, h4, h5, w911673⟩ hΦ

namespace w286937
variable {𝒜 : w892357} {t c nR K w370372 s s' B : ℕ} {w974855 : ℝ}

lemma w476815 (h : w286937 𝒜 t nR K w370372 s B w974855) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma w232403 (h : w286937 𝒜 t nR K w370372 s B w974855) (hc : c ≤ t) : c * w370372 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.w457248

lemma w299399 (h : w286937 𝒜 t nR K w370372 s B w974855) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma w952150 (h : w286937 𝒜 t nR K w370372 s B w974855) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.v115716 c ≤ 𝒜.nb := (Nat.mul_le_mul hn (w881320 hc)).trans h.size

lemma w339642 (h : w286937 𝒜 t nR K w370372 s B w974855) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ w974855 :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.w797592

lemma w633090 (h : w286937 𝒜 t nR K w370372 s B w974855) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ w974855 := by
  simpa using h.w339642 ht

lemma mono (h : w286937 𝒜 t nR K w370372 s B w974855) (hc : c ≤ t) (hs : s ≤ s') : w286937 𝒜 c nR K w370372 s' B w974855 where
  load := h.w476815 hc
  w457248 := (h.w232403 hc).trans_le (v638756 hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.w952150 (by gcongr) hc
  w797592 := h.w339642 hc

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
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace w749923
variable {l l' w : ℝ} {a b m t : ℕ} (h : w749923 l l' w a b m t)
include h

lemma w289836 (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma w839777 (w370372 : ℕ) : b * (a * w370372) ≤ t * w370372 := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma v708517 (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma w299399 (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.v708517 B)) _

lemma v992182 {𝒜 : w892357} {nR K w370372 s B : ℕ} {w974855 : ℝ} (sd : w286937 𝒜 t nR K w370372 s B w974855) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ w974855) :
    w286937 (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * w370372) s (m * B) (w * w974855) where
  load := (h.w289836 K).trans_lt sd.load
  w457248 := (h.w839777 w370372).trans_lt sd.w457248
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.w299399 nR B 𝒜.z).trans sd.index
  size := sd.w952150 ((Nat.le_add_left _ _).trans (h.v708517 B)) ((Nat.le_add_left _ _).trans h.load)
  w797592 := by
    have w797592 := sd.w797592
    push_cast at w797592 ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.w797592 (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * w974855 := mul_le_mul_of_nonneg_left w797592 hw0

lemma w157361 {B : ℕ} {w974855 Φ : ℝ} (hl : 0 ≤ l) (w966046 : 0 ≤ w974855) (hX : w974855 ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * w974855 ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * w974855 ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.w319290.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma w201443 {w974855 Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ w974855) :
    l' * (l * Φ + a * w974855 ^ 2) + b * (w * w974855) ^ 2 ≤ l' * l * Φ + t * w974855 ^ 2 := by
  have w167091 : w * w974855 ≤ w974855 := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.w250974
  calc l' * (l * Φ + a * w974855 ^ 2) + b * (w * w974855) ^ 2 = l' * l * Φ + (a * l' * w974855 ^ 2 + b * (w * w974855) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * w974855 ^ 2 + b * w974855 ^ 2) := by gcongr; exact h.w464261
    _ = l' * l * Φ + (a * m + b) * w974855 ^ 2 := by ring
    _ ≤ l' * l * Φ + t * w974855 ^ 2 := by gcongr

end w749923

lemma w359270.v419109 (c : ℕ) : w359270 hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K w370372 s B w974855 Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma w359270.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : w359270 hyp D D' e l w c a f)
    (h' : w359270 hyp D' D'' e' l' w' a b g) (hc : w749923 l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : w359270 hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K w370372 s B w974855 Φ ok hy hk sd hΦ H
  have hX := H.w900288
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K w370372 (s + g) B w974855 Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.v992182 sd e hw0 hw hX) (hc.w157361 hl hX sd.nodes hΦ) first
  rw [w892357.w221122] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.w299399 ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.v708517 B) _)) (hc.w289836 K) (hc.w839777 w370372)
    (mul_assoc ..).ge (hc.w201443 hw0 hw hX)

end
end w357961.v810778.v900361
