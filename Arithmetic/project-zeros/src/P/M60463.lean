module
public import P.M50558
public import P.M18810
public import P.M13231
public import P.M05742
public import P.M57608
public import P.M01645
public import P.M90316
public import P.M10674
public import P.M47207
public import P.M73837
public import P.M01722

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.w685658

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

theorem w966956 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {w499190 : ℝ≥0} {J : Set ℝ}
    (w513829 : MeasurableSet J) (w337794 : J ⊆ Set.Ici (2 * (w499190 : ℝ)) ∩ v383305 p) :
    dist (v812354 p (w747023 p) (fun x => w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) •
        v993865 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (v253188 (w812163 p x))) (v617641.v500975 p (some 0)))
      (w883580.Cone.v896483 S n (fun _ : Fin (r + 1) =>
        (w499190 * r) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) Z) ^ 2 ≤
      (r + 1) * r ^ 2 * n * Real.log p := by
  classical
  set I : ℝ := w025060 p (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0)))
    (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set z : OnePoint (ZMod p) → W.M.F := fun x => w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) •
    v993865 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (v253188 (w812163 p x)) with hz
  set X := w883580.Cone.v896483 S n (fun _ : Fin (r + 1) =>
    (w499190 * r) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) Z with hX
  set s := v617641.v500975 p (some 0)
  have h1 := w805989 S hW hn hp w512847 w513829 w337794 (Z' := fun _ : w131897 => ()) (v724198.w873154 w512847.1)
    (y := fun _ => 0) (fun _ _ => v887503.w918122 _) s
  simp only [w903466.w360789, w714229.w971349, w903466.w986523] at h1
  have h3 : n * w499190 ^ 2 * r * I * 2 * (r * (r + 1) / 2) ≤ w530770 (v812354 p (w747023 p) z s) X := by
    refine le_trans (le_of_eq ?_) (w516692 (w747023 p) z s X)
    rw [Finset.sum_congr rfl fun x _ => w224091 S w513829 w512847 _ w499190 _,
      w923632 (fun k => (n : ℝ) * ((w499190 * (v599770 k).toNNReal : ℝ≥0) : ℝ) * w499190 * r * I * (r * (r + 1) / 2))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (w835368.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, w835368.2]
    ring
  rw [w903466.v758105, ← w903466.w206583 X, hX, w690996 S w513829 w512847 w499190]
  push_cast at h1 h3 ⊢
  nlinarith

private theorem w515181 {κ : ℕ} (f : Fin κ → Fin κ → ℝ) (hf : ∀ k l, k ≠ l → f k l = 0) :
    ∑ k, ∑ l, f k l = ∑ k, f k k :=
  Finset.sum_congr rfl fun k _ =>
    Finset.sum_eq_single k (fun l _ hl => hf k l (Ne.symm hl)) (by simp)

theorem w192633 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {w499190 : ℝ≥0} {J : Set ℝ}
    (w513829 : MeasurableSet J) (w337794 : J ⊆ Set.Ici (2 * (w499190 : ℝ)) ∩ v383305 p) :
    dist (v812354 p (w747023 p) (fun x => w381257 Finset.univ fun k : Fin κ =>
        w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) • v993865 r n (J.indicator fun _ => (1 : ℝ≥0)))
          (fun ω => Z ω k) (v253188 (w812163 p x))) (v617641.v500975 p (some 0)))
      (w381257 Finset.univ fun k : Fin κ => w883580.Cone.v896483 S n (fun _ : Fin (r + 1) =>
        (w499190 * r) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) fun ω => Z ω k) ^ 2 ≤
      κ * ((r + 1) * r ^ 2 * n * Real.log p) := by
  classical
  set I : ℝ := w025060 p (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0)))
    (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set c : w228079 r := fun _ => (w499190 * r) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0)) with hc
  have w251034 : w192414 n c := fun _ => w853247 w513829 _
  have w806963 : ∀ k, w369767 fun ω => Z ω k := fun k => ((w834876 (E := fun k ω => Z ω k)).1 w512847).1 k
  set L : Fin κ → OnePoint (ZMod p) → W.M.F := fun k x =>
    w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) • v993865 r n (J.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (v253188 (w812163 p x)) with hL
  set w975236 : Fin κ → W.M.F := fun k => w883580.Cone.v896483 S n c fun ω => Z ω k with w123109
  set s0 := v617641.v500975 p (some 0)
  choose ℒ w900957 hmem w118788 using fun w => w177301 S w512847 w
  have w178899 : ∀ k w, w975236 k = w497057 S n c (fun ω => Z ω k) w := fun k w =>
    (w974247 S w251034 (fun _ => rfl) (w806963 k) w).symm
  have w332425 : ∀ k x, L k x ∈ ℒ (v253188 (w812163 p x)) := fun k x => hmem _ _ (w312960 w513829 _) k
  have w080721 : ∀ k w, w975236 k ∈ ℒ w := fun k w => by rw [w178899 k w]; exact hmem w c w251034 k
  set B : ℝ := n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * w499190) ^ 2 * I) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ I := by
      rw [hI, ← w397829]
      exact setIntegral_nonneg w883580.Cone.w196528 fun μ _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    positivity
  have hnorm : ∀ t : Finset (Fin κ),
      w225675 (v812354 p (w747023 p) (fun x => w381257 t fun k => L k x) s0) ^ 2 ≤ t.card * B := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simp only [w715694, w714229.w971349, w903466.w986523, Finset.card_empty]
      simp
    · intro a t ha ih
      have hsplit : (fun x => w381257 (insert a t) fun k => L k x) =
          fun x => L a x ⊞₂ w381257 t fun k => L k x := by
        funext x
        exact w665105 (w900957 (v253188 (w812163 p x))) ha fun k _ => w332425 k x
      have hind : Indep (fun ω => Z ω a) fun ω (k : t) => Z ω k :=
        w369767.w589678 (E := fun k ω => Z ω k) w512847 (i := Subtype.val) fun k h => ha (h ▸ k.2)
      have hfix : ∀ v ∈ w747023 p, v050344 (fun ω (k : t) => Z ω k) (w381257 t fun k => L k v) := by
        intro v _ g hg
        rw [w093033]
        refine w660159 fun k hk => ?_
        refine v050344.mono (w119199 S (w312960 w513829 _) (w806963 k) _) (fun ω ω' h => ?_) g hg
        exact congrFun h ⟨k, hk⟩
      have h := w805989 S hW hn hp (w806963 a) w513829 w337794 hind hfix s0
      rw [hsplit, Finset.card_insert_of_notMem ha]
      calc w225675 (v812354 p (w747023 p) (fun x => L a x ⊞₂ w381257 t fun k => L k x) s0) ^ 2
          ≤ B + w225675 (v812354 p (w747023 p) (fun x => w381257 t fun k => L k x) s0) ^ 2 := h
        _ ≤ ((t.card + 1 : ℕ) : ℝ) * B := by push_cast; nlinarith [ih]
  have hX2 : w530770 (w381257 Finset.univ w975236) (w381257 Finset.univ w975236) =
      κ * ((r + 1) * (n * (((r : ℝ) * w499190) ^ 2 * I))) := by
    rw [(w900957 (v253188 0)).w456797 (fun k _ => w080721 k _) (fun k _ => w080721 k _),
      w515181 _ fun k l w794563 => by rw [w178899 k (v253188 0), w178899 l (v253188 0)]; exact w118788 _ c c w251034 w251034 k l w794563]
    simp only [w123109, hc, w690996 S w513829 (w806963 _) w499190, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have w786343 : ∀ x, w530770 (w381257 Finset.univ fun k => L k x) (w381257 Finset.univ w975236) =
      κ * (n * (w499190 * (v599770 (w812163 p x)).toNNReal : ℝ≥0) * w499190 * r * I * (r * (r + 1) / 2)) := fun x => by
    rw [(w900957 (v253188 (w812163 p x))).w456797 (fun k _ => w332425 k x) (fun k _ => w080721 k _),
      w515181 _ fun k l w794563 => by
        rw [w178899 l (v253188 (w812163 p x))]; exact w118788 _ _ c (w312960 w513829 _) w251034 k l w794563]
    simp only [hL, w123109, hc, w224091 S w513829 (w806963 _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h3 : κ * (n * w499190 ^ 2 * r * I * 2 * (r * (r + 1) / 2)) ≤
      w530770 (v812354 p (w747023 p) (fun x => w381257 Finset.univ fun k => L k x) s0) (w381257 Finset.univ w975236) := by
    refine le_trans (le_of_eq ?_) (w516692 (w747023 p) _ s0 _)
    rw [Finset.sum_congr rfl fun x _ => w786343 x, w923632 (fun k => (κ : ℝ) *
      (n * ((w499190 * (v599770 k).toNNReal : ℝ≥0) : ℝ) * w499190 * r * I * (r * (r + 1) / 2)))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (w835368.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, w835368.2]
    ring
  have h1 := hnorm Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [w903466.v758105, ← w903466.w206583 (w381257 Finset.univ w975236), hX2]
  push_cast at h1 h3 ⊢
  nlinarith

end w920300.Filter
