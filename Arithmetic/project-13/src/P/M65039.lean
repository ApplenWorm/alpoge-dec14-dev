import P.M04379
import P.M16670

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One w439130.w906888
  w439130.w906888.w487073
open w351061 (ht w647290)

theorem w062836 (d n L : ℕ) : L < w476793 d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem w392438 (d n : ℕ) : ∀ s L, L ≤ (fun L => w476793 d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := w062836 d n L; omega : L ≤ w476793 d n L + d + 3).trans
        (w392438 d n s _)

theorem w087642 (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w330270 {σ : Type} {r g g' : ℕ} {𝓛 : v963597 σ r} (hg : g ≤ g') (h : 𝓛.v074912 g) :
    𝓛.v074912 g' :=
  ⟨h.1.trans hg, fun i => w586498 hg (h.2.1 i), fun i => w586498 hg (h.2.2 i)⟩

def v008273 (d : ℕ) : v963597 (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem w141953 (d g : ℕ) : (v008273 d).v074912 g :=
  ⟨by
    have : IsEmpty (v008273 d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [v008273], by simp [v008273]⟩, fun i => i.elim0⟩

theorem w668813 {k : Type} [Field k] (d : ℕ) (c : (v008273 d).γ → k) (a : Fin d → k) :
    w960950 (v008273 d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ w573381 _ => funext fun l => w573381 l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem w386223 {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (v008273 d).γ → k) :
    v319926 c = 1 := by
  have : IsEmpty (v008273 d).γ := (inferInstance : IsEmpty Empty)
  simp [v319926]

theorem w299948 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w980788 (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem w786316 {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (w513829 : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have w744651 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have w109557 : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ w109557]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) w744651
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem w113920 : w631774 := by
  intro hL hN w512847 hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have w026549 : ∀ B : ℕ, 1 ≤ w067547 B k := fun B => ((hL k).2 B).1
  have w572667 : ∀ B B' : ℕ, B ≤ B' → w067547 B k ≤ w067547 B' k :=
      fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := w299948 x₀
  have w279962 : 0 ≤ w647290 x₀ + w836812 F := add_nonneg (w293640 x₀) (w904142 F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (w647290 x₀ + w836812 F) := mul_nonneg (by positivity) w279962
  have S0 : 0 ≤ (w236386 d n : ℝ) * w067547 (w497112 d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [w026549 (w497112 d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (w647290 x₀ + w836812 F) +
      w236386 d n * w067547 (w497112 d n) k < ht x₀ := by
    simp only [w067547, w836812]; linarith
  have hX : ht x₀ / (n + 2) ≤ w481695 x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (w647290 x₀ + w836812 F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [w481695, div_le_iff₀ (by positivity)]
    linarith
  have w920414 : ∀ (s L : ℕ) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.v074912 (2 ^ 2 ^ L) → w960950 𝓛 c (w913974 k d x₀) →
      2 ^ 2 ^ (fun L => w476793 d n L + d + 3)^[s] L ≤ w497112 d n →
      (v075329 d n s L : ℝ) * (v319926 c + w067547 (w497112 d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ w240261 hst _ w513829
      have z := w512847 d k d (2 ^ 2 ^ L) 𝓛 c (w913974 k d x₀) le_rfl w240261 hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ v319926 c := by
        unfold v319926; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            w299948 (c i); linarith
      have : (v538031 d 3 (2 ^ 2 ^ L) : ℝ) * v319926 c ≤
          (v075329 d n 0 L : ℝ) * (v319926 c + w067547 (w497112 d n) k) := by
        rw [v075329]; exact mul_le_mul_of_nonneg_left (by linarith [w026549 (w497112 d n)])
            (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL w240261 hst hE w513829
      have hl := w062836 d n L
      have w571671 : (fun L => w476793 d n L + d + 3)^[s + 1] L =
          (fun L => w476793 d n L + d + 3)^[s] (w476793 d n L + d + 3) :=
              Function.iterate_succ_apply _ s L
      have w821798 : 2 ^ 2 ^ w476793 d n L ≤ w497112 d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := w392438 d n s (w476793 d n L + d + 3)
        rw [w571671]; omega
      have hc0 : 0 ≤ v319926 c := by
        unfold v319926; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            w299948 (c i); linarith
      have w160042 : 0 ≤ v319926 c + w067547 (w497112 d n) k := by linarith [w026549 (w497112 d n)]
      rw [v075329] at w513829
      have w585370 : (((2 * (2 ^ 2 ^ w476793 d n L + 1) ^ d * v075329 d n s (w476793 d n L + d + 3) + 2) ^
          2 ^ 2 ^ w476793 d n L : ℕ) : ℝ) * (v319926 c + w067547 (2 ^ 2 ^ w476793 d n L) k) ≤
              ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [w572667 _ _ w821798]) (Nat.cast_nonneg _)) w513829
      have rel := hS k F d n L (2 * (2 ^ 2 ^ w476793 d n L + 1) ^ d * v075329 d n s
          (w476793 d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 w240261 hst (by omega) hL hX w585370
      have w255919 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ w476793 d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨w172253, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ w476793 d n L) 𝓛 c (w913974 k d x₀) _
        (w330270 w255919 w240261) hst rel
      have w074002 := w980788 (v075329 d n s (w476793 d n L + d + 3))
          (2 ^ 2 ^ w476793 d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((v075329 d n s (w476793 d n L + d + 3) : ℝ) *
          (v319926 c + w067547 (w497112 d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ w160042) w513829
        exact_mod_cast w074002
      refine ih (w476793 d n L + d + 3) w172253 c' (by omega) (by omega)
        (w330270 (w087642 _ _) sz') st' (w571671 ▸ hE) (w786316 H0 hh' hJ2)
  refine w920414 d (d + n + 2) (v008273 d) (fun i => Empty.elim i) rfl le_rfl (w141953 _ _)
      (w668813 _ _ _)
    le_rfl ?_
  rw [w386223]
  have hF : (w236386 d n : ℝ) = 2 * v075329 d n d (d + n + 2) := by
    rw [w236386]; push_cast; ring
  have w085608 : (0 : ℝ) ≤ v075329 d n d (d + n + 2) := Nat.cast_nonneg _
  have := w026549 (w497112 d n)
  calc (v075329 d n d (d + n + 2) : ℝ) * (1 + w067547 (w497112 d n) k)
      ≤ v075329 d n d (d + n + 2) * (2 * w067547 (w497112 d n) k) :=
          mul_le_mul_of_nonneg_left (by linarith) w085608
    _ = w236386 d n * w067547 (w497112 d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end w439130.v274497

end

namespace w439130.v274497
open w439130.One w439130.V.v817492
open w351061 (w719260)

theorem w038460 {d n L : ℕ} (hL : d + 2 ≤ L) :
    w476793 d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have w182488 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [w476793, w289288, w006416]
  generalize (d + 3).factorial = f at w182488 fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) w182488]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left w182488 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring

theorem w078153 (d n L : ℕ) : L < w476793 d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem w620424 (d n s : ℕ) : ∀ L, L ≤ (fun L => w476793 d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := w078153 d n L; omega) (ih _)

theorem w692167 (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => w476793 d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (w038460 hL))

theorem w201310 (w727006 : w575420) {d L : ℕ} (hL : d + 2 ≤ L) :
    v538031 d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : v538031 d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) :=
      (w727006 d).2.1 (9 ^ 3) _
  have w831488 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have w354342 : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos w354342

theorem w713612 (w727006 : w575420) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    v075329 d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => w476793 d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [v075329, Function.iterate_zero_apply, add_zero]
    exact w201310 w727006 hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (w476793 d n L + d + 3) (by omega)
    have h₂ := w620424 d n s (w476793 d n L + d + 3)
    rw [v075329, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 =
        X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => w476793 d n L + d + 3)^[s] (w476793 d n L + d + 3) = X at h₁ h₂ ⊢
    generalize v075329 d n s (w476793 d n L + d + 3) = F at h₁
    generalize w476793 d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have w936943 : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP w936943 ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have w282145 : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have w660186 : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left w660186 _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem w475354 : w224391 := fun w727006 d n => by
  have hF := w713612 w727006 d n d (d + n + 2) (by omega)
  have hI := w692167 d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have w182488 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at w182488 fd
    have w586492 : 0 < g := by omega
    have w160042 : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos w586492 _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g w182488
    have w902116 : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos w586492 w586492)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) w160042
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w586492 (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * v075329 d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => w476793 d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => w476793 d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

end w439130.v274497
