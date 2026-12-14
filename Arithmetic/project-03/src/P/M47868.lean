import P.M79823
import P.M65050

noncomputable section
namespace w439130.w611278.w960669.w502200
open w242173.K w595962 Matrix Complex MvPolynomial w439130.w611278

variable {g M : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : v818345 (Fin g)} {κ : ℂ}

def w917680 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (z : Fin g → ℂ) : ℂ :=
  ∑' l, ex (2 * (w356441 a l ⬝ᵥ z)) * term Ω a l

theorem w732814 (h : Ω.IsSymm) (c a : V (Fin g)) :
    v159054 1 c (w385834 Ω) a = ex (w040329 a.1 ⬝ᵥ w443008 Ω a) * w917680 Ω c (w443008 Ω a) := by
  rw [v159054, ofReal_one, one_mul, ← w722466 h, w197430, w917680, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun l => by simp only [Option.elim, one_mul]; rw [w891065 h c a l]

theorem w193570 (s : Multiset (Fin g)) (z : Fin g → ℂ) (b : w529675 (Fin g) M) :
    w970752 s M Ω z b = w855666 b * ∑' l, w223043 s (fun j => (l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M) *
      (ex (2 * (w356441 (v749107 b) l ⬝ᵥ z)) * term Ω (v749107 b) l) := by
  rw [w970752, w909634, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (((l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = w356441 (v749107 b) l := by
    funext j; simp [w356441, v749107]
  have k : 2 * (w356441 (v749107 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M) =
      w040329 (v749107 b).1 ⬝ᵥ w040329 (v749107 b).2 + (fun i => 2 * (l i : ℂ) + (v749107 b).1 i) ⬝ᵥ w040329 (v749107 b).2 := by
    simp only [dotProduct, w356441, w040329, v749107, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have k' : (w356441 (v749107 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) =
      w356441 (v749107 b) l ⬝ᵥ z + w356441 (v749107 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  simp only [w745677]
  rw [e, w855666, term, ← w340837, mul_left_comm, ← w340837, ex, k']
  congr 2
  linear_combination (Real.pi * I : ℂ) * k

theorem w767173 (z : Fin g → ℂ) (b : w529675 (Fin g) M) :
    w970752 0 M Ω z b = w855666 b * w917680 Ω (v749107 b) z := by
  rw [w193570, w917680]
  simp [w223043]

theorem w686837 (j : Fin g) (b : w529675 (Fin g) M) :
    w970752 {j} M Ω 0 b = w855666 b * w324956 Ω (v749107 b) (some j) := by
  rw [w193570, w197430]
  congr 1
  refine tsum_congr fun l => ?_
  simp [w223043, w356441, v749107, w340790]

theorem w814401 (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (j : Option (Fin g)) :
    w324956 Ω (a + w502884 l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (w502884 l)) * w324956 Ω a j := by
  rw [w197430, w197430, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (w356441 a n) * term Ω a n),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : w356441 (a + w502884 l) n = w356441 a (n + l.1) := by
    funext i; simp [w356441, w502884]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + w502884 l).1 i) ⬝ᵥ w040329 (a + w502884 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (w502884 l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ w040329 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, w040329, w502884, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← w340837, ← add_assoc, w340837 _ (2 * _),
    w347996, mul_one, add_left_comm]

theorem w269022 (h : W.IsSymm) (c a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    v159054 1 (c + w502884 l) (w385834 W) a = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym c (w502884 l)) * v159054 1 c (w385834 W) a := by
  have e := w833951 (Ω := W) (a + c) l none
  rw [w279448 h, w279448 h] at e
  rw [v159054, v159054, ← add_assoc, e, ← mul_assoc, ← mul_assoc, ← w561525.w958366, ← w561525.w958366]
  congr 2
  rw [w561525.w728276, w561525.w728276, w561525.w129431 (w502884 l) a]
  push_cast
  ring

theorem w728661 (T : v818345 (Fin g)) (hM : M ≠ 0) (h₄ : 4 ∣ M) :
    ∃ (s : v697191 g M) (l : w529675 (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)), (∀ b,
      T.map (v749107 b) + v422919 2 T.w755921 = v749107 (s.map b) + w502884 (l b) ∧
      s.phase b = w855666 b * ex (sym (v422919 2 T.w755921) (T.map (v749107 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (v749107 (s.map b)) (w502884 (l b))) / w855666 (s.map b)) ∧
      ∀ b, v154270 (M / 2) (v749107 b) 0 → v154270 (M / 2) (v749107 (s.map b)) 0 := by
  have h₂ : Even M := (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄))
  obtain ⟨γ, hγ, hφ⟩ := T.w849549
  have h₁ (b : w529675 (Fin g) M) : ∃ (b' : w529675 (Fin g) M) (l : _), γ.map (v749107 b) = v749107 b' + w502884 l := by
    obtain ⟨b', l, e⟩ := (((γ.w819990 M _ _).2 (w397813 hM dvd_rfl b)).trans
      (γ.map_zero.w955924 h₂ hM)).w828406 hM
    exact ⟨b', l, by simpa [v422919, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : v154270 1 (γ.map (v749107 b)) (v749107 (σ b)) := ⟨l b, by simp [hσ, v422919]⟩
  refine ⟨⟨σ, fun b => w855666 b * γ.phase (v749107 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (v749107 (σ b)) (w502884 (l b))) /
    w855666 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, l,
      fun b => ⟨by rw [← hγ, hσ], by dsimp only; rw [hφ]⟩, fun b hb => ?_⟩
  · obtain ⟨b', e⟩ := γ.w936063 hM h₂ (w397813 hM dvd_rfl b)
    exact ⟨b', w811532 ((h₃ b').symm.trans e)⟩
  · have k (b : w529675 (Fin g) M) : w855666 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, w864774, one_pow]
    have k' : γ.phase (v749107 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, w561525.w971033, ← v422919, γ.w033751 M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, w910223 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.w819990 4 _ _).1 (hq.trans (γ.map_zero.w955924 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.v873494 two_ne_zero (one_dvd 2)).trans ((γ.w819990 2 _ _).2 hc)⟩
  · have hM2 : M / 2 ≠ 0 := by omega
    have hE : Even (M / 2) := even_iff_two_dvd.2 (Nat.dvd_div_of_mul_dvd (by simpa using h₄))
    exact ((h₃ b).symm.v873494 hM2 (one_dvd _)).trans
      (((γ.w819990 (M / 2) _ _).2 hb).trans (γ.map_zero.w955924 hE hM2))

theorem w415279 (hM : 0 < M) (h₂ : 2 ∣ M) (b : w529675 (Fin g) M) :
    (∀ j, Even (b.1 j : ℕ) ∧ Even (b.2 j : ℕ)) ↔ v154270 (M / 2) (v749107 b) 0 := by
  obtain ⟨k, rfl⟩ := h₂
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show 2 * k / 2 = k by omega]
  constructor
  · intro h
    refine ⟨(fun j => ((b.1 j : ℕ) / 2 : ℕ), fun j => ((b.2 j : ℕ) / 2 : ℕ)), ?_⟩
    have e (x : ℕ) (hx : Even x) : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (((x / 2 : ℕ) : ℤ) : ℝ) := by
      have h2 : ((x / 2 : ℕ) : ℝ) * 2 = x := by exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.1 hx)
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ← h2]
      field_simp
    ext j
    · simpa [v749107, v422919, w502884] using e _ (h j).1
    · simpa [v749107, v422919, w502884] using e _ (h j).2
  · rintro ⟨l, hl⟩ j
    have e (x : ℕ) (m : ℤ) (hx : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (m : ℝ)) : Even x := by
      have h1 : (x : ℝ) = 2 * m := by
        push_cast at hx
        field_simp at hx
        linarith
      have h2 : (x : ℤ) = 2 * m := by exact_mod_cast h1
      exact Int.even_coe_nat x |>.1 ⟨m, by omega⟩
    exact ⟨e _ (l.1 j) (by simpa [v749107, v422919, w502884] using congrFun (congrArg Prod.fst hl) j),
      e _ (l.2 j) (by simpa [v749107, v422919, w502884] using congrFun (congrArg Prod.snd hl) j)⟩

def w741599 (T : v818345 (Fin g)) (Ω W : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : ℂ :=
  w040329 (T.map a).1 ⬝ᵥ w443008 W (T.map a) - w040329 a.1 ⬝ᵥ w443008 Ω a

theorem w576897 (w976298 : Ω.IsSymm) (hW : W.IsSymm) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, w443008 W (T.map a) = A *ᵥ w443008 Ω a) {a a' : V (Fin g)} (ha : w443008 Ω a' = I • w443008 Ω a) :
    w741599 T Ω W a' = -w741599 T Ω W a := by
  let β : V (Fin g) → V (Fin g) → ℂ := fun x y => w040329 (T.map x).1 ⬝ᵥ w443008 W (T.map y) - w040329 x.1 ⬝ᵥ w443008 Ω y
  have hβ (x y : V (Fin g)) : β x y = (w040329 (T.map x).1 ᵥ* A - w040329 x.1) ⬝ᵥ w443008 Ω y := by
    simp only [β, hA, dotProduct_mulVec, sub_dotProduct]
  have hsym (x y : V (Fin g)) : β x y = β y x := by
    simp only [β]
    rw [w080561 hW (T.map x) (T.map y), w080561 w976298 x y, T.sym_map]
    ring
  calc w741599 T Ω W a' = β a' a' := rfl
    _ = (w040329 (T.map a').1 ᵥ* A - w040329 a'.1) ⬝ᵥ (I • w443008 Ω a) := by rw [hβ, ha]
    _ = I * β a' a := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = I * β a a' := by rw [hsym]
    _ = I * ((w040329 (T.map a).1 ᵥ* A - w040329 a.1) ⬝ᵥ (I • w443008 Ω a)) := by rw [hβ, ha]
    _ = I * (I * β a a) := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = -w741599 T Ω W a := by rw [← mul_assoc, I_mul_I, neg_one_mul]; rfl

section w403676
variable {s : v697191 g M} {l : w529675 (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)}
  (hs : ∀ b, T.map (v749107 b) + v422919 2 T.w755921 = v749107 (s.map b) + w502884 (l b) ∧
      s.phase b = w855666 b * ex (sym (v422919 2 T.w755921) (T.map (v749107 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (v749107 (s.map b)) (w502884 (l b))) / w855666 (s.map b))
include hs

theorem w918198 (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W) (a : V (Fin g)) (b : w529675 (Fin g) M) :
    w970752 0 M Ω (w443008 Ω a) b =
      κ * s.phase b * ex (w741599 T Ω W a) * w970752 0 M W (w443008 W (T.map a)) (s.map b) := by
  have e := h.w911380 (v749107 b) a
  rw [(hs b).1, w269022 hW.1, w732814 hW.1, w732814 w976298.1] at e
  have hq : ex (w741599 T Ω W a) * ex (w040329 a.1 ⬝ᵥ w443008 Ω a) = ex (w040329 (T.map a).1 ⬝ᵥ w443008 W (T.map a)) := by
    rw [← w340837, w741599, sub_add_cancel]
  rw [← hq] at e
  have n0 : w855666 (s.map b) ≠ 0 := w561525.w714227 _
  rw [w767173, w767173, (hs b).2]
  apply mul_left_cancel₀ (w384488 (w040329 a.1 ⬝ᵥ w443008 Ω a))
  field_simp
  linear_combination (w855666 b) * e

theorem w783685 (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W) (b : w529675 (Fin g) M) :
    w667951 M Ω b = κ * s.null W b := by
  have p0 (X : Matrix (Fin g) (Fin g) ℂ) : w443008 X (0 : V (Fin g)) = 0 := by
    funext i; simp [w443008, w040329, mulVec, dotProduct]
  have e := w918198 hs h w976298 hW 0 b
  rw [map_zero, p0, p0, w741599, map_zero, p0, p0, dotProduct_zero, sub_zero, w340790,
    mul_one] at e
  rw [w667951, w639509, e, v697191.null, w667951,
    w639509]
  ring

theorem w160465 (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, w443008 W (T.map a) = A *ᵥ w443008 Ω a) (e : w529675 (Fin g) M) (j : Fin g) :
    w970752 {j} M Ω 0 e = κ * s.phase e * ∑ i, w970752 {i} M W 0 (s.map e) * A i j := by
  have n0 : w855666 (s.map e) ≠ 0 := w561525.w714227 _
  rw [w686837, h.w625662 w976298 hW hA, (hs e).1]
  simp only [w814401, w686837, (hs e).2, mul_assoc, ← Finset.mul_sum]
  field_simp

theorem w478163 (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, w443008 W (T.map a) = A *ᵥ w443008 Ω a) (c : w529675 (Fin g) M × w529675 (Fin g) M) (z : Fin g → ℂ) :
    w970752 0 M Ω z c.1 * w970752 0 M Ω (I • z) c.2 = κ ^ 2 * s.phase c.1 * s.phase c.2 *
      (w970752 0 M W (A *ᵥ z) (s.map c.1) * w970752 0 M W (I • (A *ᵥ z)) (s.map c.2)) := by
  obtain ⟨P, hP⟩ := w976298.w867373
  obtain ⟨a, rfl⟩ : ∃ a, w443008 Ω a = z := ⟨P.symm z, by rw [← hP]; exact P.apply_symm_apply z⟩
  obtain ⟨a', ha'⟩ : ∃ a', w443008 Ω a' = I • w443008 Ω a := ⟨P.symm _, by rw [← hP]; exact P.apply_symm_apply _⟩
  have e1 := w918198 hs h w976298 hW a c.1
  have e2 := w918198 hs h w976298 hW a' c.2
  rw [hA] at e1
  rw [hA, ha', mulVec_smul] at e2
  have k : ex (w741599 T Ω W a) * ex (w741599 T Ω W a') = 1 := by
    rw [w576897 w976298.1 hW.1 hA ha', ← w340837, add_neg_cancel, w340790]
  rw [e1, e2]
  linear_combination (κ ^ 2 * s.phase c.1 * s.phase c.2 * w970752 0 M W (A *ᵥ w443008 Ω a) (s.map c.1) *
    w970752 0 M W (I • (A *ᵥ w443008 Ω a)) (s.map c.2)) * k

end w403676

end w439130.w611278.w960669.w502200
