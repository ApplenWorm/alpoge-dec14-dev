module
public import P.M10469
public import P.M29036

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial w439130.w966260.Core w405356

def w911306 (δ k₂ c : ℕ) : ℕ := 40 * (c + 2) * (δ + 1) ^ 2 + 4 * k₂ + 8

section
variable {L η ζ A : Type} {E : ζ → Type} [Field L] [NumberField L] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] {𝒞 : w263970 ℚ η ζ} (S : 𝒞.w565168 (algebraMap ℚ L) A E) (a₀ : A)
  (τ : L →+* ℂ)

def w263970.w565168.w451340 (a : A) : Prop := τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))

def w263970.w565168.w868825 (i : ζ) (σ : E i) : Prop :=
  τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))

theorem w263970.w565168.w718192 {a : A} (ha : S.w451340 a₀ τ a) (i : ζ) : S.w868825 a₀ τ i (S.s i a) := by
  have h1 := S.w456816 i a
  have h2 := S.w456816 i a₀
  rw [← aeval_def] at h1 h2
  unfold w263970.w565168.w868825
  rw [← h1, ← h2]
  exact w990024 τ _ ha

theorem w263970.w565168.w484067 {δ k₁ k₂ c : ℕ} {B h NE : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ) (hc : Fintype.card η + Fintype.card ζ ≤ c)
    (hD : 𝒞.D ≠ 0) (w986768 : 2 * B + 2 * δ + 2 ≤ NE)
    (hbe : ∀ a, ‖τ (aeval (S.Θ a) 𝒞.be / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy : ∀ j a, ‖τ (aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hz : ∀ i σ, ‖τ (aeval (S.ρ i σ) (𝒞.w476996 i) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy0 : ∀ j, ‖τ (aeval (S.Θ a₀) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp h)
    (w333658 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) (𝒞.w476996 i) / (𝒞.D : L))‖ ≤ Real.exp h)
    {θ e' : ζ → ℚ[X]} {e : ℚ[X]} {β : ℚ}
    (hβ : ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ ≤ β)
    (w850534 : Real.exp (-B) ≤ ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖)
    (w125360 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1)
    (w390911 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖)
    (w754051 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (w965314 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2)
    (w255062 : ∀ i σ, S.w868825 a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (w050168 : ∀ i σ, ¬ S.w868825 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B))
    (w107824 : ∀ a, S.w451340 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2)
    (w665557 : ∀ a, ¬ S.w451340 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE))
    (hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖)
    (T : w189047 L η ζ A E) (hT : (S.v169393 θ e' e 1 β).w077896 T) (w034648 : T.v364617 k₁ k₂) :
    ∀ t ∈ T.w382262, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) := by
  obtain ⟨hs, hvp, w813904, hi, ha⟩ := hT
  dsimp only [w263970.w565168.v169393, w263970.v169393] at hs hvp w813904 hi ha
  rw [map_one] at hvp
  obtain ⟨w357269, w862946, w164638⟩ := w034648
  have hD' : (𝒞.D : L) ≠ 0 := by exact_mod_cast hD
  have w380964 : algebraMap ℚ L 𝒞.D = (𝒞.D : L) := eq_ratCast _ _
  have w494243 : ∀ i σ, T.w456816 i σ = aeval (S.ρ i σ) (θ i) := fun i σ => by rw [(hi i σ).1, aeval_def]
  have w175552 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => by rw [(hi i σ).2.1, aeval_def]
  have w650175 : ∀ i σ, T.z i σ = aeval (S.ρ i σ) (𝒞.w476996 i) / (𝒞.D : L) := fun i σ => by
    rw [eq_div_iff hD', mul_comm, ← w380964, (hi i σ).2.2, aeval_def]
  have w253262 : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => by rw [(ha a).1, aeval_def]
  have w562673 : ∀ a, T.be a = aeval (S.Θ a) 𝒞.be / (𝒞.D : L) := fun a => by
    rw [eq_div_iff hD', mul_comm, ← w380964, (ha a).2.1, aeval_def]
  have hyT : ∀ j a, T.y j a = aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L) := fun j a => by
    rw [eq_div_iff hD', mul_comm, ← w380964, (ha a).2.2 j, aeval_def]
  have w522544 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h3 : (1 : ℝ) ≤ 3 ^ δ := one_le_pow₀ (by norm_num)
  have w508974 : (3 : ℝ) ^ δ ≤ Real.exp (2 * δ) := w244683 δ
  have w174466 : (δ : ℝ) + 1 ≤ 3 ^ δ := w674953 δ
  have w515585 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have w374189 : 1 ≤ Real.exp B := Real.one_le_exp hB
  have w166399 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have w808111 : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have w961853 : 0 < ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ := (Real.exp_pos _).trans_le w850534
  have w869705 : (0 : ℝ) < β := w961853.trans_le hβ
  have hg' : ∀ i σ, (1 / 3 : ℝ) ^ δ ≤ ‖τ (T.g' i σ)‖ := by
    intro i σ
    unfold w189047.g'
    rw [map_prod, norm_prod]
    calc (1 / 3 : ℝ) ^ δ ≤ (1 / 3) ^ (Finset.univ.erase σ).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i))
      _ = ∏ w654379 ∈ Finset.univ.erase σ, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun σ' hσ' => by
          rw [map_sub, w494243, w494243]; exact w390911 i σ σ' (Finset.ne_of_mem_erase hσ').symm
  have w543890 : (0 : ℝ) < (1 / 3) ^ δ := by positivity
  have w179786 : 1 / (1 / 3 : ℝ) ^ δ = 3 ^ δ := by rw [one_div_pow, one_div_one_div]
  have hia : ∀ i a, ‖τ (T.ia i a)‖ ≤ 3 ^ δ := fun i a => by
    rw [← w179786]; exact w635981 τ w543890 (by rw [(w357269 i a).1, hvp]) (hg' i (T.s i a))
  have hib : ∀ i a, ‖τ (T.ib i a)‖ ≤ 3 ^ δ * Real.exp (B + 2) := by
    intro i a
    have w800715 : Real.exp (-B - 2) * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, w175552]
      exact mul_le_mul (w754051 _ _) (hg' _ _) w543890.le (norm_nonneg _)
    refine (w635981 τ (by positivity) (by rw [(w357269 i a).2, hvp]) w800715).trans (le_of_eq ?_)
    rw [show -B - 2 = -(B + 2) by ring, Real.exp_neg, one_div_pow]
    field_simp <;> ring
  have w936766 : ∀ i a, S.w451340 a₀ τ a → ‖τ (T.ib i a)‖ ≤ 2 * 3 ^ δ := by
    intro i a hb
    have w800715 : 1 / 2 * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, w175552, hs]
      exact mul_le_mul (w255062 _ _ (S.w718192 a₀ τ hb i)) (by rw [← hs]; exact hg' _ _) w543890.le
        (norm_nonneg _)
    refine (w635981 τ (by positivity) (by rw [(w357269 i a).2, hvp]) w800715).trans (le_of_eq ?_)
    rw [one_div_pow]
    field_simp <;> ring
  have w867565 : ‖τ T.w733006‖ ≤ 2 := by
    have h := w635981 τ (by norm_num : (0 : ℝ) < 1 / 2) (by rw [w164638, hvp])
      (by simp only [w253262]; exact hsum)
    norm_num at h; exact h
  have w607208 : ‖τ T.β‖ = β := by
    rw [w813904, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg w869705.le]
  have w396826 : ∀ a, ‖τ (T.w705934 a)‖ * β = ‖τ (T.be a)‖ := by
    intro a
    have h := congrArg (fun x => ‖τ x‖) (w862946 a)
    simp only [hvp, one_pow, mul_one, map_mul, norm_mul, w607208] at h
    exact h
  have w179890 : ∀ a, ‖τ (T.w705934 a)‖ ≤ Real.exp (2 * B) := by
    intro a
    have h1 := w396826 a
    rw [w562673] at h1
    have h2 := hbe a
    have w190203 := norm_nonneg (τ (T.w705934 a))
    have : ‖τ (T.w705934 a)‖ * Real.exp (-B) ≤ Real.exp B :=
      (mul_le_mul_of_nonneg_left (w850534.trans hβ) w190203).trans (h1.le.trans h2)
    rw [show 2 * B = B + B by ring, Real.exp_add]
    calc ‖τ (T.w705934 a)‖ = ‖τ (T.w705934 a)‖ * Real.exp (-B) * Real.exp B := by
          rw [mul_assoc, mul_comm (Real.exp (-B)), w808111, mul_one]
      _ ≤ Real.exp B * Real.exp B := mul_le_mul_of_nonneg_right this (Real.exp_pos B).le
  have w712380 : ∀ a, S.w451340 a₀ τ a → ‖τ (T.w705934 a)‖ ≤ 1 := by
    intro a hb
    have h1 := w396826 a
    rw [w562673, w740244 τ _ _ hb] at h1
    exact le_of_mul_le_mul_right (by linarith : ‖τ (T.w705934 a)‖ * β ≤ 1 * β) w869705
  set G := Real.exp (h + 2 * δ + 3) with hG
  have w415612 : G = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by rw [hG, ← Real.exp_add, ← Real.exp_add]
  have w238992 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  have w417284 : 4 * 3 ^ δ * Real.exp h ≤ G := by
    rw [w415612]
    have w954857 : 4 * 3 ^ δ ≤ Real.exp 3 * Real.exp (2 * δ) := mul_le_mul w166399 w508974 (by positivity) (by positivity)
    calc 4 * 3 ^ δ * Real.exp h ≤ Real.exp 3 * Real.exp (2 * δ) * Real.exp h :=
          mul_le_mul_of_nonneg_right w954857 (Real.exp_pos h).le
      _ = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by ring
  have w626430 : (3 : ℝ) ^ δ ≤ G := by
    have : (3 : ℝ) ^ δ * 1 ≤ 3 ^ δ * (4 * Real.exp h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have w688451 : 2 * Real.exp h ≤ G := by
    have : 2 * Real.exp h ≤ 4 * 3 ^ δ * Real.exp h := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos h).le
    linarith
  have w014564 : (2 : ℝ) ≤ G := by linarith
  have w315725 : ∀ j a, ‖τ (T.w580876 j a)‖ ≤ G := by
    intro j a
    obtain ⟨w, hw, hw'⟩ := T.w201730 j a
    rw [hw, map_mul, norm_mul, w253262]
    by_cases hb : S.w451340 a₀ τ a
    · have w053404 : 2 * 3 ^ δ ≤ 2 * 3 ^ δ * Real.exp h := le_mul_of_one_le_right (by positivity) w515585
      have w515419 : Real.exp h ≤ 2 * 3 ^ δ * Real.exp h :=
        le_mul_of_one_le_left (Real.exp_pos h).le (by linarith)
      have hwb : ‖τ w‖ ≤ 2 * 3 ^ δ * Real.exp h := by
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [w712380 a hb]
        · rw [hyT, w740244 τ _ _ hb]; linarith [hy0 l]
        · rw [w494243]; linarith [w125360 i (T.s i a)]
        · linarith [hia i a]
        · linarith [w936766 i a hb]
      have he := w107824 a hb
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ 2 * (2 * 3 ^ δ * Real.exp h) :=
            mul_le_mul he hwb (norm_nonneg _) (by norm_num)
        _ ≤ G := by linarith
    · have hwb : ‖τ w‖ ≤ 3 ^ δ * Real.exp (2 * B + 2) := by
        have hx : Real.exp B ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx2 : Real.exp (2 * B) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx3 : Real.exp (B + 2) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx1 : 1 ≤ Real.exp (2 * B + 2) := Real.one_le_exp (by linarith)
        have hK1 : (3 : ℝ) ^ δ ≤ 3 ^ δ * Real.exp (2 * B + 2) := le_mul_of_one_le_right (by positivity) hx1
        have hKx : Real.exp (2 * B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le h3
        have w594884 : 3 ^ δ * Real.exp (B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          mul_le_mul_of_nonneg_left hx3 (by positivity)
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [w179890 a]
        · rw [hyT]; linarith [hy l a]
        · rw [w494243]; linarith [w125360 i (T.s i a)]
        · linarith [hia i a]
        · linarith [hib i a]
      have he := w665557 a hb
      have w387345 : Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) ≤ 1 := by
        calc Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2))
            ≤ Real.exp (-NE) * (Real.exp (2 * δ) * Real.exp (2 * B + 2)) := by gcongr
          _ = Real.exp (-NE + 2 * δ + (2 * B + 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) :=
            mul_le_mul he hwb (norm_nonneg _) (by positivity)
        _ ≤ G := w387345.trans (by linarith)
  have w298379 : ∀ i σ, ‖τ (T.w456816 i σ)‖ ≤ G := fun i σ => by rw [w494243]; linarith [w125360 i σ]
  have w428390 : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G := fun i σ => by rw [w175552]; linarith [w965314 i σ]
  have w386824 : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G := by
    intro i σ
    rw [map_mul, norm_mul, w175552, w650175]
    by_cases hb : S.w868825 a₀ τ i σ
    · rw [w740244 τ _ _ hb]
      calc _ ≤ 2 * Real.exp h := mul_le_mul (w965314 i σ) (w333658 i) (norm_nonneg _) (by norm_num)
        _ ≤ G := w688451
    · calc _ ≤ Real.exp (-B) * Real.exp B := mul_le_mul (w050168 i σ hb) (hz i σ) (norm_nonneg _) (by positivity)
        _ ≤ G := by rw [mul_comm, w808111]; linarith
  have w457085 : ‖τ T.w733006‖ ≤ G := by linarith
  exact T.w487561 τ δ c G (by linarith) hA hE hc w315725 w298379 w428390 w386824 w457085

end

namespace w405356

theorem w591704 (δ k₂ c : ℕ) : (38 * δ + 4 * k₂ + 8 : ℝ) ≤ w911306 δ k₂ c := by
  unfold w911306
  push_cast
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]

theorem w211321 {δ k₂ c : ℕ} {B X n : ℝ} (hB : 0 ≤ B) (hX : X ≤ 2 * B + 2 * δ + 2 * k₂ + 2)
    (w143865 : 0 ≤ n) (hn : n ≤ δ) : 2 * (X + 6 * n * (B + 2)) ≤ w911306 δ k₂ c * (B + 1) := by
  have hC := w591704 δ k₂ c
  have h1 : n * B ≤ δ * B := mul_le_mul_of_nonneg_right hn hB
  have h2 : (38 * δ + 4 * k₂ + 8 : ℝ) * (B + 1) ≤ w911306 δ k₂ c * (B + 1) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  nlinarith [mul_nonneg hd hB, mul_nonneg hk hB]

theorem w015508 (δ k₂ c : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) ≤
      Real.exp (w911306 δ k₂ c * (h + 1)) := by
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h2 : 2 * ((δ : ℝ) + 1) ≤ Real.exp (δ + 1) := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
    norm_num at h1
    have := w217594 (δ + 1)
    push_cast at this
    rw [pow_succ] at this
    linarith
  have hbase : 2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3) ≤ Real.exp (h + 3 * δ + 4) := by
    calc _ ≤ Real.exp (δ + 1) * Real.exp (h + 2 * δ + 3) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (h + 3 * δ + 4) := by rw [← Real.exp_add]; congr 1; ring
  have w006444 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) ≤ w911306 δ k₂ c := by
    unfold w911306
    push_cast
    nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]
  have hm0 : (0 : ℝ) ≤ (3 * c + 5) * (δ + 1) := by positivity
  have hm1 : ((3 * c + 5 : ℝ) * (δ + 1)) ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) :=
    le_mul_of_one_le_right hm0 (by linarith)
  have e1 : ((3 * c + 5 : ℝ) * (δ + 1)) * h ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h :=
    mul_le_mul_of_nonneg_right hm1 hh
  have e2 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h ≤ w911306 δ k₂ c * h :=
    mul_le_mul_of_nonneg_right w006444 hh
  calc _ ≤ Real.exp (h + 3 * δ + 4) ^ ((3 * c + 5) * (δ + 1)) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((3 * c + 5) * (δ + 1) : ℕ) : ℝ) * (h + 3 * δ + 4)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith

end w405356

theorem w789506 (w180920 : w109401) (δ k₁ k₂ c : ℕ) (hk : 0 < k₂) :
    ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : w263970 ℚ η ζ)
    (S : 𝒞.w565168 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.w476996 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.w476996 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, v721114 δ ((w911306 δ k₂ c : ℕ) * (B + 1)) θ e' e vp β ∧ (S.v169393 θ e' e vp β).v893965 k₂ ∧
      (∀ T, (S.v169393 θ e' e vp β).w077896 T → T.v364617 k₁ k₂ → ∀ t ∈ T.w382262, ‖τ t‖ ≤ Real.exp ((w911306 δ k₂ c : ℕ) * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ τ B h hA hE hc hD hB hh v hΘ hρ w297025 hy0 w333658
  classical
  simp only [v] at hΘ hρ w297025 hy0 w333658 ⊢
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have w508974 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have w347995 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) w508974
  have w701250 : ∀ i, (1 : ℝ) ≤ Fintype.card (E i) := fun i => by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.s i a₀⟩
  have w346887 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  have w659059 : ∀ i, (Fintype.card (E i) : ℝ) ≤ δ := fun i => by exact_mod_cast hE i
  have w582487 : (Fintype.card A : ℝ) ≤ δ := by exact_mod_cast hA
  have w522544 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have w532320 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have w310385 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧ w384056 b (2 + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Real.exp (-2) := fun i =>
    w411524 w180920 (w513969 (𝒞.w646542 i) (S.ρ i) (S.inj.2 i) (S.w883369.2 i) (S.s i a₀)) τ B 2
      (w184754 fun σ => τ (S.ρ i σ)) hB (by norm_num) (w307900 _)
      (w024682 τ (𝒞.w646542 i) (S.ρ i) (S.w883369.2 i))
      (fun σ => ⟨(hρ i σ).1, (w706411 (fun σ => τ (S.ρ i σ)) σ).trans (by linarith [w701250 i])⟩)
      (fun σ σ' w713276 => (hρ i σ).2.2 σ' (Ne.symm w713276))
  choose θ w638554 w845888 w894107 using w310385
  have hr1 : |Real.exp (-B - 1)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have w497616 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧
      w384056 b ((B + 2) + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - w761973 (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1)) (τ (S.ρ i σ))‖ ≤
        Real.exp (-(B + 2)) := fun i =>
    w411524 w180920 (w513969 (𝒞.w646542 i) (S.ρ i) (S.inj.2 i) (S.w883369.2 i) (S.s i a₀)) τ B (B + 2)
      (w761973 (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1))) hB (by linarith) (w824650 _ _ _)
      (w024682 τ (𝒞.w646542 i) (S.ρ i) (S.w883369.2 i))
      (fun σ => ⟨(hρ i σ).1, (w073254 _ (by simp) hr1 _).trans (by linarith [w701250 i])⟩)
      (fun σ σ' w713276 => (hρ i σ).2.2 σ' (Ne.symm w713276))
  choose e' w277313 w929586 w116432 using w497616
  obtain ⟨NE, w986768⟩ : ∃ x : ℝ, x = 2 * B + 2 * δ + 2 * k₂ + 2 := ⟨_, rfl⟩
  obtain ⟨e, w671243, w352784, w696477⟩ : ∃ b : ℚ[X], b.degree < Fintype.card A ∧
      w384056 b (NE + 6 * Fintype.card A * (B + 2)) ∧
      ∀ a, ‖τ (aeval (S.Θ a) b) - w761973 (τ (S.Θ a₀)) 1 0 (τ (S.Θ a))‖ ≤ Real.exp (-NE) :=
    w411524 w180920 (w513969 𝒞.W S.Θ S.inj.1 S.w883369.1 a₀) τ B NE (w761973 (τ (S.Θ a₀)) 1 0) hB
      (by rw [w986768]; linarith) (w824650 _ _ _) (w024682 τ 𝒞.W S.Θ S.w883369.1)
      (fun a => ⟨(hΘ a).1, (w073254 _ (by simp) (by simp) _).trans (by linarith)⟩)
      (fun a a' w713276 => (hΘ a).2.2.2 a' (Ne.symm w713276))
  obtain ⟨β, w195375, w117257, w909999⟩ := w464303 _ B hB w297025 (hΘ a₀).2.1
  have w869705 : (0 : ℝ) < β := ((Real.exp_pos _).trans_le w297025).trans_le w195375
  have w814361 : β ≠ 0 := by exact_mod_cast w869705.ne'
  have w125360 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1 := by
    intro i σ
    have h1 := norm_sub_norm_le (τ (aeval (S.ρ i σ) (θ i))) (w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
    have h2 : ‖w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Fintype.card (E i) := w706411 _ σ
    linarith [w894107 i σ, w659059 i]
  have w390911 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖ := by
    intro i σ σ' w713276
    have h3 : 1 ≤ ‖w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)) -
        w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ'))‖ :=
      w124449 (fun σ => τ (S.ρ i σ)) (τ.injective.comp (S.inj.2 i)) w713276
    have h4 := norm_sub_le_norm_sub_add_norm_sub (w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
      (τ (aeval (S.ρ i σ) (θ i))) (w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (τ (aeval (S.ρ i σ) (θ i))) (τ (aeval (S.ρ i σ') (θ i)))
      (w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have w911673 := norm_sub_rev (w184754 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))) (τ (aeval (S.ρ i σ) (θ i)))
    linarith [w894107 i σ, w894107 i σ']
  have w748992 : Real.exp (-B - 1) = Real.exp (-B - 2) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have w148633 : Real.exp (-B) = Real.exp (-B - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have w833957 : Real.exp (-(B + 2)) = Real.exp (-B - 2) := by ring_nf
  have hx0 : 0 < Real.exp (-B - 2) := Real.exp_pos _
  have hxa : Real.exp (-B - 2) ≤ 1 / 3 := (Real.exp_le_exp.mpr (by linarith)).trans w347995
  have hxe : 2 * Real.exp (-B - 2) ≤ Real.exp (-B - 2) * Real.exp 1 := by nlinarith
  have hee : Real.exp 1 + 1 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have w751654 : Real.exp (-B - 2) * (Real.exp 1 + 1) ≤ Real.exp (-B - 2) * (Real.exp 1 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left hee hx0.le
  have hB1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have w209248 : ∀ i σ, (S.w868825 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - 1‖ ≤ Real.exp (-B - 2)) ∧
      (¬ S.w868825 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - (Real.exp (-B - 1) : ℂ)‖ ≤ Real.exp (-B - 2)) := by
    intro i σ
    have h := w116432 i σ
    rw [w833957] at h
    constructor
    · intro hb
      have hb' : τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀))) := hb
      rwa [w761973, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
    · intro hb
      have hb' : ¬ (τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨
          τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))) := hb
      rwa [w761973, ite_cond_eq_false _ _ (eq_false hb')] at h
  have hnr : ‖((Real.exp (-B - 1) : ℝ) : ℂ)‖ = Real.exp (-B - 2) * Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, w748992]
  have w255062 : ∀ i σ, S.w868825 a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ hb
    have h := (w209248 i σ).1 hb
    have := norm_sub_norm_le (1 : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
    rw [norm_one, norm_sub_rev] at this
    linarith
  have w050168 : ∀ i σ, ¬ S.w868825 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B) := by
    intro i σ hb
    have h := (w209248 i σ).2 hb
    have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) ((Real.exp (-B - 1) : ℝ) : ℂ)
    rw [hnr] at this
    rw [w148633, w748992]
    linarith
  have w754051 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ
    by_cases hb : S.w868825 a₀ τ i σ
    · linarith [w255062 i σ hb]
    · have h := (w209248 i σ).2 hb
      have := norm_sub_norm_le ((Real.exp (-B - 1) : ℝ) : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
      rw [hnr, norm_sub_rev] at this
      linarith
  have w965314 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2 := by
    intro i σ
    by_cases hb : S.w868825 a₀ τ i σ
    · have h := (w209248 i σ).1 hb
      have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) 1
      rw [norm_one] at this
      linarith
    · linarith [w050168 i σ hb]
  have w252475 : Real.exp (-NE) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [w986768]; linarith)
  have w616085 : ∀ a, S.w451340 a₀ τ a → ‖τ (aeval (S.Θ a) e) - 1‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀)) := hb
    have h := w696477 a
    rwa [w761973, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
  have w665557 : ∀ a, ¬ S.w451340 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : ¬ (τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))) := hb
    have h := w696477 a
    rwa [w761973, ite_cond_eq_false _ _ (eq_false hb'), Complex.ofReal_zero, sub_zero] at h
  have w107824 : ∀ a, S.w451340 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2 := by
    intro a hb
    have h := w616085 a hb
    have := norm_sub_norm_le (τ (aeval (S.Θ a) e)) 1
    rw [norm_one] at this
    linarith
  have w740289 : Fintype.card A * (k₂ * 2 ^ k₂) * Real.exp (-NE) ≤ 1 / 2 := by
    have hA2 : (Fintype.card A : ℝ) ≤ Real.exp δ := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
      norm_num at h1
      linarith [w217594 δ]
    have w053627 : (k₂ : ℝ) * 2 ^ k₂ ≤ Real.exp (2 * k₂) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k₂
      norm_num at h1
      have h2 := w217594 k₂
      have h3 : (k₂ : ℝ) * 2 ^ k₂ ≤ 2 ^ k₂ * 2 ^ k₂ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (2 : ℝ) ^ k₂ * 2 ^ k₂ ≤ Real.exp k₂ * Real.exp k₂ := mul_le_mul h2 h2 (by positivity) (by positivity)
      rw [show (2 : ℝ) * k₂ = k₂ + k₂ by ring, Real.exp_add]
      linarith
    calc (Fintype.card A : ℝ) * (k₂ * 2 ^ k₂) * Real.exp (-NE)
        ≤ Real.exp δ * Real.exp (2 * k₂) * Real.exp (-NE) := by gcongr
      _ = Real.exp (-(2 * B + δ + 2)) := by rw [← Real.exp_add, ← Real.exp_add, w986768]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  have w022392 := w115956 (fun a => τ (aeval (S.Θ a) e)) (S.w451340 a₀ τ) a₀ (Or.inl rfl)
    (Real.exp (-NE)) w252475 k₂ hk w616085 w665557 w740289
  have hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖ := by
    rw [map_sum]; simpa only [map_pow] using w022392
  refine ⟨θ, e', e, 1, β, ?_, ?_, ?_, ?_⟩
  ·
    have w821773 : (1 : ℝ) ≤ w911306 δ k₂ c := by have := w591704 δ k₂ c; linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ha)
      · exact ⟨(w638554 i).trans_le (by exact_mod_cast hE i), fun k => (w930479 (w845888 i) k).trans
          (w211321 hB (by linarith) (by positivity) (w659059 i))⟩
      · exact ⟨(w277313 i).trans_le (by exact_mod_cast hE i), fun k => (w930479 (w929586 i) k).trans
          (w211321 hB (by linarith) (by positivity) (w659059 i))⟩
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨w671243.trans_le (by exact_mod_cast hA), fun k => (w930479 w352784 k).trans
          (w211321 hB (by rw [w986768]) (by positivity) w582487)⟩
    · rw [Height.logHeight₁_one]; exact mul_nonneg (by positivity) (by linarith)
    · exact w909999.trans (le_mul_of_one_le_left (by linarith) w821773)
  ·
    dsimp only [w263970.w565168.v893965, w263970.w565168.v169393, w263970.v169393]
    refine ⟨(_root_.map_ne_zero _).mpr hD, by simp, (_root_.map_ne_zero _).mpr w814361, ?_, ?_, ?_⟩
    · intro i σ σ' hσ
      by_contra w713276
      have h := w390911 i σ σ' w713276
      simp only [← aeval_def] at hσ
      rw [hσ, sub_self, norm_zero] at h
      linarith
    · intro i σ h0
      have h := w754051 i σ
      rw [aeval_def, h0, map_zero, norm_zero] at h
      linarith
    · intro h0
      have h := hsum
      simp only [aeval_def] at h
      rw [h0, map_zero, norm_zero] at h
      linarith
  ·
    intro T hT w034648 t ht
    have w814619 : 2 * B + 2 * δ + 2 ≤ NE := by rw [w986768]; linarith
    exact (S.w484067 a₀ τ hB hh hA hE hc hD w814619 (fun a => (hΘ a).2.1) (fun j a => (hΘ a).2.2.1 j)
      (fun i σ => (hρ i σ).2.1) hy0 w333658 w195375 w297025 w125360 w390911 w754051 w965314 w255062 w050168 w107824 w665557 hsum T hT w034648
      t ht).trans (w015508 δ k₂ c hh)
  ·
    rw [abs_of_pos w869705]; exact w117257

theorem w553974 : w699171 := fun _ w180920 δ k₁ k₂ c hk => ⟨w911306 δ k₂ c, w789506 w180920 δ k₁ k₂ c hk⟩

end w439130.w966260.Loc
