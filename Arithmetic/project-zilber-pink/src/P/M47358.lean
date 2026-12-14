module
public import P.M54921
public import P.M46396
public import P.M21425
public import P.M23927
public import P.M17798
public import P.M51629

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086.v893965
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {w886607 : w911996 D} {n : ℕ}
  {w651553 w479881 : w131897 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset v642603}
  {G : Subgroup w328301} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → w131897 → ℤ} {ε₁ δ' δ M η w009972 ζ ρ : ℝ}

open Classical in
def w914753 (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup w328301) {k : ℕ} (x : Fin k → Θ × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((c (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))

open Classical in
private theorem w751169 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : w975879 N d m μ = w975879 N d' m μ := by
  unfold w975879
  congr 1
  have hl := w780836 N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v w573381 => by simp [h v w573381]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem w004341 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : w441589 N d m μ = w441589 N d' m μ := by
  unfold w441589
  rw [Finset.sum_congr rfl fun v w573381 => by rw [h v w573381]]

open Classical in
private theorem w033356 (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    w469653 (w883580.v589840.w690952 x) t lam e om n =
      w401640 p n (w883580.v589840.w690952 x)
        (w883580.v589840.w483544 (fun _ : Fin k => fun m μ => t.toNNReal * w970840 t lam e om n m μ) x)
        (w883580.v589840.w483544 (fun _ : Fin k => fun m μ => t.toNNReal * w302485 t lam e om n m μ) x) := by
  set g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun _ i ν => t.toNNReal * (w970840 t lam e om n i ν - w302485 t lam e om n i ν) with hg
  set a := w883580.v589840.w483544 (fun _ : Fin k => fun m μ => t.toNNReal * w970840 t lam e om n m μ) x with ha
  set c := w883580.v589840.w483544 (fun _ : Fin k => fun m μ => t.toNNReal * w302485 t lam e om n m μ) x with hc
  have w167635 : ∀ m μ, ∀ v ∈ w883580.v589840.w690952 x, g v m μ = (a - c) v m μ := by
    intro m μ v w573381
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp w573381
    simp only [hg, ha, hc, Pi.sub_apply, w883580.v589840.w483544, hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_tsub]
  have hS : ∀ m μ, w975879 (w883580.v589840.w690952 x) g m μ = w975879 (w883580.v589840.w690952 x) (a - c) m μ :=
    fun m μ => w751169 (w167635 m μ)
  have hI : ∀ m μ, w441589 (w883580.v589840.w690952 x) g m μ = w441589 (w883580.v589840.w690952 x) (a - c) m μ :=
    fun m μ => w004341 (w167635 m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in v383305 p, (1 / 2 : ℝ) * ((w975879 (w883580.v589840.w690952 x) g m μ : ℝ) ^ 2 -
      (w441589 (w883580.v589840.w690952 x) g m μ : ℝ) ^ 2) ∂w099946 p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in v383305 p, ((w975879 (w883580.v589840.w690952 x) (a - c) m μ : ℝ) ^ 2 -
      (w441589 (w883580.v589840.w690952 x) (a - c) m μ : ℝ) ^ 2) ∂w099946 p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem w394259 [Nonempty Θ] (c : Θ → ℤ)
    (hat : ∀ z : ZMod p, ((Finset.univ.filter fun θ => ((c θ : ℤ) : ZMod p) = z).card : ℝ) /
      Fintype.card Θ ≤ ρ) (v : OnePoint (ZMod p)) :
    ∑ θ : Θ × G, (if (((c θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ ρ := by
  have w401770 : 0 ≤ ρ := le_trans (by positivity) (hat 0)
  have hB : ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
      Fintype.card Θ ≤ ρ := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun θ : Θ =>
          (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      exact w401770
    | coe z => simpa only [OnePoint.coe_eq_coe] using hat z
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Θ, (Fintype.card G : ℝ) *
        (if (((c b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card Θ := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem w099569 (F : w862803 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η w009972 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if w618067 (w102199 p (sl ∘ ν) G) (w739813 p N') x then
        w469653 (w914753 p (sl ∘ ν) G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 * ρ) := by
  classical
  haveI := F.lifts.w825256
  have hμ1 : ∀ μ ∈ v383305 p, 1 ≤ μ ∧ μ < p := fun μ hμ =>
    ⟨(w883580.Cone.w150995 F.hw hμ).1.le, (w883580.Cone.w150995 F.hw hμ).2⟩
  have w846707 : 0 ≤ t := le_trans zero_le_one F.ht
  have w110546 : ∀ m, ∀ μ ∈ v383305 p, ((w970840 t lam e om n m μ - w302485 t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := w720946 F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (w883580.w579144.w547637 (w221917 F.hyps hμ0) m hm).2
      unfold w883580.w579144.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      exact max_le hd zero_le_one
    · have h0 : w970840 t lam e om n m μ = 0 := by
        rw [(w585337 F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]; rfl
      rw [h0, zero_tsub]
      simp
  have hd : ∀ (i : Fin k) m, ∀ μ ∈ v383305 p,
      (((fun (_ : Fin k) m μ => t.toNNReal * w970840 t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * w302485 t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ t := by
    intro i m μ hμ
    simp only
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ w846707]
    simpa using mul_le_mul_of_nonneg_left (w110546 m μ hμ) w846707
  have hl : ∀ m, ∀ μ ∈ v383305 p, ∑ i : Fin k,
      (((fun (_ : Fin k) m μ => t.toNNReal * w970840 t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * w302485 t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ lam := by
    intro m μ hμ
    calc _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ => hd i m μ hμ
      _ = lam := by rw [F.hyps.w193262]; simp
  have w159769 : lam ≤ 2 * p := by
    rw [F.hyps.w193262]
    have := F.w666504
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hA : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * w970840 t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((w585337 F.hyps).2.2.1.1 m)
  have hC : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * w302485 t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((w585337 F.hyps).2.2.2.1 m)
  have hcard : (Fintype.card (Θ × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card (Θ × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : Θ × G,
      (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have w401770 : 0 ≤ ρ := le_trans (by positivity) (F.lifts.atom 0)
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : Θ × G,
      (if (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ ρ :=
    fun _ v => w394259 (G := G) (sl ∘ ν) F.lifts.atom v
  have key := w883580.v589840.w939810
    (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹)
    hπ w401770 hρ n _ _ hA hC hμ1 hd hl w159769
  have w167635 : ∀ x : Fin k → Θ × G,
      (if w618067 (w102199 p (sl ∘ ν) G) (w739813 p N') x then
        w469653 (w914753 p (sl ∘ ν) G x) t lam e om n else 0) ≤
      (if Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        w401640 p n (w883580.v589840.w690952 fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (w883580.v589840.w483544 (fun _ : Fin k => fun m μ => t.toNNReal * w970840 t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (w883580.v589840.w483544 (fun _ : Fin k => fun m μ => t.toNNReal * w302485 t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : w618067 (w102199 p (sl ∘ ν) G) (w739813 p N') x
    · have hinj : Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, w102199] at hab ⊢; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (w033356 _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact w883580.Cone.w569116.w401202 (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → Θ × G) → ℝ, (𝔼 x : Fin k → Θ × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [div_eq_inv_mul]
    simp
    left
    rw [← inv_pow]
    congr 1
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (w167635 x) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]; ring

end w883580.Field.v690086.v893965
