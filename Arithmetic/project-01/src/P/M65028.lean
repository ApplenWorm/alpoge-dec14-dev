import P.M38012
import P.M62736
import P.M97778

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : v999155 p α β κ)

private def w359016 : WittVector p (w007973 (w702044 p) D.n α) := w092630 p (w702044 p) (w317477 p (fun _ : α => D.n) (w702044 p)) D.den

private theorem w333856 {Q : w007973 (w702044 p) D.n α} {γ γ' : ℝ} (h : Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hle

private theorem w047778 : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.w054410]

private theorem w110486 (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.w047778, pow_succ, mul_div_mul_right _ _ hp]

private theorem w773445 {j : ℕ} (hj : j < D.n) :
    D.w359016.coeff j ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := w439130.w966260.w279396.w393910 p (w702044 p) D.n (ι := α) 1 hu
  have hK := w439130.w966260.w279396.w526386 p (w702044 p) D.n (ι := α) 1 (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, w548559.w265716 (w439130.w966260.w279396.w919884 p (w702044 p) D.n 1 (1 * p / (p : ℝ) ^ D.n)) 1 j
      (w317477 p (fun _ : α => D.n) (w702044 p) a) :=
    fun a => w439130.w966260.w279396.w097385 p (w702044 p) D.n (fun _ => le_rfl) a hj
  have hD := w439130.w966260.w279396.w522854 p (w702044 p) hm hK zero_le_one huni D.w827875
  have h : D.w359016.coeff j ∈
      w271546 p _ (w702044 p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) := hD j le_rfl
  refine D.w333856 h (le_of_eq ?_)
  push_cast
  ring

private theorem w098989 :
    D.w359016.coeff 0 ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.w333856 (D.w773445 D.w054410) (le_of_eq ?_)
  rw [mul_div_assoc, D.w110486 0, pow_zero, mul_one_div]

private theorem w734656 :
    w092630 p (w702044 p) D.w937253 D.den = WittVector.map (algebraMap _ D.Field) D.w359016 := by
  have w428092 : (WittVector.map (algebraMap (w007973 (w702044 p) D.n α) D.Field)).comp
      (w092630 p (w702044 p) (w317477 p (fun _ : α => D.n) (w702044 p))) = w092630 p (w702044 p) D.w937253 := by
    rw [w092630, comp_eval₂Hom, w092630]
    congr 1
  rw [← w428092]
  rfl

private theorem w827621 : D.w359016.coeff 0 ≠ 0 := by
  intro h
  apply D.w431497
  have w167635 : (D.v779970 ∘ Sum.inl : α → WittVector p D.Field) = D.w937253 := rfl
  rw [w167635, D.w734656, WittVector.map_coeff, h, map_zero]

private theorem w406034 {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.w359016.coeff 0 ^ (D.n * p ^ j)) * D.w849071.coeff j = algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.w359016 * D.w849071 = 1 := by
    rw [← D.w734656]
    exact D.w385654
  exact w005240 p (w702044 p) D.n D.N D.w359016 D.w054410 D.w827621 (fun j hj => D.w773445 hj)
    D.w849071 hE j hj

private def w389865 (e : ℕ) : Submodule (w702044 p) D.Field where
  carrier := {y | ∃ Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.w359016.coeff 0) ^ (D.n * e) * y}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
  smul_mem' := by
    rintro c y ⟨Q, hQ, hy⟩
    refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
    simp only [Algebra.smul_def]
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
    ring

private theorem w937102 {e : ℕ} {y : D.Field} : y ∈ D.w389865 e ↔
    ∃ Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.w359016.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem w515417 {e e' : ℕ} (h : e ≤ e') : D.w389865 e ≤ D.w389865 e' := by
  intro y hy
  obtain ⟨Q, hQ, w611094⟩ := D.w937102.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.w937102.2 ⟨Q * D.w359016.coeff 0 ^ (D.n * k),
    D.w333856 (w294710 hQ (w539713 D.w098989 _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) * (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, w611094, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem w532109 {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.w389865 e) (hz : z ∈ D.w389865 e') : y * z ∈ D.w389865 (e + e') := by
  obtain ⟨Q, hQ, w611094⟩ := D.w937102.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.w937102.1 hz
  refine D.w937102.2 ⟨Q * Q', D.w333856 (w294710 hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, w611094, hQz, mul_add, pow_add]
    ring

private theorem w084494 : (1 : D.Field) ∈ D.w389865 0 := by
  have h := w439130.w966260.w279396.w256534 p (w702044 p) (dep := fun _ : α => D.n) 1 (1 : w702044 p)
  rw [C_1] at h
  exact D.w937102.2 ⟨1, D.w333856 h (le_of_eq (by simp)), by simp⟩

private theorem w165892 {e : ℕ} {y : D.Field} (hy : y ∈ D.w389865 e) (k : ℕ) : y ^ k ∈ D.w389865 (k * e) := by
  induction k with
  | zero => simpa using D.w084494
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.w532109 ih hy

private theorem w899253 (a : α) {j : ℕ} (hj : j < D.n) : (D.w937253 a).coeff j ∈ D.w389865 (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (w317477 p (fun _ : α => D.n) (w702044 p) a).coeff j ∈
      w271546 p (fun _ : α => D.n) (w702044 p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
    w439130.w966260.w279396.w097385 p (w702044 p) D.n (τ := 1) (t₀ := 1) (fun _ => le_rfl) a hj j le_rfl
  refine D.w937102.2 ⟨(w317477 p (fun _ : α => D.n) (w702044 p) a).coeff j * D.w359016.coeff 0 ^ (D.n * p ^ j),
    D.w333856 (w294710 hX (w539713 D.w098989 _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.w110486 j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem w017276 {j : ℕ} (hj : j < D.n) : D.w849071.coeff j ∈ D.w389865 (p ^ j) := by
  obtain ⟨B, hB, w550553⟩ := D.w406034 hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.w937102.2 ⟨B, D.w333856 hB ?_, by rw [← w550553, map_pow]⟩
  rw [mul_div_assoc, D.w110486 j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem w372997 (v : v973332 fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.w849071 D.w937253) v.1.1).coeff v.1.2 ∈ D.w389865 (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.w017276 hj
  | some a => exact D.w899253 a hj

private theorem w072344 (m : v174850 fun _ : Option α => D.n) :
    ev (w702044 p) _ (fun o : Option α => o.elim D.w849071 D.w937253) (monomial m (1 : w702044 p)) ∈
      D.w389865 (Finsupp.weight (fun v : v973332 (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.w084494
  · intro f g hf hg
    rw [← mul_one (1 : w702044 p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.w532109 hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (w702044 p) _ (fun o : Option α => o.elim D.w849071 D.w937253) (X v) =
        ((fun o : Option α => o.elim D.w849071 D.w937253) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.w165892 (D.w372997 v) k

private theorem w862867 (m : v174850 fun _ : Option α => D.n) :
    v957260 p 1 m = (Finsupp.weight (fun v : v973332 (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) / (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [v957260]
  · intro f g hf hg
    rw [v957260, map_add, ← v957260, ← v957260, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [v957260, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, w269440,
      Nat.cast_mul, Nat.cast_pow, D.w110486 v.1.2]
    ring

theorem w125096 {b : ℕ} {y : D.Field} (hy : y ∈ D.v814383 b) :
    ∃ Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.w691975 ^ (D.n * b) * y := by
  obtain ⟨F, hF, w298432⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at w298432
  subst w298432
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (w702044 p) _ (fun o : Option α => o.elim D.w849071 D.w937253) F ∈ D.w389865 (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m (1 : w702044 p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.w515417 ?_ (D.w072344 m))
    have h1 := w606670.1 hF m hm
    rw [D.w862867 m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, w611094⟩ := D.w937102.1 hmem
  refine ⟨Q, D.w333856 hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [w611094, show D.w691975 = D.w359016.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end v999155
end w439130.w078010.w044297
