import P.M80082

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979.w189600
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w357961.w080701 (w702044)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (w702044 p) S]

theorem w420207 (x y : WittVector p S) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  WittVector.mul_coeff_zero x y

theorem w332148 (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e :=
  map_pow (WittVector.constantCoeff (p := p) (R := S)) x e

theorem w769460 (x : WittVector p S) : (-x).coeff 0 = -x.coeff 0 :=
  map_neg (WittVector.constantCoeff (p := p) (R := S)) x

theorem w417801 (x y : WittVector p S) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := p) (R := S)) x y

variable (hs : w672365) (hp : p ≠ 2)
include hs hp

theorem w059716 (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (v978183 p) :=
  ((hs p hp).2 S x y).1

theorem v560718 (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 :=
  ((hs p hp).2 S x y).2.1

theorem w295543 (x y : WittVector p S) :
    (x - y).coeff 1 = x.coeff 1 - y.coeff 1 + aeval ![x.coeff 0, -y.coeff 0] (v978183 p) := by
  rw [sub_eq_add_neg, w059716 hs hp, ((hs p hp).2 S y y).2.2, w769460, ← sub_eq_add_neg]

theorem v554597 (x : WittVector p S) (e : ℕ) :
    (x ^ (e + 1)).coeff 1 = ((e + 1 : ℕ) : S) * (x.coeff 0 ^ p) ^ e * x.coeff 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, v560718 hs hp, ih, w332148, ← pow_mul, mul_comm (e + 1) p, pow_mul]
    push_cast; ring

theorem w628129 [CharP S p] (u v L m : WittVector p S) (e : ℕ) :
    ((e + 1 : ℕ) : S) * u.coeff 0 ^ p * (L.coeff 0 ^ p) ^ e * w616948 L m =
      ((e + 1 : ℕ) : S) * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 0 ^ p * m.coeff 1 -
        m.coeff 0 ^ p * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 1 +
        m.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * u.coeff 1 - (m.coeff 0 ^ p) ^ (e + 2) * v.coeff 1 +
        m.coeff 0 ^ p * aeval ![u.coeff 0 * L.coeff 0 ^ (e + 1), -(v.coeff 0 * m.coeff 0 ^ (e + 1))] (v978183 p) := by
  have w462571 : ∀ (z : S) (k : ℕ), (z ^ k) ^ p = (z ^ p) ^ k := fun z k => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [w295543 hs hp, v560718 hs hp, v560718 hs hp, v554597 hs hp, v554597 hs hp]
  simp only [w417801, w420207, w332148]
  rw [sub_pow_char, mul_pow, mul_pow, w462571, w462571]
  simp only [w616948]
  ring

section w090445
variable {ι : Type}
omit hs hp

instance w034969 : CharP (w090445 p 2 ι) p := inferInstance

theorem w761136 (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0 = X (⟨(l, 0), by norm_num⟩ : v973332 fun _ : ι => 2) := by
  simp [symbol, w317477]; rfl

theorem w124379 (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1 = X (⟨(l, 1), by norm_num⟩ : v973332 fun _ : ι => 2) := by
  simp [symbol, w317477]; rfl

theorem w304447 (f : MvPolynomial ι ℤ) : w899055 p 2 f = (symbol p 2 f).coeff 0 ^ p := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have h1 : ZMod.castHom (dvd_refl p) (w090445 p 2 ι) (z : ZMod p) ^ p =
        ZMod.castHom (dvd_refl p) (w090445 p 2 ι) (z : ZMod p) := by
      rw [← map_pow, ZMod.pow_card]
    rw [map_intCast] at h1
    have hw : (symbol p 2 (C z : MvPolynomial ι ℤ)).coeff 0 = (z : w090445 p 2 ι) := by
      rw [symbol, eval₂_C, Int.coe_castRingHom]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := w090445 p 2 ι)) z
    rw [hw, h1]
    simp [w899055, w199037]
  | add f g hf hg =>
    have hs : symbol p 2 (f + g) = symbol p 2 f + symbol p 2 g := eval₂_add _ _
    rw [w899055, map_add, map_add, ← w899055, ← w899055, hf, hg, hs, WittVector.add_coeff_zero, add_pow_char]
  | mul_X f l hf =>
    have hs : symbol p 2 (f * X l) = symbol p 2 f * symbol p 2 (X l) := eval₂_mul _ _
    rw [w899055, map_mul, map_mul, ← w899055, hf, hs, w420207, mul_pow, w761136]
    congr 1
    rw [map_X, w199037, aeval_X]
    simp [w317477]
    rfl

theorem w221478 (ω : ι → ℝ) (v : v973332 fun _ : ι => 2) (k : ℕ) :
    v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
  simp [v957260, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w400562 {ω : ι → ℝ} {γ : ℝ} (v : v973332 fun _ : ι => 2) (k : ℕ) (h : k * (ω v.1.1 * w269440 p v) ≤ γ) :
    (X v ^ k : w090445 p 2 ι) ∈ w271546 p _ (w702044 p) ω γ := by
  rw [w606670]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w221478]; exact h

theorem w225453 {ω : ι → ℝ} {γ : ℝ} (v : v973332 fun _ : ι => 2) (k : ℕ) (h : γ ≤ k * (ω v.1.1 * w269440 p v)) :
    (X v ^ k : w090445 p 2 ι) ∈ w360719 p _ (w702044 p) ω γ := by
  rw [w910113]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w221478]; exact h

theorem w131771 (v : v973332 fun _ : ι => 2) (h : v.1.2 = 0) : w269440 p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w269440, h]; field_simp; ring

theorem w600773 (v : v973332 fun _ : ι => 2) (h : v.1.2 = 1) : w269440 p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w269440, h]; field_simp

end w090445

section Rel
variable {ι κ : Type}
omit hs hp

theorem w373742 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : w090445 p 2 ι}
    (hQ : Q ∈ w271546 p _ (w702044 p) 1 k) : (symbol p 2 (ρ i)).coeff 0 ^ p * Q ∈ w712334 p 2 k ρ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : v973332 fun _ : κ => 2 := ⟨(i, 0), by norm_num⟩
  have hd : (p : ℝ) * ((1 : κ → ℝ) v.1.1 * w269440 p v) = 1 := by
    rw [w131771 v rfl]; simp [hp]
  refine Submodule.mul_mem_mul ⟨X v ^ p, ⟨w225453 v p hd.ge, w400562 v p (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow]
  exact congrArg (· ^ p) (aeval_X _ _)

theorem w019354 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : w090445 p 2 ι}
    (hQ : Q ∈ w271546 p _ (w702044 p) 1 k) : (symbol p 2 (ρ i)).coeff 1 * Q ∈ w712334 p 2 k ρ := by
  let v : v973332 fun _ : κ => 2 := ⟨(i, 1), by norm_num⟩
  have hd : ((1 : ℕ) : ℝ) * ((1 : κ → ℝ) v.1.1 * w269440 p v) = 1 := by rw [w600773 v rfl]; simp
  refine Submodule.mul_mem_mul ⟨X v ^ 1, ⟨w225453 v 1 hd.ge, w400562 v 1 (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow, pow_one]
  exact aeval_X _ _
end Rel

end w439130.Flat.v033979.w189600
